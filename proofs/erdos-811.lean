import OMAStatements.S_erdos_811

namespace OMA.S_erdos_811

namespace Decomp

abbrev C := Fin 6
abbrev Paint (n : ℕ) := Sym2 (Fin n) → C
abbrev PairTable := C → C → ℝ
abbrev Cube := C → C → C → ℝ
abbrev Perm := Equiv.Perm C

def xy (T : Cube) : PairTable := fun i j => ∑ k, T i j k
def xz (T : Cube) : PairTable := fun i k => ∑ j, T i j k
def yz (T : Cube) : PairTable := fun j k => ∑ i, T i j k

def Doubly (P : PairTable) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

def Hits (q : ℝ) (P : PairTable) : Prop :=
  ∃ p : Perm, q < P (p 0) (p 1) + P (p 1) (p 0) ∧
    q < P (p 2) (p 3) + P (p 3) (p 2) ∧
    q < P (p 4) (p 5) + P (p 5) (p 4)

def PM := Hits 0

def Edge (P : PairTable) (i j : C) : Prop := i ≠ j ∧ 0 < P i j + P j i

def Compatible (A B D : PairTable) : Prop :=
  ¬ ∃ p : Perm, Edge A (p 0) (p 1) ∧ Edge B (p 2) (p 3) ∧ Edge D (p 4) (p 5)

def Admissible (S : Set PairTable) (T : Cube) : Prop :=
  (∀ i j k, 0 ≤ T i j k) ∧ xy T ∈ S ∧ xz T ∈ S ∧ yz T ∈ S ∧
    Compatible (xy T) (xz T) (yz T)

abbrev Slot := Fin 434

structure Mix where
  w : Slot → ℝ
  t : Slot → Cube

def Fits (S : Set PairTable) (P : PairTable) (m : Mix) : Prop :=
  (∀ l, 0 ≤ m.w l) ∧ (∑ l, m.w l) = 1 ∧
  (∀ l, 0 < m.w l → Admissible S (m.t l) ∧ xy (m.t l) = P) ∧
  (∀ i j k, ∑ l, m.w l * m.t l i j k = P i j / 6)

def pmatrix (p : Perm) : PairTable := fun i j => if p i = j then 1 else 0

-- If all representations force substantial mass onto a finite set of
-- permutation tables, one of them occurs with a duplicate second row.
def Capture (S : Set PairTable) : Prop :=
  ∀ P ∈ S, ∀ D : Finset Perm,
    (∀ m, Fits S P m → ∃ J : Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
      ∀ l ∈ J, ∃ p ∈ D, xz (m.t l) = pmatrix p) →
    ∃ p ∈ D, pmatrix p ∈ S ∧ ∃ m, Fits S (pmatrix p) m ∧
      ∃ l, 0 < m.w l ∧ yz (m.t l) = pmatrix (Equiv.refl C)

structure Model (S : Set PairTable) : Prop where
  doubly : ∀ P ∈ S, Doubly P
  mix : ∀ P ∈ S, ∃ m, Fits S P m
  capture : Capture S

-- Bit numbers refer to the lexicographic order 01, 02, ..., 45.
def bitIndex (i j : C) : ℕ := i.val * (11 - i.val) / 2 + (j.val - i.val - 1)

def Shape (P : PairTable) (a : ℕ) : Prop :=
  ∃ p : Perm, ∀ i j : C, i < j →
    (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true)

def Inside (P : PairTable) : Prop :=
  ∃ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ), Shape P a

def Across (P : PairTable) : Prop :=
  ∃ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ), Shape P a

def Small (P : PairTable) : Prop := Shape P 0 ∨ Shape P 36 ∨ Shape P 5905

def Respects (B : Finset C) (P : PairTable) : Prop :=
  ∀ i j, 0 < P i j → ((i ∈ B ↔ j ∈ B) ↔ ¬ PM P)

def Joint (P Q R : PairTable) : Prop :=
  (PM R ↔ ¬ (PM P ↔ PM Q)) ∧
  ((PM P ∨ PM Q ∨ PM R) → ∃ B : Finset C, B.card = 3 ∧
    Respects B P ∧ Respects B Q ∧ Respects B R) ∧
  (Shape P 656 → Shape Q 656 → Small R) ∧
  (Shape P 5905 → Small Q → Small R →
    ∀ i j, Edge Q i j ∨ Edge R i j → Edge P i j)

structure Law (S : Set PairTable) : Prop where
  shapes : ∀ P ∈ S, (PM P ∧ Across P) ∨ (¬ PM P ∧ Inside P)
  split : ∀ P ∈ S, PM P → (∀ i, P i i = 0) ∧
    ∃ B : Finset C, B.card = 3 ∧ Respects B P
  joint : ∀ T, Admissible S T → Joint (xy T) (xz T) (yz T)
  trace : (∀ P ∈ S, ¬ PM P) → ∀ P ∈ S, ¬ Shape P 5905 ∧ 1 ≤ ∑ i, P i i

variable {n : ℕ}

noncomputable def tab (c : Paint n) (x y : Fin n) : PairTable := fun i j =>
  6 * ((Finset.univ.filter fun t => c s(x,t) = i ∧ c s(y,t) = j).card : ℝ) / n

def Opp (c : Paint n) (x y : Fin n) : Prop :=
  x ≠ y ∧ Hits (1 / 1000) (tab c x y)

def Close (e : ℝ) (A P : PairTable) : Prop := ∀ i j, |A i j - P i j| ≤ e

def Approx (e k : ℝ) (A P : PairTable) : Prop :=
  Close e A P ∧ ∀ i j, 0 < P i j → k < A i j

def OnThree (c : Paint n) (S : Set PairTable) (R : PairTable → PairTable → Prop) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∃ T, Admissible S T ∧
    R (tab c x y) (xy T) ∧ R (tab c x z) (xz T) ∧ R (tab c y z) (yz T)

-- Simultaneous pair approximations for four distinct rows. In particular
-- the different triple witnesses must agree exactly on shared pairs.
def OnFour (c : Paint n) (S : Set PairTable) (a k : ℝ) : Prop :=
  ∀ v : Fin 4 → Fin n, Function.Injective v → ∃ D : Fin 4 → Fin 4 → PairTable,
    (∀ i j, i ≠ j → D i j ∈ S ∧ Approx a k (tab c (v i) (v j)) (D i j)) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∃ T, Admissible S T ∧
      xy T = D i j ∧ xz T = D i l ∧ yz T = D j l

structure Near (c : Paint n) (e k : ℝ) (S : Set PairTable) : Prop where
  scales : 0 < k ∧ k ≤ e
  pair : ∀ x y, x ≠ y → ∃ P ∈ S, Approx e k (tab c x y) P
  tri : OnThree c S (Approx e k)
  nested : ∃ r, k ≤ r ∧ r ≤ e ∧ OnThree c S (Approx e r) ∧ OnFour c S r k
  fine : OnThree c S (Close k)
  absent : (∀ x y, ¬ Opp c x y) → ∀ P ∈ S, ¬ Hits (1 / 800) P

def Tiny (e : ℝ) : Prop := 0 < e ∧ e ≤ 1 / 10000000000

def Aligned (c : Paint n) (S : Set PairTable) (e : ℝ) : Prop :=
  ∀ x y, x ≠ y → ∀ P ∈ S, Close e (tab c x y) P → (Opp c x y ↔ PM P)

def Both (s : Fin n → Bool) : Prop := ∃ x y, s x ≠ s y

def Cut (c : Paint n) (s : Fin n → Bool) : Prop :=
  ∀ x y, Opp c x y ↔ s x ≠ s y

abbrev Graphs (n : ℕ) := Fin n → C → Finset C

def otherSize (s : Fin n → Bool) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y => s x ≠ s y).card

structure Geometry (c : Paint n) (s : Fin n → Bool) (k : ℝ) (H : Graphs n) : Prop where
  simple : ∀ x i, i ∉ H x i
  symm : ∀ x i j, j ∈ H x i ↔ i ∈ H x j
  regular : ∀ x, ∃ d : ℕ, (∀ i, (H x i).card = d) ∧
    |6 * (otherSize s x : ℝ) - d * (n : ℝ)| ≤ (n : ℝ) / 100
  support : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j →
    (j ∈ H x i ↔ s x ≠ s y)

def Cubic (H : Graphs n) : Prop := ∀ x i, (H x i).card = 3

def Common (c : Paint n) (s : Fin n → Bool) (H : Graphs n) : Prop :=
  ∀ x z, x ≠ z → s x = s z → ∀ i j, 1 / 1000 < tab c x z i j →
    H x i = H z j

def Bip (H : Graphs n) (x : Fin n) (B : Finset C) : Prop :=
  B.card = 3 ∧ ∀ i j, j ∈ H x i ↔ ¬ (i ∈ B ↔ j ∈ B)

-- B is the set of crossing colours. Errors count off-diagonal pairs only.
def Bad (c : Paint n) (s : Fin n → Bool) (B : Finset C) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ (c s(x,y) ∈ B ↔ s x ≠ s y)

open scoped Classical in
def Few (c : Paint n) (s : Fin n → Bool) (B : Finset C) (a : ℝ) : Prop :=
  ∀ x, ((Finset.univ.filter fun y => Bad c s B x y).card : ℝ) ≤ a * n

-- A kernel check on the six matching representatives.
-- All edges cross 012 | 345, and one of two displayed matchings occurs.
theorem crossCodes :
    ∀ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ),
      (∀ i j : C, i < j → a.testBit (bitIndex i j) = true → i.val < 3 ∧ 3 ≤ j.val) ∧
      a.testBit (bitIndex 0 5) = true ∧
      ((a.testBit (bitIndex 1 4) = true ∧ a.testBit (bitIndex 2 3) = true) ∨
       (a.testBit (bitIndex 1 3) = true ∧ a.testBit (bitIndex 2 4) = true)) := by
  decide +kernel

theorem insideHole : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
    a.testBit (bitIndex 4 5) = false := by
  decide +kernel

theorem missing {P : PairTable} (hp : Inside P) :
    ∃ i j, i ≠ j ∧ ¬ Edge P i j := by
  obtain ⟨a, ha, p, hp⟩ := hp
  refine ⟨p 4, p 5, p.injective.ne (by decide), ?_⟩
  rw [hp 4 5 (by decide), insideHole _ ha]
  decide

theorem L1_compress {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (hd : Module.finrank ℝ E + 1 ≤ 434) (hn : 0 < n) (f : Fin n → E) :
    ∃ w : Slot → ℝ, ∃ z : Slot → Fin n, (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      ∑ l, w l • f (z l) = ∑ i, (1 / (n : ℝ)) • f i := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (∑ i, (1 / (n : ℝ)) • f i) ∈ convexHull ℝ (Set.range f) := by
    apply (convex_convexHull ℝ _).sum_mem
    · intros; positivity
    · simp [hn'.ne']
    · exact fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  rw [convexHull_eq_union] at h
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨hsub, ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨hi, ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨a, ha, ha1, heq⟩ := Finset.mem_convexHull'.mp ht
  have hcard : Fintype.card ↥t ≤ Fintype.card Slot := by
    rw [Fintype.card_fin]
    exact hi.card_le_finrank_succ.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hd)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hh (x : ↥t) : ∃ i, f i = x.val := hsub x.property
  choose g hg using hh
  let w := Function.extend e (fun x => a x.val) (fun _ => 0)
  let z := Function.extend e g (fun _ => (⟨0, hn⟩ : Fin n))
  have hw (x : ↥t) : w (e x) = a x.val := e.injective.extend_apply _ _ _
  have hz (x : ↥t) : z (e x) = g x := e.injective.extend_apply _ _ _
  have hw0 (l : Slot) (hl : l ∉ Set.range e) : w l = 0 :=
    Function.extend_apply' _ _ _ hl
  refine ⟨w, z, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hl
      rw [hw]
      exact ha _ x.property
    exact (hw0 l hl).ge
  · rw [← ha1, Finset.sum_subtype t (p := fun x => x ∈ t) (fun _ => Iff.rfl)]
    exact (Fintype.sum_of_injective e e.injective _ w hw0 fun x => (hw x).symm).symm
  · rw [← heq, Finset.sum_subtype t (p := fun x => x ∈ t) (fun _ => Iff.rfl)]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro l hl
      rw [hw0 l hl, zero_smul]
    intro x
    rw [hw, hz, hg]

theorem L1_tagged (hn : 0 < n) (T : Fin n → Cube) (A B : Finset (Fin n)) :
    ∃ w : Slot → ℝ, ∃ z : Slot → Fin n, (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      (∀ i j k, ∑ l, w l * T (z l) i j k = ∑ v, (1 / (n : ℝ)) * T v i j k) ∧
      (∑ l, if z l ∈ A then w l else 0) = (A.card : ℝ) / n ∧
      (∑ l, if z l ∈ B then w l else 0) = (B.card : ℝ) / n := by
  let f (v : Fin n) : Cube × ℝ × ℝ :=
    (T v, if v ∈ A then 1 else 0, if v ∈ B then 1 else 0)
  have hd : Module.finrank ℝ (Cube × ℝ × ℝ) + 1 ≤ 434 := by
    simp [Module.finrank_prod, Cube, C, Module.finrank_pi_fintype, Module.finrank_self]
  obtain ⟨w, z, hw, hw1, he⟩ := L1_compress hd hn f
  refine ⟨w, z, hw, hw1, ?_, ?_, ?_⟩
  · intro i j k
    have hh := congrArg (fun u : Cube × ℝ × ℝ => u.1 i j k) he
    simpa only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f] using hh
  · have hh := congrArg (fun u : Cube × ℝ × ℝ => u.2.1) he
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, f,
      mul_ite, mul_one, mul_zero] at hh
    rw [hh, ← Finset.sum_filter]
    simp [div_eq_mul_inv]
  · have hh := congrArg (fun u : Cube × ℝ × ℝ => u.2.2) he
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, f, mul_ite, mul_one, mul_zero] at hh
    rw [hh, ← Finset.sum_filter]
    simp [div_eq_mul_inv]

theorem L1_row {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x : Fin n) (i : C) :
    1 - 6 / (n : ℝ) ≤ 6 / (n : ℝ) * (∑ t, if c s(x,t) = i then (1 : ℝ) else 0) ∧
    6 / (n : ℝ) * (∑ t, if c s(x,t) = i then (1 : ℝ) else 0) ≤ 1 + 6 / (n : ℝ) := by
  rw [Finset.sum_boole]
  let A := Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i
  let B := Finset.univ.filter fun t => c s(x,t) = i
  have ha : A.card = n / 6 := hb x i
  have h₁ : A.card ≤ B.card := Finset.card_le_card (by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
  have h₂ : B.card ≤ A.card + 1 := by
    refine (Finset.card_le_card (t := insert x A) ?_).trans (Finset.card_insert_le _ _)
    intro t ht
    by_cases h : t = x
    · simp [h]
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp ht).2⟩))
  have hh : n ≤ 6 * B.card + 6 := by omega
  have hh' : 6 * B.card ≤ n + 6 := by omega
  have h₃ : (n : ℝ) ≤ 6 * (B.card : ℝ) + 6 := by exact_mod_cast hh
  have h₄ : 6 * (B.card : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast hh'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change 1 - 6 / (n : ℝ) ≤ 6 / (n : ℝ) * B.card ∧ 6 / (n : ℝ) * B.card ≤ 1 + 6 / (n : ℝ)
  constructor <;> field_simp <;> linarith

theorem L1_tab (c : Paint n) (x y : Fin n) (i j : C) :
    tab c x y i j = 6 / (n : ℝ) *
      ∑ t, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  unfold tab
  ring

theorem L1_margins {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x y : Fin n) (i : C) :
    (1 - 6 / (n : ℝ) ≤ ∑ j, tab c x y i j ∧ ∑ j, tab c x y i j ≤ 1 + 6 / (n : ℝ)) ∧
    (1 - 6 / (n : ℝ) ≤ ∑ j, tab c x y j i ∧ ∑ j, tab c x y j i ≤ 1 + 6 / (n : ℝ)) := by
  constructor
  · simp_rw [L1_tab]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h (t : Fin n) : (∑ j : C, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0) =
        if c s(x,t) = i then 1 else 0 := by
      by_cases he : c s(x,t) = i <;> simp [he]
    simp_rw [h]
    exact L1_row hn hr hb x i
  · simp_rw [L1_tab]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h (t : Fin n) : (∑ j : C, if c s(x,t) = j ∧ c s(y,t) = i then (1 : ℝ) else 0) =
        if c s(y,t) = i then 1 else 0 := by
      by_cases he : c s(y,t) = i <;> simp [he]
    simp_rw [h]
    exact L1_row hn hr hb y i

theorem L1_bounds (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p] :
    0 ≤ 6 / (n : ℝ) * (∑ t, if p t then (1 : ℝ) else 0) ∧
    6 / (n : ℝ) * (∑ t, if p t then (1 : ℝ) else 0) ≤ 6 := by
  rw [Finset.sum_boole, div_mul_eq_mul_div]
  have h : (Finset.univ.filter p).card ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter p)
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num))⟩

set_option maxHeartbeats 1000000 in
theorem L1_observe {c : Paint n} (hn : 0 < n) (hr : n % 6 = 1) (hb : Balanced c)
    (x y : Fin n) : ∃ T : Fin n → Cube,
      (∀ z i j k, 0 ≤ T z i j k ∧ T z i j k ≤ 6) ∧
      (∀ z, xy (T z) = tab c x y ∧ xz (T z) = tab c x z ∧ yz (T z) = tab c y z) ∧
      (∀ i j k, tab c x y i j / 6 * (1 - 6 / (n : ℝ)) ≤
        (∑ z, (1 / (n : ℝ)) * T z i j k) ∧
        (∑ z, (1 / (n : ℝ)) * T z i j k) ≤ tab c x y i j / 6 * (1 + 6 / (n : ℝ))) := by
  let T (z : Fin n) : Cube := fun i j k => 6 / (n : ℝ) *
    ∑ t, if c s(x,t) = i ∧ c s(y,t) = j ∧ c s(z,t) = k then (1 : ℝ) else 0
  refine ⟨T, fun z i j k => L1_bounds hn (fun t =>
    c s(x,t) = i ∧ c s(y,t) = j ∧ c s(z,t) = k), ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · funext i j
      unfold xy T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(x,t) = i <;> by_cases g : c s(y,t) = j <;> simp [h,g]
    · funext i k
      unfold xz T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(x,t) = i <;> by_cases g : c s(z,t) = k <;> simp [h,g]
    · funext j k
      unfold yz T
      rw [L1_tab, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : c s(y,t) = j <;> by_cases g : c s(z,t) = k <;> simp [h,g]
  intro i j k
  let a (t : Fin n) : ℝ := if c s(x,t) = i ∧ c s(y,t) = j then 1 else 0
  let b (t z : Fin n) : ℝ := if c s(t,z) = k then 1 else 0
  have ht (z : Fin n) : T z i j k = 6 / (n : ℝ) * ∑ t, a t * b t z := by
    unfold T
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show s(z,t) = s(t,z) from Sym2.eq_swap]
    unfold a b
    by_cases h : c s(x,t) = i <;> by_cases g : c s(y,t) = j <;> simp [h,g]
  have hmean : (∑ z, (1 / (n : ℝ)) * T z i j k) =
      1 / (n : ℝ) * ∑ t, a t * (6 / (n : ℝ) * ∑ z, b t z) := by
    simp_rw [ht]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    ring
  have ha : tab c x y i j / 6 = 1 / (n : ℝ) * ∑ t, a t := by
    rw [L1_tab]
    unfold a
    ring
  rw [hmean, ha, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
  have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
  have hp (t : Fin n) : 0 ≤ a t := by unfold a; split <;> norm_num
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (L1_row hn hr hb t k).1 (hp t)) hn',
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (L1_row hn hr hb t k).2 (hp t)) hn'⟩

theorem L1_six {α : Type} {a b c d e f : α}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f)
    (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) :
    Function.Injective ![a,b,c,d,e,f] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem L1_bridge {c : Paint n} (x y : Fin n) (i j : C) (B : Finset (Fin n))
    (hb : B.card ≤ 5) (he : 60 / (n : ℝ) < tab c x y i j + tab c x y j i) :
    ∃ t ∉ B, (c s(x,t) = i ∧ c s(t,y) = j) ∨ (c s(x,t) = j ∧ c s(t,y) = i) := by
  have aux (a b : C) (h : 30 / (n : ℝ) < tab c x y a b) :
      ∃ t ∉ B, c s(x,t) = a ∧ c s(t,y) = b := by
    let A := Finset.univ.filter fun t => c s(x,t) = a ∧ c s(y,t) = b
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from by have := x.isLt; omega)
    have ha : B.card < A.card := by
      by_contra! hle
      have hle' : (A.card : ℝ) ≤ 5 := by exact_mod_cast hle.trans hb
      change 30 / (n : ℝ) < 6 * (A.card : ℝ) / n at h
      field_simp at h
      linarith
    obtain ⟨t, ht, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card ha
    refine ⟨t, hn, ?_⟩
    rw [show s(t,y) = s(y,t) from Sym2.eq_swap]
    exact (Finset.mem_filter.mp ht).2
  by_cases h : 30 / (n : ℝ) < tab c x y i j
  · obtain ⟨t, ht, e⟩ := aux i j h
    exact ⟨t, ht, Or.inl e⟩
  have h' : 30 / (n : ℝ) < tab c x y j i := by
    have eq : 60 / (n : ℝ) = 30 / (n : ℝ) + 30 / n := by ring
    linarith
  obtain ⟨t, ht, e⟩ := aux j i h'
  exact ⟨t, ht, Or.inr e⟩

set_option maxHeartbeats 1500000 in
theorem L1_cycle {c : Paint n} {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : Perm)
    (a : 60 / (n : ℝ) < tab c x y (p 0) (p 1) + tab c x y (p 1) (p 0))
    (b : 60 / (n : ℝ) < tab c x z (p 2) (p 3) + tab c x z (p 3) (p 2))
    (d : 60 / (n : ℝ) < tab c y z (p 4) (p 5) + tab c y z (p 5) (p 4)) :
    ∃ f, RainbowC6 c f := by
  have h3 : ({x,y,z} : Finset (Fin n)).card ≤ 3 := by
    have := Finset.card_insert_le x ({y,z} : Finset (Fin n))
    have := Finset.card_insert_le y ({z} : Finset (Fin n))
    have := Finset.card_singleton z
    omega
  obtain ⟨u, hu, eu⟩ := L1_bridge x y _ _ {x,y,z} (by omega) a
  have h4 : ({u,x,y,z} : Finset (Fin n)).card ≤ 4 := by
    have := Finset.card_insert_le u ({x,y,z} : Finset (Fin n))
    omega
  obtain ⟨v, hv, ev⟩ := L1_bridge x z _ _ {u,x,y,z} (by omega) b
  have h5 : ({v,u,x,y,z} : Finset (Fin n)).card ≤ 5 := by
    have := Finset.card_insert_le v ({u,x,y,z} : Finset (Fin n))
    omega
  obtain ⟨w, hw, ew⟩ := L1_bridge y z _ _ {v,u,x,y,z} h5 d
  let f : C → Fin n := ![x,u,y,w,z,v]
  refine ⟨f, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv hw
    unfold f
    apply L1_six <;> grind
  have hh : (fun i : C => c s(f i, f (i+1))) =
      ![c s(x,u),c s(u,y),c s(y,w),c s(w,z),c s(v,z),c s(x,v)] := by
    funext i
    fin_cases i <;> first | rfl | exact congrArg c Sym2.eq_swap
  rw [hh]
  rcases eu with ⟨hu1,hu2⟩ | ⟨hu1,hu2⟩ <;>
    rcases ev with ⟨hv1,hv2⟩ | ⟨hv1,hv2⟩ <;>
    rcases ew with ⟨hw1,hw2⟩ | ⟨hw1,hw2⟩ <;>
    rw [hu1,hu2,hv1,hv2,hw1,hw2] <;>
    apply L1_six <;> exact p.injective.ne (by decide)

open Filter Topology in
theorem L1_limit (U : Ultrafilter ℕ) (f : ℕ → ℝ) (h : ∀ t, 0 ≤ f t ∧ f t ≤ 6) :
    ∃ r, Tendsto f (U : Filter ℕ) (𝓝 r) ∧ 0 ≤ r := by
  have hh : (↑(Ultrafilter.map f U) : Filter ℝ) ≤ 𝓟 (Set.Icc (0 : ℝ) 6) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Eventually.of_forall h
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
  rw [Ultrafilter.coe_map] at hr'
  exact ⟨r, hr', hr.1⟩

open Filter Topology in
theorem L1_squeeze {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {f : ℕ → ℝ} (h : ∀ t, 1 - 6 / (N t : ℝ) ≤ f t ∧ f t ≤ 1 + 6 / (N t : ℝ)) :
    Tendsto f (U : Filter ℕ) (𝓝 1) := by
  have ht : Tendsto (fun t => 6 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add ht
  simp only [sub_zero, add_zero] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (Eventually.of_forall fun t => (h t).1) (Eventually.of_forall fun t => (h t).2)

open Filter Topology in
theorem L1_pairs (U : Ultrafilter ℕ) {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    (x y : ∀ t, Fin (N t)) :
    ∃ P : PairTable, Doubly P ∧ ∀ i j,
      Tendsto (fun t => tab (c t) (x t) (y t) i j) (U : Filter ℕ) (𝓝 (P i j)) := by
  have b (i j : C) (t : ℕ) : 0 ≤ tab (c t) (x t) (y t) i j ∧
      tab (c t) (x t) (y t) i j ≤ 6 := by
    rw [L1_tab]
    exact L1_bounds (hn t) _
  choose P hp hnn using fun i j => L1_limit U _ (b i j)
  refine ⟨P, ⟨hnn, ?_, ?_⟩, hp⟩
  · intro i
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => hp i j))
      (L1_squeeze hN fun t => (L1_margins (hn t) (hr t) (hb t) (x t) (y t) i).1)
  intro i
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => hp j i))
    (L1_squeeze hN fun t => (L1_margins (hn t) (hr t) (hb t) (x t) (y t) i).2)

open Filter Topology in
theorem L1_compatible {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    (hno : ∀ t, ¬ ∃ f, RainbowC6 (c t) f)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    (x y z : ∀ t, Fin (N t))
    (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
    Compatible (P x y) (P x z) (P y z) := by
  rintro ⟨p, ha, hb, hd'⟩
  have ht : Tendsto (fun t => 60 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have aa := ht.eventually_lt ((hp x y (p 0) (p 1)).add (hp x y (p 1) (p 0))) ha.2
  have bb := ht.eventually_lt ((hp x z (p 2) (p 3)).add (hp x z (p 3) (p 2))) hb.2
  have dd := ht.eventually_lt ((hp y z (p 4) (p 5)).add (hp y z (p 5) (p 4))) hd'.2
  obtain ⟨t, ⟨h1,h2,h3⟩, a, b, d⟩ := (hd.and (aa.and (bb.and dd))).exists
  exact hno t (L1_cycle h1 h2 h3 p a b d)

open Filter Topology in
theorem L1_triple {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    (x y z : ∀ t, Fin (N t))
    (R : ℕ → Cube) (hb : ∀ t i j k, 0 ≤ R t i j k ∧ R t i j k ≤ 6)
    (hr : ∀ t, xy (R t) = tab (c t) (x t) (y t) ∧ xz (R t) = tab (c t) (x t) (z t) ∧
      yz (R t) = tab (c t) (y t) (z t)) :
    ∃ T : Cube, (∀ i j k, Tendsto (fun t => R t i j k) (U : Filter ℕ) (𝓝 (T i j k))) ∧
      (∀ i j k, 0 ≤ T i j k) ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z := by
  choose T ht hnn using fun i j k => L1_limit U _ (fun t => hb t i j k)
  refine ⟨T, ht, hnn, ?_, ?_, ?_⟩
  · funext i j
    apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun k _ => ht i j k))
    exact (hp x y i j).congr' (Eventually.of_forall fun t =>
      congrFun (congrFun (hr t).1.symm i) j)
  · funext i k
    apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => ht i j k))
    exact (hp x z i k).congr' (Eventually.of_forall fun t =>
      congrFun (congrFun (hr t).2.1.symm i) k)
  funext j k
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun i _ => ht i j k))
  exact (hp y z j k).congr' (Eventually.of_forall fun t =>
    congrFun (congrFun (hr t).2.2.symm j) k)

open Filter Topology in
open scoped Classical in
theorem L1_tagLimit {U : Ultrafilter ℕ} {N : ℕ → ℕ} {w : ℕ → Slot → ℝ}
    {a : Slot → ℝ} (ha : ∀ l, Tendsto (fun t => w t l) (U : Filter ℕ) (𝓝 (a l)))
    (z : Slot → ∀ t, Fin (N t)) (A : ∀ t, Finset (Fin (N t)))
    (he : ∀ t, (∑ l, if z l t ∈ A t then w t l else 0) = ((A t).card : ℝ) / N t) :
    Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
      (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then a l else 0)) := by
  have h (l : Slot) : Tendsto (fun t => if z l t ∈ A t then w t l else 0) (U : Filter ℕ)
      (𝓝 (if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then a l else 0)) := by
    split
    next hh => exact (ha l).congr' (hh.mono fun _ hm => (if_pos hm).symm)
    next hh =>
      have hn := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
      exact tendsto_const_nhds.congr' (hn.mono fun _ hm => (if_neg hm).symm)
  exact (tendsto_finsetSum Finset.univ fun l _ => h l).congr' (Eventually.of_forall he)

open Filter Topology in
theorem L1_mean {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {p f : ℕ → ℝ} {q : ℝ} (hp : Tendsto p (U : Filter ℕ) (𝓝 q))
    (h : ∀ t, p t / 6 * (1 - 6 / (N t : ℝ)) ≤ f t ∧
              f t ≤ p t / 6 * (1 + 6 / (N t : ℝ))) :
    Tendsto f (U : Filter ℕ) (𝓝 (q / 6)) := by
  have ht : Tendsto (fun t => 6 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hl := (hp.div_const 6).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
  have hu := (hp.div_const 6).mul ((tendsto_const_nhds (x := (1 : ℝ))).add ht)
  simp only [sub_zero, add_zero, mul_one] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (Eventually.of_forall fun t => (h t).1) (Eventually.of_forall fun t => (h t).2)

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem L1_mix {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (good : ∀ x y z : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) →
      ∀ T : Cube, (∀ i j k, 0 ≤ T i j k) → xy T = P x y → xz T = P x z → yz T = P y z →
        Admissible S T)
    (x y : ∀ t, Fin (N t)) (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t)
    (A : ∀ t, Finset (Fin (N t))) :
    ∃ m, Fits S (P x y) m ∧ ∃ z : Slot → ∀ t, Fin (N t),
      (∀ l, xz (m.t l) = P x (z l)) ∧
      (∀ l, 0 < m.w l → ∀ᶠ t in (U : Filter ℕ), x t ≠ z l t) ∧
      Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
        (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then m.w l else 0)) := by
  choose R rb rp rm using fun t => L1_observe (hn t) (hr t) (hb t) (x t) (y t)
  let B (t : ℕ) : Finset (Fin (N t)) := {x t, y t}
  choose w v hw hw1 he ha hb' using fun t => L1_tagged (hn t) (R t) (A t) (B t)
  let z (l : Slot) (t : ℕ) := v t l
  have bw (l : Slot) (t : ℕ) : 0 ≤ w t l ∧ w t l ≤ 6 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := w t)
      (fun i _ => hw t i) (Finset.mem_univ l)
    rw [hw1] at h
    exact ⟨hw t l, h.trans (by norm_num)⟩
  choose a hlim hpos using fun l => L1_limit U _ (bw l)
  choose T ht hnn hxy hxz hyz using fun l =>
    L1_triple hp x y (z l) (fun t => R t (z l t))
      (fun t => rb t (z l t)) (fun t => rp t (z l t))
  have hb0 := L1_tagLimit hlim z B hb'
  have bz : (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t then a l else 0) = 0 := by
    have hh : Tendsto (fun t => 2 / (N t : ℝ)) (U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    apply tendsto_nhds_unique hb0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun t => by positivity
    refine Eventually.of_forall fun t => ?_
    have hc : (B t).card ≤ 2 := by
      have := Finset.card_insert_le (x t) ({y t} : Finset (Fin (N t)))
      simp only [Finset.card_singleton] at this
      exact this
    have hc' : ((B t).card : ℝ) ≤ 2 := by exact_mod_cast hc
    have hnr : 0 < (N t : ℝ) := by exact_mod_cast hn t
    field_simp
    exact hc'
  have hv (l : Slot) (hl : 0 < a l) :
      ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z l t ∧ y t ≠ z l t := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      split <;> first | exact hpos i | exact le_rfl)).mp bz l (Finset.mem_univ l)
    have hnmem : ¬ ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t := by
      intro hh
      rw [if_pos hh] at hz
      exact hl.ne' hz
    have hnm := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hnmem)
    filter_upwards [hd, hnm] with t h h'
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    exact ⟨h, Ne.symm h'.1, Ne.symm h'.2⟩
  refine ⟨⟨a,T⟩, ⟨hpos, ?_, ?_, ?_⟩, z, hxz, fun l hl => (hv l hl).mono (fun _ h => h.2.1), L1_tagLimit hlim z A ha⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun l _ => hlim l))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hw1 t).symm))
  · exact fun l hl => ⟨good x y (z l) (hv l hl) (T l) (hnn l) (hxy l) (hxz l) (hyz l), hxy l⟩
  intro i j k
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ
    (fun l _ => (hlim l).mul (ht l i j k)))
  exact (L1_mean hN (hp x y i j) (fun t => rm t i j k)).congr'
    (Eventually.of_forall fun t => (he t i j k).symm)

theorem L1_top {α : Type} [DecidableEq α] (f : α → ℝ) (s : Finset α)
    (m : ℕ) (hm : m ≤ s.card) :
    ∃ A : Finset α, A ⊆ s ∧ A.card = m ∧ ∀ i ∈ A, ∀ j ∈ s, j ∉ A → f j ≤ f i := by
  induction m generalizing s with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image f (Finset.card_pos.mp (by omega))
    obtain ⟨A, hs, he, ht⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hni : i ∉ A := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    refine ⟨insert i A, ?_, by rw [Finset.card_insert_of_notMem hni, he], ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hi
      exact (Finset.mem_erase.mp (hs h)).2
    intro x hx j hj hj'
    rw [Finset.mem_insert, not_or] at hj'
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hmax j hj
    exact ht x h j (Finset.mem_erase.mpr ⟨hj'.1,hj⟩) hj'.2

theorem L1_score {P : PairTable} (h : Doubly P) (p : Perm)
    (hs : 6 ≤ ∑ i, P i (p i)) : P = pmatrix p := by
  have le (i : C) : P i (p i) ≤ 1 := by
    rw [← h.2.1 i]
    exact Finset.single_le_sum (fun j _ => h.1 i j) (Finset.mem_univ _)
  have eq : ∑ i, (1 - P i (p i)) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => by linarith [le i])
    rw [Finset.sum_sub_distrib]
    have h6 : (∑ _i : C, (1 : ℝ)) = 6 := by simp [C]
    linarith
  have hi (i : C) : P i (p i) = 1 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => 1 - P i (p i))
      (fun j _ => by linarith [le j])).mp eq i (Finset.mem_univ _)
    linarith
  funext i j
  unfold pmatrix
  split
  next hh => rw [← hh, hi]
  next hh =>
    have hz : ∑ t ∈ Finset.univ.erase (p i), P i t = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h.2.1, hi, sub_self]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => h.1 i t)).mp hz j
      (Finset.mem_erase.mpr ⟨Ne.symm hh, Finset.mem_univ _⟩)

theorem L1_duplicate {T : Cube} (hn : ∀ i j k, 0 ≤ T i j k) (h : Doubly (yz T))
    (p : Perm) (ha : xy T = pmatrix p) (hb : xz T = pmatrix p) :
    yz T = pmatrix (Equiv.refl C) := by
  have off (j k : C) (hk : j ≠ k) : yz T j k = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : p i = j
    · have he : ∑ b, T i b k = 0 := by
        change xz T i k = 0
        rw [hb, pmatrix, if_neg (show p i ≠ k by rwa [hi])]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b k)).mp he j (Finset.mem_univ _)
    have he : ∑ b, T i j b = 0 := by
      change xy T i j = 0
      rw [ha, pmatrix, if_neg hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i j b)).mp he k (Finset.mem_univ _)
  funext j k
  by_cases hne : j = k
  · subst k
    rw [pmatrix, if_pos (show (Equiv.refl C) j = j from rfl), ← h.2.1 j, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun b _ hb' => off j b hb'.symm)]
  rw [pmatrix, if_neg (show (Equiv.refl C) j ≠ k from hne), off j k hne]

theorem L1_outside (a : Slot → ℝ) (ha : ∀ l, 0 ≤ a l) (R : Slot → Prop)
    [DecidablePred R] (J : Finset Slot) (hj : 1 / 2 ≤ ∑ l ∈ J, a l)
    (hr : (∑ l, if R l then a l else 0) ≤ 1 / 4) :
    ∃ l ∈ J, 0 < a l ∧ ¬ R l := by
  by_contra h
  have he : (∑ l ∈ J, a l) ≤ ∑ l, if R l then a l else 0 := by
    calc
      _ ≤ ∑ l ∈ J, if R l then a l else 0 := by
        apply Finset.sum_le_sum
        intro l hl
        split
        · exact le_rfl
        next hn => exact le_of_not_gt fun hp => h ⟨l,hl,hp,hn⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun l _ _ => by split <;> first | exact ha l | exact le_rfl)
  linarith

theorem L1_inside (a : Slot → ℝ) (R : Slot → Prop) [DecidablePred R]
    (hr : 0 < ∑ l, if R l then a l else 0) :
    ∃ l, 0 < a l ∧ R l := by
  by_contra h
  have hh : (∑ l, if R l then a l else 0) ≤ ∑ _l : Slot, (0 : ℝ) := by
    apply Finset.sum_le_sum
    intro l _
    split
    next h' => exact le_of_not_gt fun hp => h ⟨l,hp,h'⟩
    exact le_rfl
  simp only [Finset.sum_const_zero] at hh
  exact hr.not_ge hh

open Filter Topology in
theorem L1_fraction {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {M : ℕ} (hm : 0 < M) {r : ℝ}
    (h : Tendsto (fun t => ((N t / M : ℕ) : ℝ) / N t) (U : Filter ℕ) (𝓝 r)) :
    0 < r := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  apply lt_of_lt_of_le (by positivity : 0 < 1 / (2 * (M : ℝ)))
  apply ge_of_tendsto h
  filter_upwards [hN.eventually (eventually_ge_atTop (2 * (M : ℝ)))] with t ht
  have hn' : 0 < (N t : ℝ) := by linarith
  have he : (N t : ℝ) < ((N t / M : ℕ) : ℝ) * M + M := by
    exact_mod_cast (Nat.lt_div_mul_add (a := N t) hm)
  field_simp
  linarith

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1500000 in
theorem L1_capture {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hn : ∀ t, 0 < N t) (hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable} (hs : ∀ Q ∈ S, Doubly Q)
    (rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y)
    (mix : ∀ (x y : ∀ t, Fin (N t)), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) →
      ∀ A : ∀ t, Finset (Fin (N t)), ∃ m, Fits S (P x y) m ∧ ∃ z : Slot → ∀ t, Fin (N t),
        (∀ l, xz (m.t l) = P x (z l)) ∧
        (∀ l, 0 < m.w l → ∀ᶠ t in (U : Filter ℕ), x t ≠ z l t) ∧
        Tendsto (fun t => ((A t).card : ℝ) / N t) (U : Filter ℕ)
          (𝓝 (∑ l, if ∀ᶠ t in (U : Filter ℕ), z l t ∈ A t then m.w l else 0))) :
    Capture S := by
  intro Q hQ D force
  obtain ⟨x, y, hd, rfl⟩ := rep Q hQ
  let M := 4 * (D.card + 1)
  have hm : 0 < M := by unfold M; omega
  let score (t : ℕ) (p : Perm) (v : Fin (N t)) := ∑ i, tab (c t) (x t) v i (p i)
  have le (t : ℕ) : N t / M ≤ (Finset.univ : Finset (Fin (N t))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h := Nat.div_mul_le_self (N t) M
    have h' := Nat.mul_le_mul_left (N t / M) (show 1 ≤ M by omega)
    simpa using h'.trans h
  choose A hsub ha top using fun (t : ℕ) (p : Perm) => L1_top (score t p) _ _ (le t)
  let B (t : ℕ) := D.biUnion (A t)
  have small (t : ℕ) : ((B t).card : ℝ) / N t ≤ 1 / 4 := by
    have hc : (B t).card ≤ D.card * (N t / M) := by
      apply Finset.card_biUnion_le.trans
      simp [ha]
    have hh : (B t).card * 4 ≤ N t := by
      calc
        _ ≤ D.card * (N t / M) * 4 := Nat.mul_le_mul_right _ hc
        _ = N t / M * (4 * D.card) := by ring
        _ ≤ N t / M * M := Nat.mul_le_mul_left _ (by unfold M; omega)
        _ ≤ N t := Nat.div_mul_le_self _ _
    have hh' : ((B t).card : ℝ) * 4 ≤ N t := by exact_mod_cast hh
    have hnr : 0 < (N t : ℝ) := by exact_mod_cast hn t
    field_simp
    linarith
  obtain ⟨m, hf, z, he, hdif, hb⟩ := mix x y hd B
  obtain ⟨J, hj, hit⟩ := force m hf
  obtain ⟨l, hl, hpos, hout⟩ := L1_outside m.w hf.1
    (fun l => ∀ᶠ t in (U : Filter ℕ), z l t ∈ B t) J hj
    (le_of_tendsto hb (Eventually.of_forall small))
  obtain ⟨p, hpd, hpi⟩ := hit l hl
  have hpz := (he l).symm.trans hpi
  have hps : pmatrix p ∈ S := hpi ▸ (hf.2.2.1 l hpos).1.2.2.1
  have hdz := hdif l hpos
  obtain ⟨u, hu, v, hv, -, hfrac⟩ := mix x (z l) hdz (fun t => A t p)
  simp only [ha] at hfrac
  obtain ⟨r, hr, hin⟩ := L1_inside u.w (fun r => ∀ᶠ t in (U : Filter ℕ), v r t ∈ A t p)
    (L1_fraction hN hm hfrac)
  have hout' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hout)
  have st (b : ∀ t, Fin (N t)) : Tendsto (fun t => score t p (b t)) (U : Filter ℕ)
      (𝓝 (∑ i, P x b i (p i))) :=
    tendsto_finsetSum Finset.univ fun i _ => hp x b i (p i)
  have hsix : 6 ≤ ∑ i, P x (v r) i (p i) := by
    have he' : (∑ i, P x (z l) i (p i)) = 6 := by simp [hpz, pmatrix, C]
    rw [← he']
    apply le_of_tendsto_of_tendsto (st (z l)) (st (v r))
    filter_upwards [hin, hout'] with t ht ht'
    exact top t p _ ht _ (Finset.mem_univ _) fun h =>
      ht' (Finset.mem_biUnion.mpr ⟨p, hpd, h⟩)
  have ha' := (hu.2.2.1 r hr).1
  have hquad : Doubly (P x (v r)) := by rw [← hv r]; exact hs _ ha'.2.2.1
  have hvp := (hv r).trans (L1_score hquad p hsix)
  have hdup := L1_duplicate ha'.1 (hs _ ha'.2.2.2.1) p
    (((hu.2.2.1 r hr).2).trans hpz) hvp
  rw [hpz] at hu
  exact ⟨p, hpd, hps, u, hu, r, hr, hdup⟩

open Filter in
theorem L1_uniform {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : ℕ → Type} (v₀ : ∀ t, V t) (G : ∀ t, V t → ℝ → Prop)
    (mono : ∀ t v a b, a ≤ b → G t v b → G t v a)
    (seq : ∀ v : ∀ t, V t, ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), G t (v t) b) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), ∀ v, G t v b := by
  classical
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have dec {m k : ℕ} (h : m ≤ k) : r k ≤ r m := by
    unfold r
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have worst (t : ℕ) : ∃ v : V t, ∀ m ≤ t, (∃ w, ¬ G t w (r m)) → ¬ G t v (r m) := by
    let A := (Finset.range (t + 1)).filter fun m => ∃ w, ¬ G t w (r m)
    have mem (m : ℕ) (hm : m ≤ t) (he : ∃ w, ¬ G t w (r m)) : m ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩
    by_cases ha : A.Nonempty
    · obtain ⟨k, hk, hmax⟩ := A.exists_max_image id ha
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨v, fun m hm he hg => hv (mono _ _ _ _ (dec (hmax m (mem m hm he))) hg)⟩
    exact ⟨v₀ t, fun m hm he => (ha ⟨m, mem m hm he⟩).elim⟩
  choose v hv using worst
  obtain ⟨b, hb, hg⟩ := seq v
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hb
  refine ⟨r m, by unfold r; positivity, ?_⟩
  filter_upwards [hg, (eventually_ge_atTop m).filter_mono hu] with t ht hmt
  intro w
  by_contra h
  exact hv t m hmt ⟨w,h⟩ (mono t _ _ _ hm.le ht)

open Filter Topology in
theorem L1_close {U : Ultrafilter ℕ} {e : ℝ} (he : 0 < e) {P : PairTable} {A : ℕ → PairTable}
    (hp : ∀ i j, Tendsto (fun t => A t i j) (U : Filter ℕ) (𝓝 (P i j))) :
    ∀ᶠ t in (U : Filter ℕ), Close e (A t) P := by
  unfold Close
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h := ((hp i j).sub_const (P i j)).abs
  rw [sub_self, abs_zero] at h
  exact (h.eventually_lt_const he).mono (fun _ ht => ht.le)

open Filter Topology in
theorem L1_positive {U : Ultrafilter ℕ} (P : Fin 4 → Fin 4 → PairTable)
    (A : ℕ → Fin 4 → Fin 4 → PairTable)
    (hp : ∀ i j a b, Tendsto (fun t => A t i j a b) (U : Filter ℕ) (𝓝 (P i j a b))) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in (U : Filter ℕ),
      ∀ i j a b, 0 < P i j a b → k < A t i j a b := by
  let I := Fin 4 × Fin 4 × C × C
  let g (p : I) := P p.1 p.2.1 p.2.2.1 p.2.2.2
  let B := Finset.univ.filter fun p : I => 0 < g p
  have ex : ∃ k : ℝ, 0 < k ∧ ∀ p ∈ B, k < g p := by
    by_cases h : B.Nonempty
    · obtain ⟨p, hpb, hle⟩ := B.exists_min_image g h
      have hpos := (Finset.mem_filter.mp hpb).2
      exact ⟨g p / 2, by linarith, fun q hq => by linarith [hle q hq]⟩
    exact ⟨1, by norm_num, fun p hp' => (h ⟨p,hp'⟩).elim⟩
  obtain ⟨k, hk, hle⟩ := ex
  refine ⟨k, hk, ?_⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : 0 < P i j a b
  · have h' : k < P i j a b := hle (i,j,a,b)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ((hp i j a b).eventually_const_lt h').mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ ht => (h ht).elim

theorem L1_weaken {a b e : ℝ} {A P : PairTable} (hab : a ≤ b)
    (h : Approx e b A P) : Approx e a A P :=
  ⟨h.1, fun i j hij => lt_of_le_of_lt hab (h.2 i j hij)⟩

open Filter Topology in
set_option maxHeartbeats 1200000 in
theorem L1_chart {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hu : (U : Filter ℕ) ≤ atTop) (hn : ∀ t, 0 < N t)
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (pair : ∀ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) → P x y ∈ S)
    (trip : ∀ x y z : ∀ t, Fin (N t),
      (∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) →
      ∃ T, Admissible S T ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z)
    (e : ℝ) (he : 0 < e) :
    ∃ k, 0 < k ∧ k ≤ e ∧ ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, x ≠ y → ∃ Q ∈ S, Approx e k (tab (c t) x y) Q) ∧
      OnThree (c t) S (Approx e k) ∧ OnFour (c t) S e k := by
  let G (t : ℕ) (v : Fin 4 → Fin (N t)) (b : ℝ) :=
    ∃ D : Fin 4 → Fin 4 → PairTable,
      (∀ i j, v i ≠ v j → D i j ∈ S ∧ Approx e b (tab (c t) (v i) (v j)) (D i j)) ∧
      ∀ i j l, v i ≠ v j → v i ≠ v l → v j ≠ v l → ∃ T, Admissible S T ∧
        xy T = D i j ∧ xz T = D i l ∧ yz T = D j l
  have mono (t v a b) (hab : a ≤ b) (h : G t v b) : G t v a := by
    obtain ⟨D,hp',ht⟩ := h
    exact ⟨D, fun i j h' => ⟨(hp' i j h').1, L1_weaken hab (hp' i j h').2⟩, ht⟩
  have seq (v : ∀ t, Fin 4 → Fin (N t)) :
      ∃ b, 0 < b ∧ ∀ᶠ t in (U : Filter ℕ), G t (v t) b := by
    let x (i : Fin 4) (t : ℕ) := v t i
    let D (i j : Fin 4) := P (x i) (x j)
    let A (t : ℕ) (i j : Fin 4) := tab (c t) (v t i) (v t j)
    have close : ∀ᶠ t in (U : Filter ℕ), ∀ i j, Close e (A t i j) (D i j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        L1_close (A := fun t => A t i j) he (hp (x i) (x j))
    obtain ⟨b,hb,positive⟩ := L1_positive D A (fun i j => hp (x i) (x j))
    have stable : ∀ᶠ t in (U : Filter ℕ), ∀ i j, v t i ≠ v t j →
        ∀ᶠ u in (U : Filter ℕ), v u i ≠ v u j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases h : ∀ᶠ u in (U : Filter ℕ), v u i ≠ v u j
      · exact Eventually.of_forall fun _ _ => h
      exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)).mono
        fun _ hh hne => (hh hne).elim
    refine ⟨b,hb,?_⟩
    filter_upwards [close, positive, stable] with t ht ht' h
    refine ⟨D, fun i j hne => ⟨pair (x i) (x j) (h i j hne), ht i j, ht' i j⟩, ?_⟩
    intro i j l hij hil hjl
    exact trip (x i) (x j) (x l) ((h i j hij).and ((h i l hil).and (h j l hjl)))
  obtain ⟨b,hb,got⟩ := L1_uniform hu (fun t _ => ⟨0,hn t⟩) G mono seq
  let k := min b e
  refine ⟨k, lt_min hb he, min_le_right _ _, ?_⟩
  filter_upwards [got] with t ht
  have ok (v : Fin 4 → Fin (N t)) := mono t v k b (min_le_left _ _) (ht v)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨D, hd, -⟩ := ok ![x,y,y,y]
    exact ⟨D 0 1, hd 0 1 hxy⟩
  · intro x y z hxy hxz hyz
    obtain ⟨D, hd, ht'⟩ := ok ![x,y,z,z]
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := ht' 0 1 2 hxy hxz hyz
    refine ⟨T,hT,?_⟩
    rw [h₁,h₂,h₃]
    exact ⟨(hd 0 1 hxy).2, (hd 0 2 hxz).2, (hd 1 2 hyz).2⟩
  intro v hv
  obtain ⟨D, hd, ht'⟩ := ok v
  exact ⟨D, fun i j hij => hd i j (hv.ne hij),
    fun i j l hij hil hjl => ht' i j l (hv.ne hij) (hv.ne hil) (hv.ne hjl)⟩

open Filter Topology in
theorem L1_absent {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    {P : (∀ t, Fin (N t)) → (∀ t, Fin (N t)) → PairTable}
    (hp : ∀ x y i j, Tendsto (fun t => tab (c t) (x t) (y t) i j)
      (U : Filter ℕ) (𝓝 (P x y i j)))
    {S : Set PairTable}
    (rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t), (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y) :
    ∀ᶠ t in (U : Filter ℕ), (∀ x y, ¬ Opp (c t) x y) → ∀ Q ∈ S, ¬ Hits (1 / 800) Q := by
  by_cases h : ∀ Q ∈ S, ¬ Hits (1 / 800) Q
  · exact Eventually.of_forall fun _ _ => h
  push Not at h
  obtain ⟨Q,hQ,p,a,b,d⟩ := h
  obtain ⟨x,y,hd,rfl⟩ := rep Q hQ
  have hl : (1 : ℝ) / 1000 < 1 / 800 := by norm_num
  have aa := ((hp x y (p 0) (p 1)).add (hp x y (p 1) (p 0))).eventually_const_lt (hl.trans a)
  have bb := ((hp x y (p 2) (p 3)).add (hp x y (p 3) (p 2))).eventually_const_lt (hl.trans b)
  have dd := ((hp x y (p 4) (p 5)).add (hp x y (p 5) (p 4))).eventually_const_lt (hl.trans d)
  filter_upwards [hd,aa,bb,dd] with t hne ha hb hd'
  intro hn
  exact (hn (x t) (y t) ⟨hne,p,ha,hb,hd'⟩).elim

open Filter in
theorem L1_near {U : Ultrafilter ℕ} {N : ℕ → ℕ} {c : ∀ t, Paint (N t)} {S : Set PairTable}
    (chart : ∀ e : ℝ, 0 < e → ∃ k, 0 < k ∧ k ≤ e ∧ ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, x ≠ y → ∃ Q ∈ S, Approx e k (tab (c t) x y) Q) ∧
      OnThree (c t) S (Approx e k) ∧ OnFour (c t) S e k)
    (absent : ∀ᶠ t in (U : Filter ℕ),
      (∀ x y, ¬ Opp (c t) x y) → ∀ Q ∈ S, ¬ Hits (1 / 800) Q)
    (e : ℝ) (he : 0 < e) :
    ∃ k, ∀ᶠ t in (U : Filter ℕ), Near (c t) e k S := by
  obtain ⟨r,hr,hre,ha⟩ := chart e he
  obtain ⟨k,hk,hkr,hb⟩ := chart r hr
  obtain ⟨b,_,_,hd⟩ := chart k hk
  refine ⟨k,?_⟩
  filter_upwards [ha,hb,hd,absent] with t a b' d ab
  refine ⟨⟨hk,hkr.trans hre⟩, ?_, ?_, ⟨r,hkr,hre,a.2.1,b'.2.2⟩, ?_, ab⟩
  · intro x y hxy
    obtain ⟨Q,hQ,h⟩ := a.1 x y hxy
    exact ⟨Q,hQ,L1_weaken hkr h⟩
  · intro x y z hxy hxz hyz
    obtain ⟨T,hT,h₁,h₂,h₃⟩ := a.2.1 x y z hxy hxz hyz
    exact ⟨T,hT,L1_weaken hkr h₁,L1_weaken hkr h₂,L1_weaken hkr h₃⟩
  intro x y z hxy hxz hyz
  obtain ⟨T,hT,h₁,h₂,h₃⟩ := d.2.1 x y z hxy hxz hyz
  exact ⟨T,hT,h₁.1,h₂.1,h₃.1⟩

open Filter Topology in
open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem L1_extract {N : ℕ → ℕ} {c : ∀ t, Paint (N t)}
    (hlarge : ∀ t, t + 1 ≤ N t) (hr : ∀ t, N t % 6 = 1) (hb : ∀ t, Balanced (c t))
    (hno : ∀ t, ¬ ∃ f, RainbowC6 (c t) f) (e : ℝ) (he : 0 < e) :
    ∃ t S k, Model S ∧ Near (c t) e k S := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn (t : ℕ) : 0 < N t := by have := hlarge t; omega
  have hN : Tendsto (fun t => (N t : ℝ)) (U : Filter ℕ) atTop := by
    have h : Tendsto N (U : Filter ℕ) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [(eventually_ge_atTop b).filter_mono hu] with t ht
      have := hlarge t
      omega
    exact tendsto_natCast_atTop_atTop.comp h
  choose P doub hp using fun x y => L1_pairs U hn hr hb hN x y
  let S : Set PairTable := {Q | ∃ x y : ∀ t, Fin (N t),
    (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y}
  have rep : ∀ Q ∈ S, ∃ x y : ∀ t, Fin (N t),
      (∀ᶠ t in (U : Filter ℕ), x t ≠ y t) ∧ Q = P x y := fun _ h => h
  have pair (x y : ∀ t, Fin (N t)) (h : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t) :
      P x y ∈ S := ⟨x,y,h,rfl⟩
  have ds (Q) (hQ : Q ∈ S) : Doubly Q := by
    obtain ⟨x,y,_,rfl⟩ := rep Q hQ
    exact doub x y
  have good (x y z : ∀ t, Fin (N t))
      (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t)
      (T : Cube) (ht : ∀ i j k, 0 ≤ T i j k) (a : xy T = P x y)
      (b : xz T = P x z) (d : yz T = P y z) : Admissible S T := by
    unfold Admissible
    rw [a,b,d]
    exact ⟨ht,pair x y (hd.mono fun _ h => h.1),pair x z (hd.mono fun _ h => h.2.1),
      pair y z (hd.mono fun _ h => h.2.2), L1_compatible hN hno hp x y z hd⟩
  have trip (x y z : ∀ t, Fin (N t))
      (hd : ∀ᶠ t in (U : Filter ℕ), x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
      ∃ T, Admissible S T ∧ xy T = P x y ∧ xz T = P x z ∧ yz T = P y z := by
    choose R rb rp rm using fun t => L1_observe (hn t) (hr t) (hb t) (x t) (y t)
    obtain ⟨T,_,ht,a,b,d⟩ := L1_triple hp x y z (fun t => R t (z t))
      (fun t => rb t (z t)) (fun t => rp t (z t))
    exact ⟨T,good x y z hd T ht a b d,a,b,d⟩
  have mix := L1_mix hn hr hb hN hp good
  have model : Model S := by
    refine ⟨ds, ?_, L1_capture hn hN hp ds rep mix⟩
    intro Q hQ
    obtain ⟨x,y,hxy,rfl⟩ := rep Q hQ
    obtain ⟨m,hm,_⟩ := mix x y hxy (fun _ => ∅)
    exact ⟨m,hm⟩
  obtain ⟨k,hk⟩ := L1_near (L1_chart hu hn hp pair trip) (L1_absent hp rep) e he
  obtain ⟨t,ht⟩ := hk.exists
  exact ⟨t,S,k,model,ht⟩

-- L1. Finitary extraction. k can depend on the instance.
theorem L1 (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 → ∀ c : Paint n, Balanced c →
      (¬ ∃ f, RainbowC6 c f) → ∃ S k, Model S ∧ Near c e k S := by
  classical
  by_contra h
  have bad (t : ℕ) : ∃ n : ℕ, ∃ c : Paint n,
      t + 1 ≤ n ∧ n % 6 = 1 ∧ Balanced c ∧ (¬ ∃ f, RainbowC6 c f) ∧
        ¬ ∃ S k, Model S ∧ Near c e k S := by
    by_contra h'
    apply h
    refine ⟨t + 1, ?_⟩
    intro n hn hr c hb hno
    by_contra hbad
    exact h' ⟨n, c, hn, hr, hb, hno, hbad⟩
  choose N c hlarge hr hb hno hbad using bad
  obtain ⟨t,S,k,hm,hn⟩ := L1_extract hlarge hr hb hno e he
  exact hbad t ⟨S,k,hm,hn⟩

-- Successive lists after removing type 30. The indices are stages.
def NoLoops (P : PairTable) : Prop := ∀ i, P i i = 0

def Candidate (j : ℕ) (P : PairTable) : Prop :=
  Doubly P ∧ (Inside P ∨
    (Shape P 656 ∧ (6 ≤ j → NoLoops P)) ∨
    (Shape P 920 ∧ (5 ≤ j → NoLoops P)) ∨
    ((∃ a ∈ ([1880,1884,2012,4060] : List ℕ), Shape P a) ∧ NoLoops P) ∨
    (j < 1 ∧ Shape P 760) ∨ (j < 2 ∧ Shape P 662) ∨
    (j < 3 ∧ Shape P 692) ∨ (j < 4 ∧ Shape P 657))

open scoped Classical in
noncomputable def fivePerms : Finset Perm :=
  Finset.univ.filter fun p => Shape (pmatrix p) 684

theorem admissibleMono {S R : Set PairTable} {T : Cube} (h : Admissible S T)
    (hs : S ⊆ R) : Admissible R T :=
  ⟨h.1, hs h.2.1, hs h.2.2.1, hs h.2.2.2.1, h.2.2.2.2⟩

theorem fitsMono {S R : Set PairTable} {P : PairTable} {m : Mix} (h : Fits S P m)
    (hs : S ⊆ R) : Fits R P m :=
  ⟨h.1, h.2.1, fun l hl => ⟨admissibleMono (h.2.2.1 l hl).1 hs,
    (h.2.2.1 l hl).2⟩, h.2.2.2⟩

-- L2a through L2e quantify only over bounded arrays, including the 434 slots.
theorem L2a_aux1 {α: Type} [Fintype α] (f: α → ℝ) (h: ∀ x, 0 ≤ f x)
    (a: α): f a ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ _)

theorem L2a_aux2 {Q: PairTable} (h: Doubly Q) (x y: C)
    (h0: ∀ z, z ≠ y → ¬ 0 < Q x z): Q x y = 1:= by
  have h1:= h.2.1 x
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun z _ hz =>
    le_antisymm (not_lt.mp (h0 z hz)) (h.1 _ _))] at h1
  exact h1

theorem L2a_aux3 {Q: PairTable} {x y: C} (h: Edge Q x y): Edge Q y x :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

theorem L2a_aux4 {Q: PairTable} {x y: C} (h: Edge Q x y) :
    0 < Q x y ∨ 0 < Q y x:= by
  by_contra! hn
  linarith [h.2]

theorem L2a_aux5 {S: Set PairTable} {m: Mix} {P: PairTable} (h: Fits S P m)
    {i j: C} (hij: 0 < P i j) (k: C) :
    ∃ l, 0 < m.w l ∧ 0 < m.t l i j k:= by
  have nn (l: Slot) (_: l ∈ Finset.univ): 0 ≤ m.w l * m.t l i j k:= by
    rcases (h.1 l).eq_or_lt with hl | hl
    · rw [← hl, zero_mul]
    exact mul_nonneg hl.le ((h.2.2.1 l hl).1.1 i j k)
  have hs: 0 < ∑ l, m.w l * m.t l i j k:= by
    rw [h.2.2.2]; exact div_pos hij (by norm_num)
  obtain ⟨l, -, hh⟩:= (Finset.sum_pos_iff_of_nonneg nn).mp hs
  refine ⟨l, ?_, pos_of_mul_pos_right hh (h.1 _)⟩
  rcases (h.1 l).eq_or_lt with he | he
  · rw [← he, zero_mul] at hh; exact (lt_irrefl _ hh).elim
  exact he

theorem L2a_aux6 {S: Set PairTable} {m: Mix} {P: PairTable} (h: Fits S P m)
    {i j: C} (hij: 0 < P i j) (k: C) :
    (∑ l, m.w l * (m.t l i j k / P i j)) = 1 / 6:= by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, h.2.2.2]
  field_simp

theorem L2a_aux7 {n m B b: ℕ} (hn: 0 < n) (hm: n ≤ m)
    (h0: B % 2^n = b) (h1: B / 2^n = B % 2^(m-n)) (z: ℕ) (hz: z < m) :
    B.testBit z = b.testBit (z % n):= by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases he: z < n
    · rw [Nat.mod_eq_of_lt he, ← h0, Nat.testBit_mod_two_pow]
      simp [he]
    have eq:= congrArg (fun x: ℕ => x.testBit (z-n)) h1
    simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.sub_add_cancel
      (show n ≤ z by omega), decide_eq_true (show z - n < m - n by omega),
      Bool.true_and] at eq
    rw [eq, ih (z-n) (by omega) (by omega), ← Nat.mod_eq_sub_mod (by omega: z ≥ n)]

theorem L2a_aux8 (f: C → ℕ) (z: ℕ) :
    (f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5).testBit z = true ↔
    ∃ i, (f i).testBit z = true:= by
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    exact ⟨5,h⟩
  rintro ⟨i,hi⟩
  fin_cases i <;> simp at hi <;> tauto

theorem L2a_aux9 (f: C → ℕ) (z: ℕ) :
    (f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5).testBit z = true ↔
    ∀ i, (f i).testBit z = true:= by
  simp only [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩ i
    fin_cases i <;> assumption
  intro h
  exact ⟨⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩,h 5⟩

theorem L2a_aux10 {x y r s v w: C}
    (h1: x < y) (h2: r < s) (h3: v < w)
    (a: x ≠ r) (b: x ≠ s) (c: y ≠ r) (d: y ≠ s)
    (e: x ≠ v) (f: x ≠ w) (g: y ≠ v) (h: y ≠ w)
    (i: r ≠ v) (j: r ≠ w) (k: s ≠ v) (l: s ≠ w) :
    Function.Injective ![x,y,r,s,v,w]:= by
  have:= h1.ne
  have nr:= h2.ne
  have nv:= h3.ne
  intro m n
  fin_cases m <;> fin_cases n <;> simp <;> grind

theorem Aux11 (n: ℕ) (A: ℕ → Bool) :
    ∃ z, z < 2^n ∧ ∀ i, i < n → z.testBit i = A i:= by
  induction n generalizing A with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩:= ih (fun i => A (i+1))
    refine ⟨2*b + (if A 0 then 1 else 0),?_,?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    intro i hi
    cases i with
    | zero => rw [Nat.testBit_zero]; cases A 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ,show (2*b + (if A 0 then 1 else 0))/2 = b by split <;> omega]
      exact he i (by omega)

theorem Aux12 {α: Type} (l: List α) (f: α → ℕ) {z: ℕ}
    (h: (l.foldr (fun i v => f i ||| v) 0).testBit z = true) :
    ∃ i ∈ l, (f i).testBit z = true:= by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hh|hh
    · exact ⟨a,by simp,hh⟩
    obtain ⟨i,hi,he⟩:= ih hh
    exact ⟨i,List.mem_cons_of_mem _ hi,he⟩

theorem Aux13 (z b: ℕ) (hz: z < 32768) (hb: b < 15) :
    let u:= 2^32768-1
    let p:= 2^b
    let v:= (2^p-1) * 2^p
    let w:= (u / (2^(p*2)-1)) * v
    w.testBit z = z.testBit b:= by
  intro u p v w
  have hh: ∀ i: Fin 15, let p:= 2^i.val; let v:= (2^p-1) * 2^p
      let w:= (u / (2^(p*2)-1)) * v
      0 < p * 2 ∧ p * 2 ≤ 32768 ∧ w % 2^(p*2) = v ∧ w / 2^(p*2) = w % 2^(32768-p*2):= by
    decide +kernel
  have h1: 0 < p * 2 ∧ p * 2 ≤ 32768 ∧ w % 2^(p*2) = v ∧
      w / 2^(p*2) = w % 2^(32768-p*2):= hh ⟨b,hb⟩
  rw [L2a_aux7 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 z hz]
  unfold v
  rw [Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_eq_decide_div_mod_eq]
  change _ = decide (z / p % 2 = 1)
  rw [← Nat.mod_mul_right_div_self z p 2]
  have lt:= Nat.mod_lt z h1.1
  have hp: 0 < p:= by omega
  let r:= z % (p*2)
  have h2: r / p = 1 ↔ p ≤ r:= by
    have le: r / p < 2:= Nat.div_lt_of_lt_mul lt
    have lo: r / p < 1 ↔ r < p:= by rw [Nat.div_lt_iff_lt_mul hp,one_mul]
    omega
  change (decide (p ≤ r) && decide (r - p < p)) = decide (r / p = 1)
  simp [h2, show r - p < p by omega]

theorem Aux14 (T: Cube) (ht: ∀ x y z, 0 ≤ T x y z)
    (tx: ∀ x, ∑ y, ∑ z, T x y z = 1) (ty: ∀ y, ∑ x, ∑ z, T x y z = 1)
    (tz: ∀ z, ∑ x, ∑ y, T x y z = 1)
    (W: C → C → C → ℤ) (m: ℤ) (u v w: C → ℤ)
    (hu: ∑ x, u x = 0) (hv: ∑ y, v y = 0) (hw: ∑ z, w z = 0)
    (hh: ∀ x y z, 0 < T x y z → 0 ≤ m * W x y z + u x + v y + w z) :
    let s:= ∑ x, ∑ y, ∑ z, (W x y z: ℝ) * T x y z
    0 ≤ m * s ∧ (m * s = 0 →
      ∀ x y z, 0 < T x y z → m * W x y z + u x + v y + w z = 0):= by
  intro s
  let F (x y z: C):= ((m * W x y z + u x + v y + w z: ℤ): ℝ) * T x y z
  have hf (x y z: C): 0 ≤ F x y z:= by
    unfold F
    rcases (ht x y z).eq_or_lt with h|h
    · rw [← h,mul_zero]
    exact mul_nonneg (Int.cast_nonneg (hh x y z h)) h.le
  have eq: ∑ x, ∑ y, ∑ z, F x y z = m * s:= by
    have h1: ∑ x, ∑ y, ∑ z, (u x: ℝ) * T x y z = 0:= by
      simp_rw [← Finset.mul_sum,tx,mul_one]
      exact_mod_cast hu
    have h2: ∑ x, ∑ y, ∑ z, (v y: ℝ) * T x y z = 0:= by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,ty,mul_one]
      exact_mod_cast hv
    have h3: ∑ x, ∑ y, ∑ z, (w z: ℝ) * T x y z = 0:= by
      have sc (x: C): (∑ y, ∑ z, (w z: ℝ) * T x y z) =
          ∑ z, ∑ y, (w z: ℝ) * T x y z:= Finset.sum_comm
      simp_rw [sc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,tz,mul_one]
      exact_mod_cast hw
    simp only [F,s,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,h1,h2,h3,
      add_zero,mul_assoc,Finset.mul_sum]
  rw [← eq]
  have nn (x y): 0 ≤ ∑ z, F x y z:= Finset.sum_nonneg fun z _ => hf x y z
  have n (x): 0 ≤ ∑ y, ∑ z, F x y z:= Finset.sum_nonneg fun y _ => nn x y
  refine ⟨Finset.sum_nonneg fun x _ => n x,?_⟩
  intro h x y z hp
  have h1:= (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => n x)).mp h x (Finset.mem_univ _)
  have h2:= (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => nn x y)).mp h1 y (Finset.mem_univ _)
  have h3:= (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hf x y z)).mp h2 z (Finset.mem_univ _)
  have hh':= (mul_eq_zero.mp h3).resolve_right hp.ne'
  exact_mod_cast hh'

theorem Aux15 {m: Mix} {P: PairTable} {S: Set PairTable} (h: Fits S P m)
    (p: Perm) (W: C → C → C → ℤ) (hw: ∀ x y, ∑ z, W x y z = 0) :
    let F (l: Slot):= ∑ x, ∑ y, ∑ z, (W x y z: ℝ) * m.t l (p x) (p y) (p z)
    (∑ l, m.w l * F l) = 0:= by
  intro F
  have eq (x y z: C): (∑ i, m.w i * ((W x y z: ℝ) * m.t i (p x) (p y) (p z))) =
      W x y z * (P (p x) (p y) / 6):= by
    rw [← h.2.2.2 (p x) (p y) (p z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have ev (x y: C): (∑ i, ∑ z, m.w i * ((W x y z: ℝ) * m.t i (p x) (p y) (p z))) = 0:= by
    rw [Finset.sum_comm]
    simp_rw [eq]
    rw [← Finset.sum_mul,← Int.cast_sum, hw,Int.cast_zero,zero_mul]
  have ev' (x: C): (∑ i, ∑ y, ∑ z, m.w i * ((W x y z: ℝ) * m.t i (p x) (p y) (p z))) = 0:= by
    rw [Finset.sum_comm]
    simp [ev]
  simp only [F,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ev']

theorem Az {m: Mix} {P: PairTable} {S: Set PairTable} (h: Fits S P m)
    {F: Slot → ℝ} (total: ∑ l, m.w l * F l = 0)
    (nn: ∀ l, 0 < m.w l → 0 ≤ F l) (l: Slot) (hl: 0 < m.w l): F l = 0:= by
  have pos (i: Slot) (_: i ∈ Finset.univ): 0 ≤ m.w i * F i:= by
    rcases (h.1 i).eq_or_lt with e|e
    · rw [← e,zero_mul]
    exact mul_nonneg e.le (nn i e)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp total l
    (Finset.mem_univ _))).resolve_left hl.ne'

theorem Aux16 {P: PairTable} (p: Perm)
    (hs: ∀ i k: C, i < k → (Edge P (p i) (p k) ↔ (684: ℕ).testBit (bitIndex i k) = true))
    (x y: C) :
    Edge P (p x) (p y) ↔
      (decide (x ≠ y) && (684: ℕ).testBit (bitIndex (min x y) (max x y))) = true:= by
  by_cases h: x = y
  · simp [h,Edge]
  rw [decide_eq_true h, Bool.true_and]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]; exact hs x y hl
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs y x hl]
  exact ⟨L2a_aux3,L2a_aux3⟩


def Aex (f: C → ℕ):= f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
def Aal (f: C → ℕ):= f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
def AX (b: ℕ):= ((2^32768-1) / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
def AB (x y: C):= AX (bitIndex (min x y) (max x y))
def Aban (A: C → C → Bool) (v w: C):= Aex fun x => Aex fun y =>
  if x < y && A x y then Aex fun r => Aex fun s =>
    if r < s && x != r && x != s && y != r && y != s &&
        x != v && x != w && y != v && y != w &&
        r != v && r != w && s != v && s != w then AB r s
    else 0
  else 0

-- Bit z addresses one possible support of Q. A bad cell excludes all bits
-- for which it could occur, with the last two supports in either order.
def Acover (F: C → C → Bool) (one: C → C → C → ℕ) (q: C → C)
    (sw: Bool) (valid: C → C → C → Bool) :=
  let ex:= Aex
  (2^32768-1) ^^^ ex fun x => ex fun y =>
    if x = y ∨ F x y = true then ex fun k =>
      if valid x y k then 0 else
      if sw then one (q y) (q x) (q k) else one (q x) (q y) (q k)
    else 0

theorem Aworks (F: C → C → Bool) (one: C → C → C → ℕ) (q: C → C)
    (sw: Bool) (valid: C → C → C → Bool) (z: ℕ)
    (hu: (2^32768-1: ℕ).testBit z = true) (cov: (Acover F one q sw valid).testBit z = true)
    (x y k: C) (he: x = y ∨ F x y = true)
    (hh: (if sw then one (q y) (q x) (q k) else one (q x) (q y) (q k)).testBit z = true) :
    valid x y k = true:= by
  let ex:= Aex
  let entry (x y k: C):= if valid x y k then 0 else
    if sw then one (q y) (q x) (q k) else one (q x) (q y) (q k)
  let row (x y: C):= if x = y ∨ F x y = true then ex (entry x y) else 0
  by_contra h'
  have hit: (ex fun x => ex (row x)).testBit z = true:= by
    apply (L2a_aux8 (fun x => ex (row x)) z).mpr
    refine ⟨x,(L2a_aux8 (row x) z).mpr ⟨y,?_⟩⟩
    unfold row
    rw [if_pos he]
    apply (L2a_aux8 (entry x y) z).mpr
    exact ⟨k, by unfold entry; rw [if_neg h']; exact hh⟩
  change ((2^32768-1) ^^^ ex (fun x => ex (row x))).testBit z = true at cov
  rw [Nat.testBit_xor,hu,hit] at cov
  contradiction

def Aa (b: ℕ) (x y: C):= decide (x ≠ y) && b.testBit (bitIndex (min x y) (max x y))

def Afive (x y k: C): ℤ :=
  let adj:= Aa
  if x = 5 ∨ y = 5 then 0
  else if x = y then
    if k = 5 then -8 else if k = x then 4 else if adj 684 x k then 0 else 2
  else if adj 684 x y then
    if k = 5 then -6 else if k = x ∨ k = y then 2
    else if adj 684 x k || adj 684 y k then 1 else 0
  else 0

set_option synthInstance.maxSize 4096 in
def Avalid (b: ℕ) (x y k: C): Bool :=
  let W:= Afive
  let f: C → C:= ![4,5,1,3,2,0]
  let g: C → C:= ![3,2,5,1,4,0]
  let good (i j: C) (mode: ℕ) (x y k: C) :=
    if mode = 0 then ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)
    else (x = y → W x y k ≠ 2) ∧ ¬ (y = 0 ∧ k = 0) ∧
      (if mode = 1 then x = 5 → k = 5
       else (x ≠ y ∨ x = 5) → k = (if mode = 2 then f x else g x))
  let bm (b: ℕ):= (((b >>> 0) % 256: ℕ): ℤ)
  let bu (b: ℕ) (t: ℕ) (x: C):= ((((b >>> (16+8*(6*t+x.val)))) % 256: ℕ): ℤ) - 128
  let bi (b: ℕ):= (⟨((b >>> 8) % 8) % 6, Nat.mod_lt _ (by decide)⟩: C)
  let bj (b: ℕ):= (⟨((b >>> 11) % 8) % 6, Nat.mod_lt _ (by decide)⟩: C)
  let bk (b: ℕ):= (b >>> 14) % 4
  let m:= bm b
  let u:= bu b 0; let v:= bu b 1; let w:= bu b 2
  let i:= bi b; let j:= bj b; let mode:= bk b
  let e:= m * W x y k + u x + v y + w k
  decide (0 ≤ e ∧ (e = 0 → good i j mode x y k))

-- For the five-cycle, store m, i, j, mode and 18 biased signed bytes.
def Ablocks: List ℕ:= [0x8080808080808080808080808080808080804001,0x8080808080808080808080808080808080802100,0x8c7d807d7a80767f857c7f8b7e7e7e8181841803,0x8b79797f7f857f7f7c7f82857c7c7f827f881803,0x84846c907884836b7d6b89a179797f857f8b2006,0x8c7c7a807e80817d817f81817f7f7f7f81831802,0x90877b7e78787e7e817e84817281818484841803,0xa0a070647c70954d838989897b7b817b87871806,0x8e8e5e9a5e8e775fa1539b9b7b7b817b87871806,0x8c7c7a807e807f7f7f7f8183817d817f81811802,0x8d8d8d6f6f7b5d5d8d938d99a87e4e7e848a8006,0x89897f7d79797880807e84867f7f7f7f81831802,0x7e7e7e7e8a7e877b6f756fab7b7b7b8187871106,0xb49c6c6c6c6c85857f8579798f777d7783831806,0x8c8c8c7474748b67678b918b818181817b811803,0x8b8b8b855b7f876f6f6987ab6e6e8092868c1806,0xa0a070647c707b7b817b8787954d838989891806,0x8d8d578d758d79738e708b8b7a7a957a7d801803,0x8b8b8b855b7f6e6e8092868c876f6f6987ab1806,0x8e8e5e9a5e8e7b7b817b8787775fa1539b9b1806,0x8b8b8b7385677e7e727e8a8a7d6b778f9b771806,0x7e7e7e7e8a7e7b7b7b818787877b6f756fab1106,0x8d8d578d758d7a7a957a7d8079738e708b8b1803]

theorem Aux47 (P: PairTable) (p: Perm) :
    ∃ z: ℕ, z < 32768 ∧ ∀ x y: C, x < y →
      (Edge P (p x) (p y) ↔ z.testBit (bitIndex x y) = true):= by
  classical
  let flag (i: ℕ):= decide (∃ x y: C, x < y ∧ bitIndex x y = i ∧ Edge P (p x) (p y))
  obtain ⟨z,hz,hb⟩:= Aux11 15 flag
  have n: ∀ x y: C, x < y → bitIndex x y < 15:= by decide +kernel
  have uniq: ∀ x y r s: C, x < y → r < s → bitIndex x y = bitIndex r s →
      x = r ∧ y = s:= by decide +kernel
  refine ⟨z,hz,?_⟩
  intro x y hxy
  rw [hb _ (n _ _ hxy)]
  unfold flag
  rw [decide_eq_true_eq]
  refine ⟨fun he => ⟨x,y,hxy,rfl,he⟩,?_⟩
  rintro ⟨r,s,hrs,he,hh⟩
  obtain ⟨rfl,rfl⟩:= uniq _ _ _ _ hrs hxy he
  exact hh

theorem Abits {P Q R: PairTable} (p: Perm) (A: C → C → Bool)
    (low: ∀ i j, A i j = true → Edge P (p i) (p j)) (com: Compatible P Q R) :
  let ex:= Aex
  let U:= 2^32768-1
  let B:= AB
  let ban:= Aban A

  ∃ z, U.testBit z = true ∧
    (∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true) ∧
    (∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False):= by
  intro ex U B ban
  obtain ⟨z,hz,hb⟩:= Aux47 Q p
  have hu: U.testBit z = true:= by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have n: ∀ x y: C, x < y → bitIndex x y < 15:= by decide +kernel
  have left (x y: C) (hxy: x < y) :
      (B x y).testBit z = true ↔ Edge Q (p x) (p y):= by
    unfold B AB
    rw [min_eq_left hxy.le,max_eq_right hxy.le]
    have e:= Aux13 z (bitIndex x y) hz (n x y hxy)
    change (AX (bitIndex x y)).testBit z = _ at e
    rw [e,← hb _ _ hxy]
  have both (x y: C) (h: Edge Q (p x) (p y)): (B x y).testBit z = true:= by
    rcases lt_or_gt_of_ne (show x ≠ y from fun h' => h.1 (congrArg p h')) with he|he
    · exact (left x y he).mpr h
    rw [show B x y = B y x by unfold B AB; rw [min_comm x y,max_comm x y]]
    exact (left y x he).mpr (L2a_aux3 h)
  have right (v w: C) (he: Edge R (p v) (p w)) (h: (ban v w).testBit z = true): False:= by
    let K (x y r s: C):= if r < s && x != r && x != s && y != r && y != s &&
          x != v && x != w && y != v && y != w &&
          r != v && r != w && s != v && s != w then B r s else 0
    let Y (x y: C):= if x < y && A x y then ex fun r => ex (K x y r) else 0
    obtain ⟨x,hx⟩:= (L2a_aux8 (fun x => ex (Y x)) z).mp h
    obtain ⟨y,hy⟩:= (L2a_aux8 (Y x) z).mp hx
    unfold Y at hy
    split at hy
    case isFalse => simp at hy
    rename_i hh
    obtain ⟨r,hr⟩:= (L2a_aux8 (fun r => ex (K x y r)) z).mp hy
    obtain ⟨s,ht⟩:= (L2a_aux8 (K x y r) z).mp hr
    unfold K at ht
    split at ht
    case isFalse => simp at ht
    rename_i hd
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hh hd
    obtain ⟨h1,ha⟩:= hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,xr⟩,xs⟩,yr⟩,ys⟩,xv⟩,xw⟩,yv⟩,yw⟩,rv⟩,rw'⟩,sv⟩,sw⟩:= hd
    have hep:= low x y ha
    have heq:= (left _ _ h2).mp ht
    rcases lt_or_gt_of_ne (show v ≠ w from fun h' => he.1 (congrArg p h')) with e|e
    · have inj:= L2a_aux10 h1 h2 e xr xs yr ys xv xw yv yw rv rw' sv sw
      exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,he⟩
    have inj:= L2a_aux10 h1 h2 e xr xs yr ys xw xv yw yv rw' rv sw sv
    exact com ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,hep,heq,L2a_aux3 he⟩
  exact ⟨z,hu,both,right⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
theorem Aux40 {P Q R: PairTable} (com: Compatible P Q R) (p: Perm)
    (hs: ∀ i k: C, i < k → (Edge P (p i) (p k) ↔ (684: ℕ).testBit (bitIndex i k) = true)) :
  let adj:= Aa
  let W:= Afive
  let f: C → C:= ![4,5,1,3,2,0]
  let g: C → C:= ![3,2,5,1,4,0]
  let good (i j: C) (mode: ℕ) (x y k: C) :=
    if mode = 0 then ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)
    else (x = y → W x y k ≠ 2) ∧ ¬ (y = 0 ∧ k = 0) ∧
      (if mode = 1 then x = 5 → k = 5
       else (x ≠ y ∨ x = 5) → k = (if mode = 2 then f x else g x))
  ∃ q: Perm, q 5 = 5 ∧ (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
    (∀ x y k, W (q x) (q y) (q k) = W x y k) ∧
    ∃ (m: ℤ) (u v w: C → ℤ) (i j: C) (mode: ℕ),
      0 ≤ m ∧ (m = 0 → mode = 0) ∧ (mode = 0 → adj 684 i j = true) ∧
      (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
      ∀ x y k: C, (x = y ∨ adj 684 x y = true) →
        (x = k ∨ Edge Q (p (q x)) (p (q k))) → (y = k ∨ Edge R (p (q y)) (p (q k))) →
        let e:= m * W x y k + u x + v y + w k
        0 ≤ e ∧ (e = 0 → good i j mode x y k):= by
  intro adj W f g good
  let autos: List (C → C):= [![0,1,2,3,4,5],
    ![0,2,1,4,3,5],
    ![1,0,3,2,4,5],
    ![1,3,0,4,2,5],
    ![2,0,4,1,3,5],
    ![2,4,0,3,1,5],
    ![3,1,4,0,2,5],
    ![3,4,1,2,0,5],
    ![4,2,3,0,1,5],
    ![4,3,2,1,0,5]]
  let blocks:= Ablocks
  let bm (b: ℕ):= (((b >>> 0) % 256: ℕ): ℤ)
  let bu (b: ℕ) (t: ℕ) (x: C):= ((((b >>> (16+8*(6*t+x.val)))) % 256: ℕ): ℤ) - 128
  let bi (b: ℕ):= (⟨((b >>> 8) % 8) % 6, Nat.mod_lt _ (by decide)⟩: C)
  let bj (b: ℕ):= (⟨((b >>> 11) % 8) % 6, Nat.mod_lt _ (by decide)⟩: C)
  let bk (b: ℕ):= (b >>> 14) % 4
  have real: ∀ q ∈ autos, (∀ x y, q x = q y → x = y) ∧ q 5 = 5 ∧
      (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
      ∀ x y z, W (q x) (q y) (q z) = W x y z:= by
    have check: autos.all (fun q => decide ((∀ x y, q x = q y → x = y) ∧ q 5 = 5 ∧
      (∀ x y, adj 684 (q x) (q y) = adj 684 x y) ∧
      ∀ x y z, W (q x) (q y) (q z) = W x y z)) = true:= by decide +kernel
    exact fun q hq => of_decide_eq_true ((List.all_eq_true.mp check) q hq)
  have proof: ∀ b ∈ blocks,
      let m:= bm b
      let u:= bu b 0; let v:= bu b 1; let w:= bu b 2
      let i:= bi b; let j:= bj b; let mode:= bk b
      0 ≤ m ∧ (m = 0 → mode = 0) ∧ (mode = 0 → adj 684 i j = true) ∧
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 0 ∧
      v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 ∧
      w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0:= by decide +kernel
  let U:= 2^32768-1
  let B:= AB
  let ban:= Aban (adj 684)
  let one (x y k: C):= (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let covers (q: C → C) (b: ℕ):= Acover (adj 684) one q false (Avalid b)
  have covered: blocks.foldr (fun b l => (autos.foldr (fun q r =>
      covers q b ||| r) 0) ||| l) 0 = U:= by decide +kernel
  obtain ⟨z,hu,both,right⟩:= Abits p (adj 684) (fun x y h => (Aux16 p hs x y).mpr h) com
  change U.testBit z = true at hu
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have hc:= hu
  rw [← covered] at hc
  obtain ⟨b,mem,hc⟩:= Aux12 blocks
    (fun b => autos.foldr (fun q r => covers q b ||| r) 0) hc
  let m:= bm b
  let u:= bu b 0
  let v:= bu b 1
  let w:= bu b 2
  let i:= bi b
  let j:= bj b
  let mode:= bk b
  obtain ⟨r,hr,hc⟩:= Aux12 autos (fun q => covers q b) hc
  obtain ⟨inj,rf,ra,rw'⟩:= real r hr
  let q: Perm:= Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  obtain ⟨hm,hz',he,hu',hv',hw'⟩:= proof _ mem
  refine ⟨q,rf,ra,rw',m,u,v,w,i,j,mode,hm,hz',he,by rw [Fin.sum_univ_six]; exact hu',
    by rw [Fin.sum_univ_six]; exact hv',by rw [Fin.sum_univ_six]; exact hw',?_⟩
  intro x y k e1 e2 e3
  have hon: (one (q x) (q y) (q k)).testBit z = true:= by
    unfold one
    rw [Nat.testBit_and,Bool.and_eq_true]
    constructor
    · split
      · exact hu
      next h => exact both _ _ (e2.resolve_left (fun h' => h (congrArg q h')))
    split
    · exact hu
    next h =>
      rw [Nat.testBit_xor,hu,Bool.true_xor,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (right _ _ (e3.resolve_left (fun h' => h (congrArg q h'))))
  have ok:= Aworks (adj 684) one q false (Avalid b) z hu hc x y k e1 hon
  unfold Avalid at ok
  exact of_decide_eq_true ok

theorem Amove {P: PairTable} {T: Cube} (hp: Doubly P) (hn: ∀ x y z, 0 ≤ T x y z)
    (hb: Doubly (xz T)) (hd: Doubly (yz T)) (eq: xy T = P)
    (p q: Perm) (W: C → C → C → ℤ) (pres: ∀ x y z, W (q x) (q y) (q z) = W x y z) :
  let r:= q.trans p
  let D (x y k: C):= T (r x) (r y) (r k)
  (∀ x y, ∑ k, D x y k = P (r x) (r y)) ∧
  (∀ x, ∑ y, ∑ k, D x y k = 1) ∧ (∀ y, ∑ x, ∑ k, D x y k = 1) ∧
  (∀ k, ∑ x, ∑ y, D x y k = 1) ∧
  (∀ x y z, 0 < D x y z → (x = y ∨ Edge P (r x) (r y)) ∧
    (x = z ∨ Edge (xz T) (r x) (r z)) ∧ (y = z ∨ Edge (yz T) (r y) (r z))) ∧
  (∑ x, ∑ y, ∑ z, (W x y z: ℝ) * D x y z) =
    ∑ x, ∑ y, ∑ z, (W x y z: ℝ) * T (p x) (p y) (p z):= by
  intro r D
  have xyD (x y: C): ∑ k, D x y k = P (r x) (r y):= by
    rw [← eq]; exact r.sum_comp (T (r x) (r y))
  have tx (x: C): ∑ y, ∑ k, D x y k = 1:= by
    simp_rw [xyD]; exact (r.sum_comp (P (r x))).trans (hp.2.1 _)
  have ty (y: C): ∑ x, ∑ k, D x y k = 1:= by
    simp_rw [xyD]
    exact (r.sum_comp (fun t => P t (r y))).trans (hp.2.2 _)
  have tz (k: C): ∑ x, ∑ y, D x y k = 1:= by
    have dd (x: C): ∑ y, D x y k = xz T (r x) (r k):= r.sum_comp (fun t => T (r x) t (r k))
    simp_rw [dd]
    exact (r.sum_comp (fun t => xz T t (r k))).trans (hb.2.2 _)
  have bounds (x y z: C) (h: 0 < D x y z) :
      (x = y ∨ Edge P (r x) (r y)) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
      (y = z ∨ Edge (yz T) (r y) (r z)):= by
    have a: 0 < P (r x) (r y):= by
      rw [← eq]; exact h.trans_le (L2a_aux1 _ (hn (r x) (r y)) (r z))
    have b: 0 < xz T (r x) (r z):= h.trans_le (L2a_aux1 _ (fun y => hn (r x) y (r z)) (r y))
    have c: 0 < yz T (r y) (r z):= h.trans_le (L2a_aux1 _ (fun x => hn x (r y) (r z)) (r x))
    refine ⟨?_,?_,?_⟩
    · by_cases e: x = y
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg a (hp.1 _ _)⟩
    · by_cases e: x = z
      · exact Or.inl e
      exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
    by_cases e: y = z
    · exact Or.inl e
    exact Or.inr ⟨r.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
  refine ⟨xyD,tx,ty,tz,bounds,?_⟩
  let A (x y z: C):= (W x y z: ℝ) * T (p x) (p y) (p z)
  have e1 (x y: C): ∑ z, (W x y z: ℝ) * D x y z = ∑ z, A (q x) (q y) z:= by
    rw [← Equiv.sum_comp q (A (q x) (q y))]
    apply Finset.sum_congr rfl
    intro z _
    unfold A
    rw [show W (q x) (q y) (q z) = W x y z from pres x y z]
    rfl
  have e2 (x: C): (∑ y, ∑ z, A (q x) (q y) z) = ∑ y, ∑ z, A (q x) y z :=
    Equiv.sum_comp q (fun y => ∑ z, A (q x) y z)
  simp_rw [e1,e2]
  exact Equiv.sum_comp q (fun x => ∑ y, ∑ z, A x y z)

theorem Aux44 {P: PairTable} (hp: Doubly P) (p: Perm)
    (hs: ∀ i k: C, i < k → (Edge P (p i) (p k) ↔ (684: ℕ).testBit (bitIndex i k) = true))
    {T: Cube} (ht: Admissible {Q | Doubly Q} T) (eq: xy T = P) :
  let adj:= Aa
  let W:= Afive
  let f: C → C:= ![4,5,1,3,2,0]
  let g: C → C:= ![3,2,5,1,4,0]
  let s:= ∑ x, ∑ y, ∑ z, (W x y z: ℝ) * T (p x) (p y) (p z)
  0 ≤ s ∧ (s = 0 →
    (∀ x z, 0 < T (p x) (p x) (p z) → W x x z ≠ 2) ∧
    yz T ≠ pmatrix (Equiv.refl C) ∧
    ∃ q: Perm, q 5 = p 5 ∧
      ((∀ i k, 0 < T (q 5) (q i) (q k) → i = 5 → k = 5) ∨
       ∃ F ∈ ([f,g]: List (C → C)), ∀ x y z, 0 < T (q x) (q y) (q z) →
        (x ≠ y ∨ x = 5) → z = F x)):= by
  intro adj W f g s
  obtain ⟨hn,-,hb,hd,hc⟩:= ht
  rw [eq] at hc
  change Doubly (xz T) at hb
  change Doubly (yz T) at hd
  obtain ⟨q,fix,aut,pres,m,u,v,w,i,j,mode,hm,hm0,edge,hu,hv,hw,hbnd⟩:= Aux40 hc p hs
  let r:= q.trans p
  let D (x y k: C):= T (r x) (r y) (r k)
  have he (x y: C): Edge P (r x) (r y) ↔ adj 684 x y = true :=
    (Aux16 p hs (q x) (q y)).trans (by change adj 684 (q x) (q y) = true ↔ _; rw [show adj 684 (q x) (q y) = adj 684 x y from aut x y])
  obtain ⟨xyD,tx,ty,tz,raw,eqs⟩:= Amove hp hn hb hd eq p q W pres
  change (∑ x, ∑ y, ∑ z, (W x y z: ℝ) * D x y z) = s at eqs
  have bounds (x y z: C) (h: 0 < D x y z) :
      (x = y ∨ adj 684 x y = true) ∧ (x = z ∨ Edge (xz T) (r x) (r z)) ∧
      (y = z ∨ Edge (yz T) (r y) (r z)):= by
    rw [← he]
    exact raw x y z h
  have non (x y z: C) (h: 0 < D x y z): 0 ≤ m * W x y z + u x + v y + w z:= by
    obtain ⟨a,b,c⟩:= bounds x y z h
    exact (hbnd x y z a b c).1
  have dh:= Aux14 D (fun x y z => hn _ _ _) tx ty tz W m u v w hu hv hw non
  dsimp only at dh
  rw [eqs] at dh
  have eh (hh: (m: ℝ) * s = 0) (x y z: C) (pos: 0 < D x y z) :=
    (hbnd x y z (bounds _ _ _ pos).1 (bounds _ _ _ pos).2.1
      (bounds _ _ _ pos).2.2).2 (dh.2 hh x y z pos)
  have live (hh: (m: ℝ) * s = 0): mode ≠ 0:= by
    intro hm'
    have h0:= (he _ _).mpr (edge hm')
    have get (x y: C) (hxy: 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i):= by
      rw [← xyD] at hxy
      obtain ⟨z,-,hp'⟩:= (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      have hg:= eh hh x y z hp'
      simp only [if_pos hm'] at hg
      exact hg
    rcases L2a_aux4 h0 with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have pos: 0 < m:= by
    rcases hm.eq_or_lt with e|e
    · exact (live (by rw [← e,Int.cast_zero,zero_mul]) (hm0 e.symm)).elim
    exact e
  refine ⟨(mul_nonneg_iff_of_pos_left (Int.cast_pos.mpr pos: (0: ℝ) < m)).mp dh.1, ?_⟩
  intro hz
  have hh: (m: ℝ) * s = 0:= by rw [hz,mul_zero]
  have hl:= live hh
  have rule (x y z: C) (hx: 0 < D x y z) :=
    eh hh x y z hx
  refine ⟨?_,?_,r,show p (q 5) = p 5 by rw [fix],?_⟩
  · intro x z hx
    obtain ⟨x,rfl⟩:= q.surjective x
    obtain ⟨z,rfl⟩:= q.surjective z
    have hg:= rule x x z hx
    simp only [if_neg hl] at hg
    rw [show W (q x) (q x) (q z) = W x x z from pres x x z]
    simpa [W,adj] using hg.1 trivial
  · intro hid
    have h1: 0 < ∑ x, D x 0 0:= by
      rw [show ∑ x, D x 0 0 = yz T (r 0) (r 0) from r.sum_comp (fun x => T x (r 0) (r 0)),hid]
      simp [pmatrix]
    obtain ⟨x,-,hx⟩:= (Finset.sum_pos_iff_of_nonneg
      (fun x _ => show 0 ≤ D x 0 0 from hn _ _ _)).mp h1
    have hg:= rule x 0 0 hx
    simp only [if_neg hl] at hg
    exact hg.2.1 ⟨trivial,trivial⟩
  by_cases h1: mode = 1
  · left
    intro y k hk _
    have hg:= rule 5 y k hk
    simp only [if_neg hl] at hg
    have hh':= hg.2.2
    rw [if_pos h1] at hh'
    exact hh' trivial
  right
  refine ⟨if mode = 2 then f else g,by split <;> simp,?_⟩
  intro x y z hx hy
  have hg:= rule x y z hx
  simp only [if_neg hl] at hg
  have hh':= hg.2.2
  rw [if_neg h1] at hh'
  by_cases h2: mode = 2 <;> simpa [h2,f,g] using hh' hy

theorem Aux45 {T: Cube} (ht: Admissible {Q | Doubly Q} T) (r: Perm)
    (F: C → C) (hF: F ∈ (![4,5,1,3,2,0] :: ![3,2,5,1,4,0] :: []: List (C → C)))
    (hf: ∀ x y z, 0 < T (r x) (r y) (r z) → z = F x) :
    ∃ p ∈ fivePerms, xz T = pmatrix p:= by
  classical
  have prop: Function.Injective F ∧ ∃ d: C → C, Function.Injective d ∧
      ∀ i j: C, i < j → ((F (d i) = d j ∨ F (d j) = d i) ↔
        (684: ℕ).testBit (bitIndex i j) = true):= by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl|rfl
    · refine ⟨?_, ![0,1,2,4,5,3], ?_, ?_⟩ <;> first | (unfold Function.Injective; decide +kernel) | decide +kernel
    refine ⟨?_, ![0,1,2,5,3,4], ?_, ?_⟩ <;> first | (unfold Function.Injective; decide +kernel) | decide +kernel
  obtain ⟨hin,d,hd,he⟩:= prop
  let p:= (r.symm.trans (Equiv.ofBijective F (Finite.injective_iff_bijective.mp hin))).trans r
  let q:= (Equiv.ofBijective d (Finite.injective_iff_bijective.mp hd)).trans r
  have pr (x: C): p (r x) = r (F x):= by
    change r (F (r.symm (r x))) = _
    rw [r.symm_apply_apply]
  have qr (i: C): q i = r (d i):= rfl
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,?_⟩,?_⟩
  · intro i j hij
    rw [← he i j hij]
    have hne:= q.injective.ne hij.ne
    unfold Edge pmatrix
    rw [and_iff_right hne,qr,qr,pr,pr]
    simp only [r.injective.eq_iff]
    by_cases h1: F (d i) = d j <;> by_cases h2: F (d j) = d i <;> norm_num [h1,h2]
  have hq: Doubly (xz T):= ht.2.2.1
  have only (x z: C) (hz: z ≠ p x): ¬ 0 < xz T x z:= by
    intro h
    obtain ⟨y,-,hy⟩:= (Finset.sum_pos_iff_of_nonneg
      (fun y _ => ht.1 x y z)).mp h
    obtain ⟨i,rfl⟩:= r.surjective x
    obtain ⟨j,rfl⟩:= r.surjective y
    obtain ⟨k,rfl⟩:= r.surjective z
    exact hz ((congrArg r (hf i j k hy)).trans (pr i).symm)
  funext x z
  unfold pmatrix
  split
  · next h =>
      subst z
      exact L2a_aux2 hq _ _ (fun z hz => only x z hz)
  next h => exact le_antisymm (not_lt.mp (only x z (Ne.symm h))) (hq.1 _ _)

theorem Aux46 {P: PairTable} {m: Mix} (hp: Doubly P)
    (h: Fits {Q | Doubly Q} P m) (hs: Shape P 684) :
    (∀ l, 0 < m.w l → yz (m.t l) ≠ pmatrix (Equiv.refl C)) ∧
    ∃ J: Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
      ∀ l ∈ J, ∃ p ∈ fivePerms, xz (m.t l) = pmatrix p:= by
  classical
  obtain ⟨p,hs⟩:= hs
  let adj:= Aa
  let W:= Afive
  have zero: ∀ x y, ∑ z, W x y z = 0:= by
    simp only [Fin.sum_univ_six]
    decide +kernel
  have data (l: Slot) (hl: 0 < m.w l) :=
    Aux44 hp p hs (h.2.2.1 l hl).1 (h.2.2.1 l hl).2
  have ev:= Az h (Aux15 h p W zero) (fun l hl => (data l hl).1)
  have keep (l: Slot) (hl: 0 < m.w l):= (data l hl).2 (ev l hl)
  have no (x: C) (hx: x ≠ p 5): ¬ 0 < P x x:= by
    obtain ⟨i,rfl⟩:= p.surjective x
    have allx: ∀ i: C, i ≠ 5 → ∃ z, W i i z = 2:= by decide +kernel
    obtain ⟨k,hk⟩:= allx i (fun he => hx (congrArg p he))
    intro hi
    obtain ⟨l,hl,hpos⟩:= L2a_aux5 h hi (p k)
    exact (keep l hl).1 i k hpos hk
  have one: P (p 5) (p 5) = 1:= by
    apply L2a_aux2 hp
    intro z hz hz'
    obtain ⟨v,rfl⟩:= p.surjective z
    have adj':= (Aux16 p hs _ _).mp ⟨Ne.symm hz,add_pos_of_pos_of_nonneg hz' (hp.1 _ _)⟩
    exact (by decide +kernel: ∀ v: C, adj 684 5 v ≠ true) v adj'
  let good (l: Slot):= 0 < m.w l ∧ ∃ k, k ≠ p 5 ∧ 0 < m.t l (p 5) (p 5) k
  let J:= Finset.univ.filter good
  refine ⟨fun l hl => (keep l hl).2.1,J,?_,?_⟩
  · have positive (l: Slot) (_: l ∈ Finset.univ) :
        m.w l - m.w l * m.t l (p 5) (p 5) (p 5) ≤ if good l then m.w l else 0:= by
      rcases (h.1 l).eq_or_lt with hl|hl
      · split <;> rw [← hl, zero_mul, sub_zero]
      obtain ⟨ht,he⟩:= h.2.2.1 l hl
      split
      · exact sub_le_self _ (mul_nonneg hl.le (ht.1 _ _ _))
      next hbad =>
        have eq: m.t l (p 5) (p 5) (p 5) = 1:= by
          have h1: ∑ k, m.t l (p 5) (p 5) k = 1:= by
            change xy (m.t l) _ _ = _
            rw [he,one]
          rw [Finset.sum_eq_single_of_mem (p 5) (Finset.mem_univ _) (fun k _ hk =>
            le_antisymm (not_lt.mp (fun hh => hbad ⟨hl,k,hk,hh⟩)) (ht.1 _ _ _))] at h1
          exact h1
        rw [eq, mul_one,sub_self]
    have hh:= Finset.sum_le_sum positive
    rw [Finset.sum_sub_distrib,h.2.1,h.2.2.2,one,← Finset.sum_filter] at hh
    exact le_trans (by norm_num: (1:ℝ)/2 ≤ 1 - 1/6) hh
  intro l hl
  obtain ⟨hl',k,hk,hpos⟩:= (Finset.mem_filter.mp hl).2
  obtain ⟨r,hr,rule⟩:= (keep l hl').2.2
  rcases rule with still|moves
  · obtain ⟨i,rfl⟩:= r.surjective k
    rw [← hr] at hpos
    exact (hk ((congrArg r (still 5 i hpos rfl)).trans hr)).elim
  obtain ⟨F,hF,hper⟩:= moves
  obtain ⟨ht,he⟩:= h.2.2.1 l hl'
  apply Aux45 ht r F hF
  intro x y z hz
  apply hper _ _ _ hz
  by_cases hx: x = y
  · subst y
    right
    by_contra hn
    apply no (r x) (by rw [← hr]; exact r.injective.ne hn)
    rw [← he]
    exact hz.trans_le (L2a_aux1 _ (ht.1 _ _) _)
  exact Or.inl hx

def Amasks: List ℕ:= [0,1,3,7,15,31,35,36,37,39,44,45,47,60,61,63,102,103,106,107,110,111,120,121,122,123,126,127,238,239,246,247,254,255,510,511,615,616,617,619,623,632,633,635,639,655,656,657,659,662,663,671,684,685,687,691,692,693,694,695,700,701,703,750,751,758,759,760,761,762,763,766,767,920,921,922,923,926,927,954,955,956,957,958,959,1022,1023,1743,1749,1751,1759,1775,1780,1781,1783,1788,1789,1791,1880,1881,1883,1884,1885,1887,1915,1916,1917,1919,2012,2013,2014,2015,2046,2047,4060,4061,4063,4095,5871,5872,5873,5875,5879,5887,5905,5907,5911,5919,5941,5943,5948,5949,5950,5951,6007,6010,6011,6014,6015,6142,6143,6654,6655,7071,7100,7101,7103,7166,7167,8157,8159,8191,15870,15871,16383,32767]

theorem Aux48 (P: PairTable) :
  let masks:= Amasks
  ∃ a ∈ masks, Shape P a:= by
  intro masks
  let changes: List (C → C):= [![0,2,3,4,5,1],
    ![1,0,2,3,4,5],
    ![0,1,2,3,5,4],
    ![0,1,2,4,3,5],
    ![0,3,1,2,5,4],
    ![0,2,1,4,3,5],
    ![0,1,3,2,4,5],
    ![0,2,1,3,5,4],
    ![1,0,3,2,5,4],
    ![5,4,2,0,3,1],
    ![1,2,0,4,5,3],
    ![0,3,4,2,1,5],
    ![0,1,3,2,5,4],
    ![1,0,2,4,3,5],
    ![2,3,0,1,5,4],
    ![0,2,1,3,4,5],
    ![3,4,5,0,1,2]]
  let U:= 2^32768-1
  let X (b: ℕ):= (U / (2^(2^b*2)-1)) * ((2^(2^b)-1) * 2^(2^b))
  let ex:= Aex
  let al:= Aal
  let Y (q: C → C) (x y: C):= X (bitIndex (min (q x) (q y)) (max (q x) (q y)))
  let same (q: C → C) (i: ℕ) (r s: C) :=
    if r < s && i < bitIndex r s then U ^^^ (X (bitIndex r s) ^^^ Y q r s) else U
  let lower (q: C → C) (x y: C) :=
    if x < y then X (bitIndex x y) &&& (U ^^^ Y q x y) &&&
      (al fun r => al (same q (bitIndex x y) r)) else 0
  let test (q: C → C):= ex fun x => ex (lower q x)
  have valid: changes.all (fun q => decide (∀ i j, q i = q j → i = j)) = true:= by
    decide +kernel
  have all: (masks.foldr (fun a r => (2^a) ||| r) 0 |||
      changes.foldr (fun q r => test q ||| r) 0) = U:= by decide +kernel
  classical
  have has: ∃ z: ℕ, z < 32768 ∧ Shape P z:= by
    obtain ⟨z,hz,ht⟩:= Aux47 P (Equiv.refl C)
    exact ⟨z,hz,Equiv.refl C,ht⟩
  let z:= Nat.find has
  obtain ⟨hz,p,he⟩:= Nat.find_spec has
  change z < 32768 at hz
  change ∀ x y: C, x < y → (Edge P (p x) (p y) ↔ z.testBit (bitIndex x y) = true) at he
  have hu: U.testBit z = true:= by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have hac:= hu
  rw [← all,Nat.testBit_or,Bool.or_eq_true] at hac
  rcases hac with h|h
  · obtain ⟨i,hi,hit⟩:= Aux12 masks (fun a => 2^a) h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
    exact ⟨z,hit ▸ hi,p,he⟩
  obtain ⟨q,hq,hh⟩:= Aux12 changes test h
  have inj: Function.Injective q:= by
    intro i j; exact of_decide_eq_true ((List.all_eq_true.mp valid) q hq) i j
  let r:= (Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)).trans p
  obtain ⟨w,hw,ew⟩:= Aux47 P r
  have n: ∀ x y: C, x < y → bitIndex x y < 15:= by decide +kernel
  have rx (x y: C) (hxy: x < y) :
      (X (bitIndex x y)).testBit z = z.testBit (bitIndex x y):= Aux13 z _ hz (n _ _ hxy)
  have ry (x y: C) (hxy: x < y) :
      (Y q x y).testBit z = w.testBit (bitIndex x y):= by
    unfold Y
    rw [Bool.eq_iff_iff,← ew x y hxy]
    change _ ↔ Edge P (p (q x)) (p (q y))
    rcases lt_or_gt_of_ne (inj.ne hxy.ne) with h|h
    · rw [min_eq_left h.le,max_eq_right h.le,rx _ _ h,he _ _ h]
    rw [min_eq_right h.le,max_eq_left h.le,rx _ _ h,← he _ _ h]
    exact ⟨L2a_aux3,L2a_aux3⟩
  obtain ⟨x,hx⟩:= (L2a_aux8 (fun x => ex (lower q x)) z).mp hh
  obtain ⟨y,hy⟩:= (L2a_aux8 (lower q x) z).mp hx
  unfold lower at hy
  split at hy
  case isFalse => simp at hy
  rename_i hxy
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,rx _ _ hxy,
    Nat.testBit_xor,hu,ry _ _ hxy,Bool.true_xor,Bool.not_eq_true'] at hy
  obtain ⟨⟨h1,h2⟩,hs⟩:= hy
  exfalso
  apply (not_lt.mpr (Nat.find_min' has (show w < 32768 ∧ Shape P w from ⟨hw,r,ew⟩)))
  apply Nat.lt_of_testBit _ h2 h1
  intro j hj
  by_cases hj': j < 15
  · have existsPair: ∀ i: Fin 15, ∃ x y: C, x < y ∧ bitIndex x y = i.val:= by decide +kernel
    obtain ⟨a,b,hab,heq⟩:= existsPair ⟨j,hj'⟩
    change bitIndex a b = j at heq
    subst j
    have h3:= (L2a_aux9 (fun a => al (same q (bitIndex x y) a)) z).mp hs a
    have h4:= (L2a_aux9 (same q (bitIndex x y) a) z).mp h3 b
    unfold same at h4
    rw [if_pos (by simp [hab,hj]), Nat.testBit_xor, hu, Bool.true_xor,
      Nat.testBit_xor, rx _ _ hab, ry _ _ hab] at h4
    revert h4
    cases (z.testBit (bitIndex a b)) <;> cases (w.testBit (bitIndex a b)) <;> decide
  have hpow: 32768 ≤ 2^j:= Nat.pow_le_pow_right (by decide: 0 < 2) (by omega: 15 ≤ j)
  rw [Nat.testBit_lt_two_pow (hw.trans_le hpow),Nat.testBit_lt_two_pow (hz.trans_le hpow)]

theorem Aux49 {P Q R: PairTable} (p: Perm) (A: C → C → Bool)
    (low: ∀ i j, A i j = true → Edge P (p i) (p j)) (com: Compatible P Q R)
    (fits: ∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) :
  let ex:= Aex
  let al:= Aal
  let U:= 2^32768-1
  let B:= AB
  let ban:= Aban A

  let one (x y k: C):= (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok:= al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  ∃ z, U.testBit z = true ∧ ok.testBit z = true ∧
    (∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true) ∧
    (∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False):= by
  intro ex al U B ban one ok
  obtain ⟨z,hu,both,right⟩:= Abits p A low com
  change U.testBit z = true at hu
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have accept (x y: C) (h: 0 < P (p x) (p y)): (ex (one x y)).testBit z = true:= by
    obtain ⟨k,h1,h2⟩:= fits x y h
    apply (L2a_aux8 (one x y) z).mpr
    refine ⟨k,?_⟩
    unfold one
    rw [Nat.testBit_and,Bool.and_eq_true]
    constructor
    · split
      · exact hu
      next he => exact both _ _ (h1.resolve_left he)
    split
    · exact hu
    next he =>
      rw [Nat.testBit_xor,hu,Bool.true_xor,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (right _ _ (h2.resolve_left he))
  refine ⟨z,hu,?_,both,right⟩
  let op (x y: C):= if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  apply (L2a_aux9 (fun x => al (op x)) z).mpr
  intro x
  apply (L2a_aux9 (op x) z).mpr
  intro y
  unfold op
  split
  · rename_i h
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact (L2a_aux4 (low x y (by simp only [Bool.and_eq_true] at h; exact h.2))).imp (accept x y) (accept y x)
  exact hu

theorem Aux52 (b: ℕ) :
    let adj:= Aa
    ∀ P: PairTable, Shape P b → ∃ p: Perm, ∀ x y, Edge P (p x) (p y) ↔ adj b x y = true:= by
  intro adj P hs
  obtain ⟨p,hs⟩:= hs
  refine ⟨p,?_⟩
  intro x y
  by_cases h: x = y
  · simp [h,Edge,adj,Aa]
  unfold adj Aa
  rw [decide_eq_true h, Bool.true_and]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]; exact hs x y hl
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs y x hl]
  exact ⟨L2a_aux3,L2a_aux3⟩

theorem Aux54 {P: PairTable} (hp: Doubly P) :
  let allowed:= [0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,760,662,692,657,684]
  ∀ b ∈ (allowed: List ℕ), Shape P b → Candidate 0 P ∨ Shape P 684:= by
  intro allowed b hb hs
  have h: ∀ b ∈ allowed, b ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905]: List ℕ) ∨
      b = 656 ∨ b = 920 ∨ b = 760 ∨ b = 662 ∨ b = 692 ∨ b = 657 ∨ b = 684:= by decide +kernel
  rcases h b hb with e|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨hp,Or.inl ⟨b,e,hs⟩⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inl ⟨hs,by intro g; omega⟩)⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inl ⟨hs,by intro g; omega⟩))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩)))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,hs⟩))))))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide,hs⟩))))))⟩
  exact Or.inr hs

theorem Aux55 {P: PairTable} (hp: Doubly P) {b: ℕ} (hs: Shape P b)
    (e: b ∈ ([1880,1884,2012,4060]: List ℕ) ∧ NoLoops P): Candidate 0 P ∨ Shape P 684 :=
  Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨b,e.1,hs⟩,e.2⟩)))⟩

-- Each positive slot is nonnegative through some stage and strictly
-- positive at that stage. Zero mean eliminates these stages in order.
-- Only the bridge case needs a nonzero conditional correction.
set_option maxHeartbeats 600000 in
theorem Aux56 {P: PairTable} {m: Mix}
    (hp: Doubly P) (h: Fits {Q | Doubly Q} P m)
    (p: Perm) (len: ℕ) (score: ℕ → C → C → C → ℤ)
    (zero: ∀ t, t < len → ∀ x y, ∑ z, score t x y z = 0)
    (e: ℕ) (bridge: e ≠ 0 → Edge P (p 0) (p 2))
    (rule: ∀ Q R: PairTable, Compatible P Q R →
      (∀ x y, 0 < P (p x) (p y) → ∃ z,
        (x = z ∨ Edge Q (p x) (p z)) ∧ (y = z ∨ Edge R (p y) (p z))) →
      ∃ endAt: ℕ, endAt < len ∧ ∀ t, t ≤ endAt →
      let W:= score t
      ∃ q: Perm, (∀ x y z, W (q x) (q y) (q z) = W x y z) ∧
        (e ≠ 0 → ∀ x, (q x = 0 ∨ q x = 2) ↔ (x = 0 ∨ x = 2)) ∧
        ∃ (active: Bool) (n: ℤ) (u v w: C → ℤ) (i j: C),
          0 < n ∧ (∑ x, u x) = 0 ∧ (∑ x, v x) = 0 ∧ (∑ x, w x) = 0 ∧
          (0 < P (p (q i)) (p (q j)) ∨ 0 < P (p (q j)) (p (q i))) ∧
          ∀ x y z, (x = y ∨ Edge P (p (q x)) (p (q y))) →
            (x = z ∨ Edge Q (p (q x)) (p (q z))) →
            (y = z ∨ Edge R (p (q y)) (p (q z))) →
            let c:= n * (W x y z + (if active then 2*(e:ℤ) else -(e:ℤ))) + u x + v y + w z
            (active = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → z = 0 ∨ z = 2) ∧
            0 ≤ c ∧ (t = endAt → c = 0 → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i))) :
    False:= by
  have pick: ∃ i j: C, (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) ∧ i ≠ j ∧ (e ≠ 0 → 0 < P (p i) (p j)):= by
    by_cases he: e = 0
    · exact ⟨0,2,Or.inl rfl,Or.inr rfl,by decide,fun h => (h he).elim⟩
    rcases L2a_aux4 (bridge he) with e|e
    · exact ⟨0,2,Or.inl rfl,Or.inr rfl,by decide,fun _ => e⟩
    exact ⟨2,0,Or.inr rfl,Or.inl rfl,by decide,fun _ => e⟩
  obtain ⟨i0,j0,h0,h2,ne,bpos⟩:= pick
  let f (l: Slot):= m.t l (p i0) (p j0) (p 0) / P (p i0) (p j0) +
    m.t l (p i0) (p j0) (p 2) / P (p i0) (p j0)
  let correction (l: Slot):= (e:ℝ) * (18 * f l - 6)
  have ec: ∑ l, m.w l * correction l = 0:= by
    by_cases he: e = 0
    · simp [correction,he]
    have fe: ∑ l, m.w l * f l = 1 / 3:= by
      simp only [f,mul_add,Finset.sum_add_distrib,L2a_aux6 h (bpos he)]
      norm_num
    have eqn (i: Slot): m.w i * correction i =
        (e:ℝ) * (18 * (m.w i * f i) - m.w i * 6):= by unfold correction; ring
    simp_rw [eqn]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, fe, h.2.1]
    ring
  let F (t: ℕ) (l: Slot):= ∑ x, ∑ y, ∑ z, (score t x y z: ℝ) * m.t l (p x) (p y) (p z)
  let cost (t: ℕ) (l: Slot):= F t l + correction l
  let prop (s: ℕ) (l: Slot) :=
    ∃ r, r < len ∧ s ≤ r ∧ ∀ t, t ≤ r → 0 ≤ cost t l ∧ (t = r → 0 < cost t l)
  have start (l: Slot) (hl: 0 < m.w l): prop 0 l:= by
    obtain ⟨⟨hn,-,hb,hd,hc⟩,eq⟩:= h.2.2.1 l hl
    let T:= m.t l
    rw [eq] at hc
    change Doubly (xz T) at hb
    change Doubly (yz T) at hd
    have possible (x y: C) (hxy: 0 < P (p x) (p y)) :
        ∃ z, (x = z ∨ Edge (xz T) (p x) (p z)) ∧ (y = z ∨ Edge (yz T) (p y) (p z)):= by
      rw [← eq] at hxy
      obtain ⟨t,-,ht⟩:= (Finset.sum_pos_iff_of_nonneg
        (fun t _ => hn (p x) (p y) t)).mp hxy
      obtain ⟨z,rfl⟩:= p.surjective t
      have b: 0 < xz T (p x) (p z):= ht.trans_le (L2a_aux1 _ (fun y => hn (p x) y (p z)) (p y))
      have c: 0 < yz T (p y) (p z):= ht.trans_le (L2a_aux1 _ (fun x => hn x (p y) (p z)) (p x))
      refine ⟨z,?_,?_⟩
      · by_cases e: x = z
        · exact Or.inl e
        exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg b (hb.1 _ _)⟩
      by_cases e: y = z
      · exact Or.inl e
      exact Or.inr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg c (hd.1 _ _)⟩
    obtain ⟨endAt,hend,steps⟩:= rule _ _ hc possible
    refine ⟨endAt,hend,Nat.zero_le _,?_⟩
    intro t ht
    let W:= score t
    obtain ⟨q,pres,fix,active,n,u,v,w,i,j,hn',hu,hv,hw,live,hbnd⟩:= steps t ht
    let r:= q.trans p
    let D (x y k: C):= T (r x) (r y) (r k)
    obtain ⟨xyD,tx,ty,tz,bounds,eqs⟩:= Amove hp hn hb hd eq p q W pres
    change (∑ x, ∑ y, ∑ z, (W x y z: ℝ) * D x y z) = F t l at eqs
    change ∀ x, ∑ y, ∑ z, D x y z = 1 at tx
    let delta: ℤ:= if active then 2*(e:ℤ) else -(e:ℤ)
    have lo: (delta: ℝ) * 6 ≤ correction l:= by
      by_cases he: e = 0
      · simp [delta,correction,he]
      have bpos:= bpos he
      have fix:= fix he
      unfold correction
      unfold delta
      split
      · rename_i act
        obtain ⟨x,hx⟩:= q.surjective i0
        obtain ⟨y,hy⟩:= q.surjective j0
        have rest (k: C) (h1: k ≠ 0) (h3: k ≠ 2): T (p i0) (p j0) (p k) = 0:= by
          apply le_antisymm _ (hn _ _ _)
          apply not_lt.mp
          intro pos
          obtain ⟨z,rfl⟩:= q.surjective k
          rw [← hx,← hy] at pos
          obtain ⟨a,b,c⟩:= bounds x y z pos
          have hk:= (hbnd x y z a b c).1 act (fun he => ne (hx.symm.trans ((congrArg q he).trans hy)))
            ((fix _).mp (by rw [hx]; exact h0)) ((fix _).mp (by rw [hy]; exact h2))
          exact ((fix _).mpr hk).elim h1 h3
        have he: ∑ k, T (p i0) (p j0) (p k) = P (p i0) (p j0):= by
          rw [← eq]; exact Equiv.sum_comp p (T (p i0) (p j0))
        rw [Fin.sum_univ_six,rest 1 (by decide) (by decide),rest 3 (by decide) (by decide),
            rest 4 (by decide) (by decide),rest 5 (by decide) (by decide)] at he
        simp only [add_zero] at he
        have feq: f l = 1:= by unfold f; rw [← add_div,he,div_self bpos.ne']
        rw [feq]
        push_cast
        exact le_of_eq (by ring)
      have fn: 0 ≤ f l:= add_nonneg (div_nonneg (hn _ _ _) bpos.le) (div_nonneg (hn _ _ _) bpos.le)
      push_cast
      linarith only [mul_nonneg (Nat.cast_nonneg (α:= ℝ) e) fn]
    let V (x y z: C):= W x y z + delta
    have non (x y z: C) (h: 0 < D x y z): 0 ≤ n * V x y z + u x + v y + w z:= by
      obtain ⟨a,b,c⟩:= bounds x y z h
      exact (hbnd x y z a b c).2.1
    have es: (∑ x, ∑ y, ∑ z, (V x y z: ℝ) * D x y z) = F t l + (delta: ℝ) * 6:= by
      simp only [V,Int.cast_add,add_mul,Finset.sum_add_distrib,eqs,← Finset.mul_sum,tx]
      norm_num [C]
    have dh:= Aux14 D (fun x y z => hn _ _ _) tx ty tz V n u v w hu hv hw non
    dsimp only at dh
    rw [es] at dh
    have hle: F t l + (delta: ℝ) * 6 ≤ cost t l:= by unfold cost; linarith only [lo]
    refine ⟨((mul_nonneg_iff_of_pos_left (Int.cast_pos.mpr hn': (0: ℝ) < n)).mp dh.1).trans hle,?_⟩
    intro heq
    apply lt_of_lt_of_le _ hle
    apply (mul_pos_iff_of_pos_left (Int.cast_pos.mpr hn': (0: ℝ) < n)).mp
    refine lt_of_le_of_ne dh.1 ?_
    intro hh
    have get (x y: C) (hxy: 0 < P (r x) (r y)) :
        ¬ (x = i ∧ y = j ∨ x = j ∧ y = i):= by
      rw [← xyD] at hxy
      obtain ⟨z,-,pos⟩:= (Finset.sum_pos_iff_of_nonneg
        (fun z _ => show 0 ≤ D x y z from hn _ _ _)).mp hxy
      obtain ⟨a,b,c⟩:= bounds _ _ _ pos
      exact (hbnd x y z a b c).2.2 heq (dh.2 hh.symm x y z pos)
    rcases live with e|e
    · exact get i j e (Or.inl ⟨rfl,rfl⟩)
    exact get j i e (Or.inr ⟨rfl,rfl⟩)
  have advance (s: ℕ) (hs: s ≤ len): ∀ l, 0 < m.w l → prop s l:= by
    induction s with
    | zero => exact start
    | succ s ih =>
      have prev:= ih (by omega)
      have nn (l: Slot) (hl: 0 < m.w l): 0 ≤ cost s l:= by
        obtain ⟨k,_,hks,hh⟩:= prev l hl
        exact (hh s hks).1
      have total: ∑ i, m.w i * cost s i = 0:= by
        have et: ∑ i, m.w i * F s i = 0:= Aux15 h p (score s) (zero s (by omega))
        simp only [cost,mul_add,Finset.sum_add_distrib,et,ec,add_zero]
      have ev:= Az h total nn
      intro l hl
      obtain ⟨k,hk,hks,hh⟩:= prev l hl
      have ne: s ≠ k:= fun he => ((hh s hks).2 he).ne' (ev l hl)
      exact ⟨k,hk,by omega,hh⟩
  have pos: 0 < ∑ l, m.w l:= by rw [h.2.1]; norm_num
  obtain ⟨l,-,hl⟩:= (Finset.sum_pos_iff_of_nonneg (fun i _ => h.1 i)).mp pos
  obtain ⟨k,hk,hh,_⟩:= advance len le_rfl l hl
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 900000 in
theorem Aux57 (a c t e len gw g mw: ℕ) (group blocks: List ℕ) :
  let adj:= Aa
  let A:= adj a
  let F:= adj c
  let coord (n: ℕ) (i: ℕ):= (⟨((n >>> i) % 8) % 6,Nat.mod_lt _ (by decide)⟩: C)
  let perm (n: ℕ) (i: C):= coord n (3*i.val)
  let get (n s i: ℕ): ℤ:= (((n >>> i) % (2^s): ℕ): ℤ) - ↑(2^(s-1): ℕ)
  -- Each unordered pair indexes a six-vector using six bits per stage.
  let price (d: ℕ) (x y z: C):=
    let n:= (g >>> (6 * (21*d + x.val + y.val*(y.val+1)/2))) % 64
    get g gw (126*len + gw*(6*n + z.val))
  let score (d: ℕ) (x y z: C):= price d (min x y) (max x y) z
  -- Low fields of each block give i, j, last stage, activity and width.
  -- Each stage then stores a multiplier and five entries per potential.
  let bi (b: ℕ):= coord b 0
  let bj (b: ℕ):= coord b 3
  let last (b: ℕ):= (b >>> 6) % 4
  let active (b: ℕ):= b.testBit 8
  let pw (b: ℕ):= (b >>> 9) % 64
  let base (d b: ℕ):= 15 + (mw + 15*pw b)*d
  let mult (d b: ℕ):= ((((b >>> base d b) % (2^mw)) + 1: ℕ): ℤ)
  let num (d b r s: ℕ):= get b (pw b) (base d b+mw+pw b*(r*5+s))
  let potential (d b r: ℕ) (i: C) :=
    let raw:= num d
    if i = 5 then
      -(raw b r 0 + raw b r 1 + raw b r 2 + raw b r 3 + raw b r 4) else raw b r i.val
  let all (f: C → Bool):= f 0 && f 1 && f 2 && f 3 && f 4 && f 5
  let valid (n d: ℕ) :=
    let val:= score d
    let q:= perm n
    all fun x => all fun y =>
      decide (q x = q y → x = y) &&
      decide (A (q x) (q y) = A x y ∧ F (q x) (q y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (q x) (q y) (q z) = val x y z) else true)
  let cell (b: ℕ) (x y k: C) (d: ℕ) :=
    let i:= bi b
    let j:= bj b
    let v:= mult d b * (score d x y k + (if active b then 2*(e:ℤ) else -(e:ℤ))) +
      potential d b 0 x + potential d b 1 y + potential d b 2 k
    decide ((active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧
      0 ≤ v ∧ (d = last b → v = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
      (i = j → x ≠ y)))
  let ex:= Aex
  let al:= Aal
  let U:= 2^32768-1
  let B:= AB
  let ban:= Aban A

  let one (x y k: C):= (if x = k then U else B x k) &&&
    (if y = k then U else U ^^^ ban y k)
  let ok:= al fun x => al fun y =>
    if x < y && A x y then ex (one x y) ||| ex (one y x) else U
  let allowed (b: ℕ) (x y k: C):= (List.range (last b + 1)).all (cell b x y k)
  let covers (q: C → C) (b: ℕ) (swap: Bool):= Acover F one q swap (allowed b)
  let matchPair (n b: ℕ) :=
    covers (perm n) b false ||| covers (perm n) b true
  let hit:= blocks.foldr (fun b r => group.foldr (fun n s => matchPair n b ||| s) 0 ||| r) 0
  ((List.range len).all (fun d => let val:= score d
     decide (∀ x y, val x y 0 + val x y 1 + val x y 2 + val x y 3 + val x y 4 + val x y 5 = 0)) = true ∧
    group.all (fun n => (List.range len).all (valid n)) = true ∧
    (e ≠ 0 → A 0 2 = true ∧ ∀ n ∈ group, ∀ x,
      (perm n x = 0 ∨ perm n x = 2) ↔ (x = 0 ∨ x = 2)) ∧
    (∀ b ∈ blocks, last b < len ∧ (A (bi b) (bj b) = true ∨ (bi b = bj b ∧ t ≠ 0))) ∧
    (U ^^^ ok ||| hit) = U) →
    ∀ {P: PairTable} {m: Mix}, Doubly P → Fits {Q | Doubly Q} P m →
      ∀ p: Perm, (∀ x y, A x y = true → Edge P (p x) (p y)) →
        (∀ x y, Edge P (p x) (p y) → F x y = true) →
        (t ≠ 0 → ∃ x, 0 < P x x) → False:= by
  intro adj A F coord perm get price score bi bj last active pw base mult num potential all valid cell
    ex al U B ban one ok allowed covers matchPair hit htest P m hp h p low upp loop
  obtain ⟨hz,hg,hfix,ha,hc⟩:= htest
  have zero (d: ℕ) (hd: d < len) (x y: C): ∑ z, score d x y z = 0:= by
    rw [Fin.sum_univ_six]
    have hh:= List.all_eq_true.mp hz d (List.mem_range.mpr hd)
    exact of_decide_eq_true hh x y
  apply Aux56 hp h p len score zero e (fun h => low _ _ (hfix h).1)
  intro Q R comp fits
  obtain ⟨z,hu,hz',both,right⟩:= Aux49 p A low comp fits
  change U.testBit z = true at hu
  change ok.testBit z = true at hz'
  change ∀ x y, Edge Q (p x) (p y) → (B x y).testBit z = true at both
  change ∀ x y, Edge R (p x) (p y) → (ban x y).testBit z = true → False at right
  have hi:= hu
  rw [← hc,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,hu,hz'] at hi
  have hi': hit.testBit z = true:= hi.resolve_left (by decide)
  obtain ⟨b,hb,hitb⟩:= Aux12 blocks
    (fun b => group.foldr (fun n s => matchPair n b ||| s) 0) hi'
  obtain ⟨l,hl,hitl⟩:= Aux12 group (fun n => matchPair n b) hitb
  have every (f: C → Bool) (e: all f = true) (x: C): f x = true:= by
    simp only [all,Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩:= e
    fin_cases x <;> assumption
  obtain ⟨chk,key⟩:= ha b hb
  refine ⟨last b,chk,?_⟩
  intro d hd val
  let bm:= mult d
  let raw:= num d
  let bu:= potential d
  have sym (x y z: C): val y x z = val x y z:= by
    unfold val score; rw [min_comm y x,max_comm y x]
  have hg':= List.all_eq_true.mp (List.all_eq_true.mp hg l hl) d
    (List.mem_range.mpr (show d < len by omega))
  let f (x y: C) :=
    decide (perm l x = perm l y → x = y) &&
      decide (A (perm l x) (perm l y) = A x y ∧ F (perm l x) (perm l y) = F x y) &&
      (if x ≤ y then all fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z) else true)
  have ff (x y: C): f x y = true :=
    every (f x) (every (fun x => all (f x)) hg' x) y
  simp only [f,Bool.and_eq_true,decide_eq_true_eq] at ff
  have inj (x y: C):= (ff x y).1.1
  have aut (x y: C):= (ff x y).1.2
  have ordered (x y z: C) (he: x ≤ y): val (perm l x) (perm l y) (perm l z) = val x y z:= by
    have hh:= (ff x y).2
    rw [if_pos he] at hh
    exact of_decide_eq_true (every (fun z => decide (val (perm l x) (perm l y) (perm l z) = val x y z)) hh z)
  have pres (x y z: C): val (perm l x) (perm l y) (perm l z) = val x y z:= by
    rcases le_total x y with le|le
    · exact ordered x y z le
    rw [sym (perm l y) (perm l x),sym y x]
    exact ordered y x z le
  let q: Perm:= Equiv.ofBijective (perm l) (Finite.injective_iff_bijective.mp inj)
  let r:= q.trans p
  let i:= bi b
  let j:= bj b
  let n:= bm b
  let u:= bu b 0
  let v:= bu b 1
  let w:= bu b 2
  have sn (s: ℕ): ∑ x, bu b s x = 0:= by
    rw [Fin.sum_univ_six]
    change raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4 +
      -(raw b s 0 + raw b s 1 + raw b s 2 + raw b s 3 + raw b s 4) = 0
    exact add_neg_cancel _
  have hn: 0 < n:= by unfold n bm mult; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
  have edge {x y: C} (e: x = y ∨ Edge P (r x) (r y)): x = y ∨ F x y = true:= by
    refine e.imp_right fun h' => ?_
    rw [← (aut x y).2]
    exact upp _ _ h'
  have choose: ∃ i' j', (0 < P (r i') (r j') ∨ 0 < P (r j') (r i')) ∧
      ∀ x y, ((i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧ (i = j → x ≠ y)) →
        ¬ (x = i' ∧ y = j' ∨ x = j' ∧ y = i'):= by
    rcases key with e|⟨he,ht⟩
    · have live:= low (q i) (q j) (by exact (aut i j).1.trans e)
      have ne: i ≠ j:= fun eq => live.1 (congrArg (fun x => p (q x)) eq)
      exact ⟨i,j,L2a_aux4 live,fun _ _ h' => h'.1 ne⟩
    obtain ⟨d,hd⟩:= loop ht
    obtain ⟨k,rfl⟩:= r.surjective d
    refine ⟨k,k,Or.inl hd,?_⟩
    intro x y hy hh
    apply hy.2 he
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨i',j',live,avoid⟩:= choose
  have on (x y k: C) (h1: x = k ∨ Edge Q (r x) (r k)) (h2: y = k ∨ Edge R (r y) (r k)) :
      (one (q x) (q y) (q k)).testBit z = true:= by
    unfold one
    rw [Nat.testBit_and,Bool.and_eq_true]
    constructor
    · split
      · exact hu
      next h => exact both _ _ (h1.resolve_left (fun h' => h (congrArg q h')))
    split
    · exact hu
    next h =>
      rw [Nat.testBit_xor,hu,Bool.true_xor,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (right _ _ (h2.resolve_left (fun h' => h (congrArg q h'))))
  have bounds (sw: Bool) (cov: (covers (perm l) b sw).testBit z = true)
      (x y k: C) (he: x = y ∨ F x y = true)
      (hh: (if sw then one (q y) (q x) (q k) else one (q x) (q y) (q k)).testBit z = true) :
      let v:= bm b * (val x y k + (if active b then 2*(e:ℤ) else -(e:ℤ))) +
        bu b 0 x + bu b 1 y + bu b 2 k
      (active b = true → x ≠ y → (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → k = 0 ∨ k = 2) ∧
      0 ≤ v ∧ (d = last b → v = 0 → (i ≠ j → ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)) ∧
        (i = j → x ≠ y)):= by
    have ok':= Aworks F one q sw (allowed b) z hu cov x y k he hh
    exact of_decide_eq_true (List.all_eq_true.mp ok' d (List.mem_range.mpr (by omega)))
  refine ⟨q,pres,fun h => (hfix h).2 l hl,?_⟩
  unfold matchPair at hitl
  rw [Nat.testBit_or,Bool.or_eq_true] at hitl
  rcases hitl with cov|cov
  · refine ⟨active b,n,u,v,w,i',j',hn,sn 0,sn 1,sn 2,live,?_⟩
    intro x y k e1 e2 e3
    obtain ⟨act,nn,eq⟩:= bounds false cov x y k (edge e1) (on _ _ _ e2 e3)
    exact ⟨act,nn,fun hd h0 => avoid x y (eq hd h0)⟩
  refine ⟨active b,n,v,u,w,i',j',hn,sn 1,sn 0,sn 2,live,?_⟩
  intro x y k e1 e2 e3
  have rev: y = x ∨ Edge P (r y) (r x):= e1.imp Eq.symm L2a_aux3
  have hh:= bounds true cov y x k (edge rev) (on _ _ _ e2 e3)
  dsimp only at hh ⊢
  rw [sym x y,add_right_comm (bm b * (val x y k + (if active b then 2*(e:ℤ) else -(e:ℤ))))] at hh
  refine ⟨fun h he hx hy => hh.1 h he.symm hy hx,hh.2.1,?_⟩
  intro heq he hh'
  apply avoid y x (hh.2.2 heq he)
  exact hh'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

def Ar (n: ℕ) (i: C):= (⟨((n >>> (3*i.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩: C)

def AP (L: List ℕ): Prop :=
  ∀ {P: PairTable} {m: Mix}, Doubly P → Fits {Q | Doubly Q} P m →
    ∀ b ∈ L, Shape P b → Candidate 0 P ∨ Shape P 684

def An (a c t: ℕ) (L: List ℕ)
    (rule: (∀ {V: PairTable} {r: Mix}, Doubly V → Fits {Q | Doubly Q} V r →
      ∀ p: Perm, (∀ x y, Aa a x y = true → Edge V (p x) (p y)) →
        (∀ x y, Edge V (p x) (p y) → Aa c x y = true) →
        (t ≠ 0 → ∃ x, 0 < V x x) → False))
    (ok: (∀ v ∈ L,
      let q:= Ar (v >>> 15)
      let b:= v % 32768
      (∀ x y, q x = q y → x = y) ∧
      ∀ x y, (Aa a x y = true → Aa b (q x) (q y) = true) ∧
        (Aa b (q x) (q y) = true → Aa c x y = true)))
    (keep: t ≠ 0 → ∀ b ∈ L.map (fun v => v % 32768), b ∈ ([1880,1884,2012,4060]: List ℕ)) :
    PLift (AP (L.map (fun v => v % 32768))):= ⟨by
  intro P m hp h b hb hs
  have good:= fun h0 => keep h0 _ hb
  obtain ⟨v,hv,rfl⟩:= List.mem_map.mp hb
  obtain ⟨inj,bds⟩:= ok v hv
  let q: Perm:= Equiv.ofBijective (Ar (v >>> 15)) (Finite.injective_iff_bijective.mp inj)
  obtain ⟨p,hm⟩:= Aux52 _ P hs
  have contra:= rule hp h (q.trans p)
    (fun x y h' => (hm _ _).mpr ((bds x y).1 h'))
    (fun x y h' => (bds x y).2 ((hm (q x) (q y)).mp h'))
  have nz: t ≠ 0:= fun ht => contra fun hne => (hne ht).elim
  refine Aux55 hp hs ⟨good nz,?_⟩
  intro i
  exact le_antisymm (not_lt.mp fun h' => contra fun _ => ⟨i,h'⟩) (hp.1 i i)⟩

def Aj {L R: List ℕ} (f: PLift (AP L)) (g: PLift (AP R)): PLift (AP (L ++ R)) :=
  ⟨fun hp h b hb => (List.mem_append.mp hb).elim (f.down hp h b) (g.down hp h b)⟩

set_option maxHeartbeats 6000000 in
def Ac0:= An 633 15993 0 [5958533882,5942019964] (Aux57 633 15993 0 0 1 7 0x38ae468f8aa76be4487b25771468f8aa5eee4487b25bb789122461e3f7df6784912c9919e12a571e15f8c78fbfbd9e12a570e35f8e04081020404082c585990d9bb97146a1e3f46843c4d0cc30324b28a0c92071831440c2040 4 [181896,153224,181448,152776] [0xd1eb556ad5756f5b1fc3f87d90ba8dbc578aeb5f7d9620,0x41b4b4e0b3c8bbbbb8bfc83b3b3b3f09011,0x31cb65b50d85467c3e20f0a9d3b1d8fb7d91220,0xbc993593f260406ae55499336680e08,0x15f9a74ace272d690647900424b2c9324c8730a9408,0xaa51e4882b23468d29b43891a680e28,0xb0fdfca10b24c9933584d9b06280e11,0x3166d36d2aa31d80402214c803edf70b8f21220,0x3701a22532a4bd8bc5e473bbabddef0999a9220,0x6290cfd18faec8c8c8ccdf43463a3e09019,0x28c6b7f47e08cc8bc5e2f2369c563d069511211,0x33e2b15d467f7a783c2054465cae5725a1a9208,0x3a2453adf4dec8944a2514099b362ad372a9211,0x13b44511444572bf27c9f1ecceafc9f27c7b33a9408,0x12c8f3efc6a60ad11d4ed1a498b3c7f3ac6725a9408,0x1651753e4f87b59b00c62f7c0eb2c9324c8730a9408,0xace8acd80de040991db408122580e20,0xdce1c576f020407b120408102200e28,0xde158735d019cf770d0408162408e19,0x3ba4a4d16f32c04043d934bcbcc05c89008,0x6a28285e274bbebeb3b8a6c4c4c2c88901a,0x5a9ab2ccb1b64444444841c0c0c3b88901a,0x2e26994cb102c98d46a3526b2bfe34f67391219,0x3521108d6e865682411fd1659cc6631fa4a9220,0x15c1a5294d48d512fcc5ef9c16e9c4f2bc3722a9420,0x9a9ddd4a901ebd818213d7b02200e20,0x9cca0408179dc98101fa8cb88b00e20,0xe27de546b15ec07b06e3d810e000e28,0xe26cde03f8604087030c0810e000e08,0xb3020411ab24c993357cc992a000e11,0xe23c7f31b01f3e7d1b1b162dd088e1a,0x600c345a4032be4042cd2cc0404ac791020,0x6d9f9fd39eb84646464a52b7b7bab18901a,0x5d0619d8bdb533b3c5cd38c0494dc49101a,0x5c289e4d35c0404045c4b7404044c489011,0x7a0989df4d4b393949cfc93bbbc94011008,0x24084cf45114ce824a2332575bae970f6f91220,0x316a753d0d2b5d7ebf61900a9c2e17057091220,0x2e2cd8052479009240259007844e47178019228,0x2dee16fe0c0f009acc24d0d80492853385a1208,0x3526532e7627007d3ea0118b8b2592dbb2a9220,0x37e3937e6e177965b2e0343803d1d1009229208,0x3b892804ccbf836f51e00ac8730e59318021228,0x36a2914d86328892492493cc1b85c2f39da9228]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac1:= An 126 32382 0 [3582198686,5942019931,4715779962] (Aux57 126 32382 0 0 1 6 0x304238d49a08238d49a34ea9559a34e5a959a8725950890c238d49938ea9559938e5a9599ca25950895570b9299556fbd299c72ba9189556ec129a082289699c72aad189a6965b0c208208208175e79e289140f38134c2ca0492071061440c2040 5 [181896,153224,181448,152776] [0xc03c3c9078a58d8d0f8d7bb7b7396359011,0x4f41d19e0bd6aafb7da0e68cba658590fb59210,0x2b596964b6080c96682081a00c11,0x8b4380df73697575b1938080808b9829018,0x943c3cf46c6f6767bf957d75757d9f39010,0x665454fc906f6f6fb78d5d6969b1c329010,0x7f2ba9cd617d7d8383955a7e84909629011,0xa9137fc77f9e8098449263b1b15d7b29018,0x7b1389c80403a6fb7d85df70080401337da1228,0x4210dc1f0842b07ba1400a28,0x7465cb670835b8838d400a10,0x275148a282080eb2282081c00c11,0x392cb8a09a081772b69a27808c10,0x10125ac2fe1afab12028813204c10e28,0xd93bfccd9e3f7eda7368b21cc810e18,0x11d33ecad65cb96b62c69f3d74010e10,0x1412a5f8e2732656a24072e5f5018e10,0x12d2a5f2cdc38715a53f7af5ecf18e10,0x974c4cd9737f6d6daf887f79797c9729010,0x8a3c78d266828585499a6577b3718c29010,0x7b5187c36f829a9a5276659bad5f8f29010,0xd83636c0579b77776886a07373649729010,0x359b0d8dcbadf50080432010080401a72d69210,0x420dfba378360e851d000a19,0x4c30e365092a0ba61b100a11,0x6d6b84b50821d28411600a10,0x48efe3214a29cea555400a10,0x3934dddfa5d75b86882062008c28,0x1e69ae9682585d99786576608c10,0x21618f12570c12915c304a410c10,0xd5243d3019bd856e040771204710e11,0x101cbac8ba04587026328701fcc10e19,0x188d2cd0d67c080de63c735dcc510e28,0xed03ee2eda3a876e0397efe2cb10e11,0x151a348b0313870bdfc07af585918e28,0x130e1cf8d1dbd7ae65d176edbc918e10,0xf1830fca9cce9cda8a49d39b5128e10,0x18070aecca3bb769e1d976ed3c318e10,0x121224f0c1dbd7b55dbd7efddcd18e10,0x135ab5fa76358b08a327bb753d128e10,0x7f7070c161817b7b9375807171809e29020,0x874180cd647b79797993677f80809a29010,0x912e70c080807d7f73916f95a36b7f19010,0xbd4e4ec95d7c7f7f5294807171809b29010,0x9030aeae5455919d91976b89957d8f29020,0x834777ce6e7e84846c877082916a9429010,0xce1a42ea62877f7f73a96f67bb6f9139010,0x4710101adbd60d0381b423ce791cb1c8ff29210,0x7d4a251e8a7e21048221abcf778bc5e33f89210]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac2:= An 700 700 0 [5960368828] (Aux57 700 700 0 0 1 5 0x316b210c7ca4d6cd58b2d156524c6d556c21757462e75192a35954c9787516f7ce714ae4ec5210842104b5b2964b0410412890411881c6045103042040 5 [181896,178256] [0x39d4a21ebac72f5d63708a20,0x3a2eb89175d2eb8c6fa10a18,0x2d65eadcb752e55ba9110a18,0x1072eb8a4d996bdd3665af728c18,0x1879ec0c2ef76fbd37dfc7728c18,0xe9d2ec8e9dbb7d2a3b978fe5c810e18,0x2449bb5b9db7a7aa46de92d10c18,0xc9923ca8d4c7657ee23a0eecd658e18,0x21861555fa021ab1fc6b66528c18,0x5b8884ca688c88800820,0x853cb96cd9b97ee62c278f213628e28,0x3e08ab60f841d08421000a11,0x45e9dadaf6cef883ad008a18,0x15255cdb4987aaa8f6d586728c21,0x3195aa5ecacb6f6565b10a20,0x3defaa59085b09abe7708a18,0x24effce0a543078aeb708a28,0x166c8785888978800818,0x557f385a8a378aa00820,0x97e62b3b5ee00620,0x20820b14ad94e5adbe613ed28c18,0x1071c6571671ca1f7d966b28c28,0x82887568885888800818,0x70705eca76777d7d9b896f7575939929020,0x2535ac5ce73b094c63508a28,0x2830b65924d6a5b8a9a10a18,0x335d667f9a45c0e67350244b75ec466b3be9218,0x2aa5a80fbec52082989c96010c21,0x1bb6d6cf6ed9e19d8daa4b028c20,0xf1e428479ebd7af634183366ca28e18,0x25aac7788a8848c00828,0x420bac2106ce138425300a18,0x2d77b95aab4f2f6565b10a20,0x22899b8a9246249268d7a6310c20,0x1b6dbb554b07a4c1b861b6d28c18,0x818b93888b587a900821,0x12aac7788a8888800828,0x381d8587888888800818,0x48ae4569af85c9b08818,0x3d10ab6108421083a0f00a18,0x3a2fbbd96842d06be3308a18,0x1a69ac9755b7a485f722a2210c18,0x1f7d0d1661e86791775a9a610c28,0x17663ad95698e7a5e81ca2c18c18]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac3:= An 107 6523 0 [5960368235,5960368251,5813568173,3963880115,5813568189,5939955413,5942019933] (Aux57 107 6523 0 0 1 6 0x382088abae44d3b259674d3ae58e74d3ae3948d8bab5626514b238d3951be78482f6a98d53465be19e08208208085d7e29a4861ada8a08698da8a096d7d2a9ca659d28a095dbd27a8f18638d30b2861892061c61440c2040 6 [181896,178305] [0x12524b2c4c4fcfcfcfcfc7b1717171611008,0x156aafbb04104104104104000c08,0xc6c6435756b8b93d3d3ccecf5f5f5e29008,0x18f8e6ececf2322e6e6e6f8f8f9050429008,0x100139088ccc4b208f7166fff0eefff06e92b15f15f123d9808,0x41115038ac104102b04104000c08,0x1239a92c2bd0d0d0d1912af21030f0811008,0x2046290a32b5f162c95b260cd9a08e08,0x20403eddbaa553a74e4c9a3ca9410e08,0x1333272c6c6a528ff0b1124a7010d0c11008,0xe4f060c1748b4b27271ad2df57576229019,0x91668dcda6d3f65b0387c3d63297fbfe4629208,0x65c7064cb0849ae86a000a10,0x5b7a904134103504144104000c08,0x49e92b2d0cf0431213bf14400c08,0x6fd8ebaef3cf410473b2eba08c08,0x6fd82cb6edadb6ea9538e4c08c08,0x20762cc9a26aef20c0832df408408e08,0x25f126ad7a5a6edebf751a2469008e10,0x247230a563e8b0a2474b49b428608e10,0x101ba9eecf8dd60f4fb00e96cdee4ea11020,0x1272ca2d2ccf4faf5010c812917111011008,0xff3a750504cf110b1716cf1cf3292811008,0x13d847cd0d0a3270309151722f9050411008,0xe6f2f2dab6a8c14521448ed737372a29008,0x7b64a629569d54ab4ea00a08,0x4ad98dcefc0f4104503d2ca00c08,0x416a1140bc0e3f72734105000c08,0x4128ede6ed51cb3b12c305400c10,0x1f6af2c0fc6c3564104114000c11,0x4d598ebaec4d395954c514a00c10,0x6500eaab0410cd371310eba08c08,0x6fd8aba62d31c71b5c34f3408c11,0x67a869ab250d38e3b1c71ca08c08,0x214254ddbbc70fe0c170f1fc18200e08,0x19321d66cbf80ab0de80fe0489610e10,0x20367ad98a469464ce4ec6a46a210e08,0x2e5c0b1224ea2e5e3c8d0dec38610e19,0x27cf08ba79aa1120c1433a43fc610e08,0x2d5d0cda5cea2f1e3f7f461428410e10,0x2fdf3ce1c4194edebd9505dbd7a08e20,0x30600cc184585165cb85096cb9010e08,0x105046f23232ae90d131ee5270f211411020,0xe9006d3f510103011920f100d5317a19010,0x1735a44f1013d310101013d3101010021008,0x93e7ce6df63c664b0183c355d2c814223429208]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac4:= An 107 24683 0 [4989649590,2745435993] (Aux57 107 24683 0 0 1 16 0x3441954515451930240264025464a20522052338222ce22ccbbeb05d24121ad72a9e5a5d5300e755617062a36196a0000bbea412305d1ad71a5d6a9e5300e170675562a360002196a000200020002000200020000d5a9d9e1d9e2b49261066105312a033a035263322c2638fd312a0352033a633238fe2c25285a90e1966214d274262774c94a341234120002674e674d2859966290e214d227767424c2cb18618a1861892061c61440c2040 4 [181896,178305] [0x6fd8dfb1990374d6e9b008e011b51a88a31145f013e0265ff224244801e08,0x1b63edb1f665dba8d1d8c4dd0a7a913502a39cb21ef78d7b6285af9f20aa92da12210,0xb1036205f0cc0008001266eb45bdf783cf079e67840006621000200001e20,0x1cdb31007650ab24b5cb36bf8892883b091e9d10aea6cc6bb2e5f2d311c38c178a208,0xab94bd7eed0cfbc1daf076bd2aaf4aab4e3f1451c85d2db073ececf33746b891adf2a419,0x23de64342e48299f426b34b1d713b008ba0ac3a0a5fcdc56b54bbf4dc8e38a020,0x1e8c4ee031543be13be140b3ca37b8cecb40c60cbe12d072b30fc047c36b8a010,0xe166b859ad302bcaa6f29abb706edc1be6b3170ac35a3000040000d53147e54f29e2a420,0x9f2ed4eabcb34d000355bfe53bd532d40010004000a7bbacf2a981c08,0x226e3a022ed643b943b9313abeccbb61d559d559aae3d405a8a4cb0ccb0c8a019,0x19550e08079de393b9f84502a76bbdbcb761f32fba157e4b9e4644871faf85db8a211,0x7ed04cf200039a6800100020004000800100020002b5080010002cfc01e19,0x1f46c8bebbdb37680010031e94c6df734cf22576ec000a0f4f1f631201e08,0x2c94ac94be3ec0003ee4bcd33deebb973d233d234000400040004000400002011,0x1c291c297241426042602b0eab0ed6d1bff1bff1b754b754e317cc37cc378a008,0x1a19691267dbe37ca1bdcadb388706c00020909048484a32cbb5f6790000800012211,0x520aa41727b40008000ec95d92e5db8a3b1475a44b489a221136e26d81e08,0x247bcb1d367af3577d28d9f241bcfb889788548825df6469cf6fb05809e08,0x2004c3bfbef9b798c320b6a9d0d1c5c8bb6cc7fcbaaa44d9400037964b640a008,0x2afcc0004000373b362336af46c8c000400042889ce0cddbc98840004bbc0a008,0x1d008eaa465a6334e9cda4c6978157bcb95f7530ed5673ebc575e88f09cb881b8a208,0xf12fbc4bebac6ba81ae96ab6d02db40b43ff1e4ec7baabb4e30268ecce4eae53b552a408,0x366806cd026c485d334ba668ebcd57356c1a27ac153582a5c60dc54a31df338a3df147bda610,0x65f88ade00040008000f28e0003f688c9d0001cd339a669ef0002e8981e11,0x39b9436189e33d7e9b6922ecc4c00090e1711de92c9df716104830a281e08,0x32a1075dab9c000800100023ddb4f7951b4111c8bced06591381200001e19,0x2a4c79b2a0040008000ac21cd352288d44ed21f2f33048001000274f01e11,0x4c0c50635183d019316c58980ddfd76b8556053923a59ab3300025a181e08,0x840046815d440c28185802d81d9a29dd5b1556624850969273c0f6bd89e10,0x20603bf6400040003cd3400040004000400040004000400040004000400002010,0x2de42be5405fc00040003bd3bcd34000400040ffbbd3bcd33f73c00040ff82010,0x19c0bd1ebf843c3945c0264bcd8951f8c26edc7a1dc651e93f35363fd3f492019,0x2bf04000343840004000385fce962d56c427d7959f25c7f53b04d640c7a08a019,0x2603c0003da7400041ce3e323e3233a5c2594d9daf0a357f3cd3658940000a010,0x1d5dc829ad56ada5c0d1a78ed25ab0efb551c547c00040003496400043360a020,0x2b40ab46ba4bb5a2be7eb602b6d4c5eac4a0b27fa2b03687499f44534e010a011,0x16e6a5f1ce86c17647d04062a070d6e739ac50ed2743382a4853d165b7cd8a011,0x1a6a0d35064dc34849a424de7f6f3fbc4a60d5b06ad6c04b6025d5af138789c38a208,0x1a1bcf3765bd33c6ade356e5e972f4b6dbe3fdd1fee6dacb6d65d447286c943612210,0x1af8f28ec713a3cca20000e715c68831e06226afc61800040001aef71933862d9a208,0x38c10a0554fb80eb886d710ccf4c19e9840000c1cb983ad9ae37b5c6f6c7c78b79b16c672619]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac5:= An 45 24877 0 [5960368173,3963879545,3934519955,2877555381] (Aux57 45 24877 0 0 1 6 0x38208b1cc226db8a0990a2843082430cf14d24618920a2082082081892462c7208208286070c3086085082081142081103081040 3 [181896,178312] [0x71c71491e79482279e520880c08,0x6b269289ca127a08a2624980c08,0x285132c4072e4f428b1e3a6954d0e08,0x346960e4c5ab6d36731e3a6954d0e08,0x84531073b9094a48a580a08,0x6b299289ca2a7a08a2624980c08,0x4e428c94914b4a48a580a08,0x61883082081e9248207a4900c11,0x71cd1491e7ac82279eb20880c08,0xb2c80c7228989268a2624980c08,0x38d0e18408131b42890263685100e08,0x408101434471d34aa7150aa9d450e08,0x254added53a757e56b3a70ca99a8e08,0x3d9eac9c3675cc3c7ee13299b590e08,0x3060c1e4e56adbed86d7e8b9b7e8e08]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac6:= An 45 2093 0 [3962044538] (Aux57 45 2093 0 0 1 8 0x3c4f0f062a35e112121b2ab583f7d685707898a6cfda27ef43d6b7c57078988fe6da27ef4a4d8dbc6a744d1555616ef8a020202020200e9b1b0ab4fc5510909c7c71ac51112dde65cb0c32830c90c30c81c30c61440c2040 4 [181896,178312] [0x136cdb00a9a79b04c1428f6dceb7adf13c016a11408,0x2774f779dc76ed7cbe5b739174525908af09218,0xa8d518b42dc450f39dcbf2731275e83e5800e6a58a9608,0x12fcbf97254683e8f8c2ae6cb50fc45354214891418,0x10fc3f69b426db88e2400ee5448aa2ab4eabd1a9408,0x47474a30363cbcc03d4a21a1c0645d01008,0x587c1ebdaea863c03c3b3a73a9364b01018,0x192c9ed0a980af5944a017e359a29328b691208,0x1565b27cb66acb3b79b94d940cf6bd4f53bd2e11420,0x1a1e87119b212ba0eb454cd568e8b9715b374ea9418,0x359df1f2b488d46a32365375fbca02daa011208,0x20100a11e534c6215695f47343fa00dfb691208,0xd83610e2ee8ebc0f03f6e44a4c1b06fab912611408,0x2a655337a8b8524036c8c050c02c4381018,0x3f614036273261bb30c01fd449364d81018,0x2010080265ea9165402538d7abd5faf18009208,0x201879e3ec84ad804012fbc4041e42fead11211,0x2bf7d8117406d46a429f1461740e5518b911208,0x1cd7415e2b4532a7ffbc694c4ae6b8f1cb6b55a9420,0x1886690d1e8113a6e6c4eced62d9b8b18b9751a9420,0x123c8f5fa7e63ad6b5cdb4bd0ac13051255d4e29408,0x96ae6e39ac942a7c23943c7c53f190bd5792d8e32a9618,0x8d77373d9d14fe7dade4e432d751b5ccd9a72d657d9608,0x39407fa7a032c04faf4f2ab65c404f01008,0x41c1cc29a1c04049405f4040404b4001008,0x636d28bda9b53ab5dcc83135b8e64301008,0x1feffc0ab5830381c82031b73b9e56ff9f81208,0x22f17bf9655700804b2214a48a465f1db589208,0x14bd2fbc2e88d3ccf3450e7498f1bc70fbaf2a91411,0x15b56d9eb5084401003b70049d00400ecc372719408,0x14bd2f8daa64fbd4f53b12b56c9ea7b0ad2782a9408,0x8df1bfa8aad506ed9db4d6845269bdb7b8eecfe71a9611,0x6eeddff8a39646f4de9c897ab4a55f2beb790026429608]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac7:= An 110 16879 0 [5960368238,5960368366,5020844278,3582198682,3582198683,3582198714,2642674620,2642674621,3581969342] (Aux57 110 16879 0 0 1 5 0xb263183e4e8c5ef3de31842118420f7c61084210842104b2b57c9d08c6105b210ad080430c70c60c3144083041081040000 4 [181896,181448] [0x20a5420b297bd78c7bda8a20,0x6ad5abb7682244952a3bb77060a8e20,0x1cc639c58c6737bdf1888a20,0x22b5c6302139c78c7bda8a20,0x6444cc44444444400810,0x26d6ce754a6b572354a28a20,0xc6cd9b367555ab86f684488f9c28e10,0x20d641f07bdef8c20e700a10,0x1a32cb8e48f3d555034d4d310c20,0x549126cd8a18b1c99162f5f8b158e10,0x44444444440c7cc00811,0x443335a43bc3ac400810,0x6d6d6e95bf3981a14a18a10,0x20a542115aef7aa535aa8a20,0xdef1947efd6b3f7eb598a18,0x1e94beae4235a69cf9ca8a20,0xd0c993265459cb7ee6abd4b0dea8e10,0x24f7a588d69ceb420a510a20,0x2ab5edef632b5935b6b18a10,0x15cb2b2ce76daaab641034d28c20,0x12befa6c9f9f2db7641028a28c20,0x499b31e549f36666cd3e6cccd9d8e10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac8:= An 39 12351 0 [5960368167,5960368175,5912429161,5912429177,5813568143,5929173655,5912429305] (Aux57 39 12351 0 0 1 8 0x3f544dcfcfff59966063e3e8a5d65da12124947f4dcfcfff5659a063e3e89665dda121248484b5f7b7926020202020200c0c31b3b38f80c0ef3f711f45c5ef33331f864670b371de00c0ef313f5f464670b1f35e09c9edf0f0dd4e1cd1c730b2871c92071c61440c2040 3 [181896,153224,181840,153168] [0xd3d21334cda9d7ab59685a31880dd380e038869418,0x12d6b2b1597840cbe7d41a83e34c532871d1210,0x1b49e0944b1231d664723bd1a27ad46a5791208,0xdf95b4f53db82c379a007e600b0de67e6008011408,0xa3d8d4e539b8d497c6759d693873242e8bad9a9418,0x6e8524989315c2bb2fe60340687f52dc7c00800fbe9608,0x674a6c6b0d6464a03345a5b4b846dfda7c638c74ee9618,0x7285749c93944cb06ebde9bd37e3645debf37e70469618,0x39978ae2602e1ea0e5e26014e0203201010,0x2a200f9ca35ae51d9da7dae260202841008,0x1ebf5090a2d9ae9f5f6019ae9f5f6001018,0x374fc8c8f05aefd2d2f560219e9ea189008,0x1007321b1d0672c29d7268db397312abd081208,0x1ef6f96e0b09c9bcdf70b84ba91902806209208,0x157e6160b12db5da1feff8729316dd6ecc51211,0x16ed995caf447ad258ac5b54cf2700804e51208,0x18b2487ee74dc7bc60f2d88a026938a15509210,0x1c74797cbf4c8abf5dcee7eb62b2cf67e011218,0x1fd4598e0f09aaaa62f1791c9a3ce6735009208,0xa68c3802007593692a6e9c66b626008c200af91408,0x8035f4f13c8a5c8a75ec7b1fb6d2ad7d1f480d1418,0xa15d73f1a79f1f6851c67265684a1571dc495d1408,0xc2d895e57985ebb89db56d631939ba8ea3a9189408,0xfd108342488420f91dfc80273ab56d80200ac59408,0xec2c0080207eb31beda2689c37166d9da76a5e9408,0x42858698f3142865f10221caf8e0cca21c469411cd1608,0x5cb364b3a7cc4f80126dbf4009e11320044294d1821610,0x68f47282504d93b8efb60d41a89b6d9eb44588b0da9608,0x4c01c52ba574424e126265ccb9e4982444eb9d738a9608,0x5e83e458a8b4c2b5efcdffc2f86ab064aca79af35e9608,0x74356ea3546c67c851898630c99d2dd6ec9f93f30e9608]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac9:= An 254 32766 0 [2892236766,5019016125,5960383998] (Aux57 254 32766 0 0 1 4 0x3199a661d56f215d6f2155ef12222a9a22228f5de64aed668ad6e69a5de68df5e6496ee699e5e68ddf6656222699de669d55776222222199ab124503ce34c2ca1092071061440c2040 4 [181896,178312,181448,174280,177416,173832] [0xce32b29cb5cacbf151738e28c18,0x33643c442bbbebb80818,0x33343c442bbbbbb80810,0x64cc36443444cb408820,0x2272b99c47c445c10828,0x12cb8b2cc30da7c3041634d28c10,0xdb6dc30bcf3d848db6dcf6a8c11,0xb2cfc0baaaab549040bd12c0c10,0xcb35b26aaac39cea2934d658c10,0x6ad60bb6ac994a7d120c19aedaa8e11,0x93b52491cb200628,0x3248a39a4d200618,0x2ac443bc2c4ccb300828,0x266323ecbbbcebb88821,0x34cb1ba256daadd90820,0x2adc2a23d69e4e490819,0x12db41908460f83e30808a18,0x1ad9b5a94b2555ae37a10a11,0x111eb971bd16b5d34b890a10,0x210d41f39cd4d7bf29898a28,0x1ad9b4e843b544a6b5aa8a10,0xf38b52ec41cc3ce2f998a10,0x1088d22d6c3f663132f28a28,0xb2cb51432cb38d6cb2ce35a8c28,0x7b6dc6ea69a72d7041049228c28,0x10418b4b41042f42f3d241020c28,0xcb2cbefaaaaaddb04104d028c28,0x6cdb52a3cf5ecd7afdebd9af5fd8e10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac10:= An 5907 5907 0 [5960374035] (Aux57 5907 5907 0 1 1 5 0x2ed6b9b4935ae9522e73df56ddb46b9b2951ae745f573dadbd1ae73e3573ded6e1f084210841ce751d46b5aebd1ee73e356bdf06e0d10410c2ca2481041c61041440c2040 4 [181896,178312,50856,47272,152090,137754,119330,104994] [0x4ca4c444444444400908,0x2177c14f855b26a610d10a1a,0x8b15fe342d5ac78f05d409932328e1a,0x1efad4658f57721390e28a10,0xfbf156834d4d1c0db73c9090c10,0x252356539c156a3a2bb90a08,0x8911f6234c58b79f262c59715fa8e1a,0x7cc9c3eb9162c52b2d8b193267a8e1a,0xb555b38643990710,0x3e2e2c44444444400808,0x86f5be14ad9b3f96fe0c19541c28e10,0x10594c46430bd0406d35c0f90c08,0x90cf249646f80629,0x30302a605a35b5afcdc7c2c2bcdad4d9028,0xe3573530734306b1c1041920c08,0x114524c630c4f2bec313caf98c29,0x13ab0f219f0b73c2f3d554f28c29,0xc552552430c30b61db6db3a8c1a,0x524d2494d8f80628,0x9248e6752cf80628,0x9248667d4ce80610,0x3e2c2c44444444400828,0x96a5a8f8c2108c612808a1a]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac11:= An 5941 5941 0 [5960374069] (Aux57 5941 5941 0 0 1 6 0x345934e8a2299a6a2896d28a134e68a289a6a87257255ac71c72081c72482092871c95695c72092482082082081ca255a571cb2081c71ca1695c94c0c30cb2ca2490c32070c61440c2040 4 [181896,181441,152090,151635] [0x55533255551446600818,0x72e5cbfd2aa74e6d816d1a2e71a8e18,0x96b4dc5c741f3e7d72db79edeaa8e18,0xc31860c36c5b6b094f3cf390c18,0x6434344c4c5bb4b4cccce6bfbfbfbfd9028,0x195363c796dbb793248cd9b4e9a8e18,0x34e5c2177420bb3e0b800a08,0x133eb5a59ee7342a58c08a11,0xe3f22f9c2f2d2d3346e57608c28,0x295ab56acf24488101a408122410e18,0x59a5d44d4c45c4c80818,0x9bf4575d6b32fbf8b8fc5110c18,0x58ee3d0a7099bfa2da9439f1a310e1a,0x6ab3344bc44444400818,0xd2942ca9421484a10a00a18,0x290abe1684210bb210600a08,0x429f41c6e99a9fbfb6ab76a8c18,0x249c49c5a8ca7c77aebb2c98c18,0x94a93abd021308138c528132920e28,0xcc2c8c2efc03a3a374937b4b7b7d2a9018,0x41d37f440cc40e400808,0x641c57c440e1c1c00808,0x23356356453564500818,0xd08435082e169c20ea00a18,0xd0b42888de108c274800a18,0x90b5a508421083296500a11,0x2c9741d993970641f0680a08,0x1eebce767be31a39d1880a18,0x3c759d7182df0abe10588a18,0x7c3843840d4304aec1435200c18,0xb3f5bf728eccbe4f37837390c18,0x1726fa69c52b2ccb132ccac90c18,0xac35436b2b56b62d41635490c18,0xaa1c23cc0e11041dc0fb6598c08,0x12fe454d8f99418d3dec09342810e08,0x80f2040d1555c081028c05b62c28e18,0x5d0a13e7c764c98f1e8b972ddb98e18]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac12:= An 106 106 0 [5960368234] (Aux57 106 106 0 0 3 5 0x28e751ce7d5ef7bdefabdef7528e73b4b5c21075d70841f26463172ef0841ec94631b4e6c631b683def6c2cf7be0d6ca52a39d27bdd4749ef7c9f0841cea49ef7be5084210842108420e8c530410410520410414410414010410413c104104138104134c04b04a2481c11c60410410450410440c1081000000040 4 [181896,178305] [0x933764b2c9600611,0x4a7ed5b5cb680619,0xd0d421453e8f88a368a0a11,0x8421084631842108c2015ac2108424f7c2127bc21093df18c2108c610800a90,0x24cc44443c444c380811,0x8a32cb2ae6d70d683525d248c11,0x16bad6b92bdf43b2d68a0a10,0x3344433c3c43d4380810,0x373c514504313efbd4c0eba0df32acb2f3430c2d53249220c59,0xdc30c30c104103f0410bf00332c104104113efc1044fbe0df37a289d6451447db1c71c8c90,0xd6d2946ba1393dd09d00c687fea55294632d6b20a50,0x1ccccc44bc4444380ec444453bc453b84453bb4c4434c4400890,0x1084210846107c1f49d01ef9c2129421084231888a51,0x2040810204183020408306240802c58d4a95264c351e3a0419abd747efe1c0810a14081020408306088ea0,0xdb77a37bb3baece529451948c10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac13:= An 1880 1880 1 [5960370008] (Aux57 1880 1880 1 0 2 3 0x2db52b6aaada95a95b5556d4adb7491b9a38e4cdc8de91c73492491b9263010410412c104104a0410490412011c60410410450410411010410c1042040 6 [181896,153168,178305,120849,145986,117258,69987,41259,66396,8940,34077,5349] [0x1fffc0fffe00276,0x84204e46312ddef7bea58a20,0xb6ab6948f5332d228828,0x15aec91d924800620,0xf4e3d6a7458b2e5cb4f5d6ddbb78e36,0x4d735d5400429,0x17657711110bcbca38836,0x168b3b24762c08620,0x27cf3f567bc850a1425f7d7e56b78e36]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac14:= An 103 15871 0 [5960368231,5960368239,5960368255,5960368367,5960368375,5960368383,5960368639,5956469355,5956469371,5842928303,5958533815,5842928319,5923209966,5842928367,5923209974,5842928379,5923209982,5842928383,5842928571,5842928575,5923210238,5842928639,5710808783,5942019799,5710808799,5710808815,5939955445,5839030007,5710808829,5710808831,5942019935,4785964923,5939955581,4785964927,5710809053,5710809055,5923211262,4785965055,5942022111,5956474611,5839034103,5958539063,5958539071,5841098619,5923215230,5841098623,5923215358,5960374783,5842934719,5923216382,5842934783,5942026207,5960383999] (Aux57 103 15871 0 0 1 4 0x31222213222211322a91332211232a95666aa22222060000061850001450c01040c2080040 4 [181896,153224,181448,152776] [0x3fff80208,0x64444444444444400808,0x190c420c8621064310810a08,0x30c6319084210a2114a10a08,0x2cab295294a5245294a10a08,0x1934d34d45145145230c49210c08,0x20a839d294a5272350810a08,0x34e739d08421091a52910a08,0x1231830c49249248649249210c08,0x1934d41054f3d041438e41010c08,0x8329f5d269a7d749a69f5d58c10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac15:= An 103 32359 0 [5960368743,5956469359,5956469375,5923209975,3582198681,5442668276,5442668284,5442672368,5438772977,5570893591,5570893599,5537634108,5537634109,5537634110,4715780606] (Aux57 103 32359 0 0 1 3 0x399246ed923b248e590f92472c91c96492491bd244b691b9a44adb4b2892041071851040820c3081040000 4 [181896,153224,181448,152776] [0x68bbbccf99c444428810,0x32b5bdf2949ef9bdf0818a10,0x3e73b5b4739ceabdef7a8a10,0x1ced39cbbf56b5dfab5d8a10,0x34244634a516ea528b740a08,0xa0eddbb76fa0c183063c78f1e3d8e10,0x632bbc5d334444410810,0x233772aaf72aaf718810,0x317553becc9becc98818,0x30a74212841ef84191898a10,0x21084210bc9ad7626e720a18,0x30634a4f7be527bdf2928a10,0x2ac93190b59cf75eef840a08]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac16:= An 31 32767 0 [5960368159,5960368191,5960368799,5960369055,5960372223,5960374015,5960374271,5960375199,5960376319,5960384511,5960400895] (Aux57 31 32767 0 0 1 5 0xd2d6b5e9ef739d87b9ee761ee73dd87b9ce7e2cc6319a5e96b5e9cf7b9d873dcf761cf739f86598c6696bd2d7a739ef761ce7b9f8632cc6696b5e97a739cf7e18c6599a5ad6bd698c632da7bdef7d544d24503ce34c2ca2481c61440c2040 5 [181896,120968,146056,174280,142024,80648,180944,55504,176912,105232,115536,137040,88152,152216,169240,72472,140120,50520,119904,173664,54944,43744,107360,78688,46432,144488,83560,108648,50856,104616,71912] [0xaaaa38888a8888a00828,0x6aaa64a9a949a9a00810,0x19965c535e082c99e79e86710c20,0x27873cc975d8e9bdc7288ae28c18,0xf9f3ed675d3a753e4b972e68cb28e10,0x8f8f8f8f35888888885878787878a871008,0x7575c3c31b6262aaaa8673737f7fa989018]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac17:= An 15 26895 0 [5960368143,2892234813,1818755198,1818755326,1818755582] (Aux57 15 26895 0 0 1 6 0x31659659add79e79ead1c1b6dbb91b9c71cb516f06dbb9172e71cb516dbc1bba082082081171cb9cb516db6f0b9171c72eb6975d75d8cb28a28a1091041081c41061440c2040 5 [181896,174280,177416,181840,170192,176912,181336,170136,172824,177248,169632,172768] [0x399cce6731e9369b4da6fca9b4da6d37e5b9208,0x35adca1ef7ca2d6b6d500a10,0x31908388ea52b03463200a08,0x2116b298c64f2c64d9900a18,0x1d7e49176189a691d56083308c20,0x1382084f757760a5879886a08c08,0xddbbd7a959b3850a2be7ce1c4d10e18,0xcd9bfa2a9b3c79222b6610a45110e18,0x6f6f6f6f4b6d6d6d6da3747474748029008,0x9a9a9a9a5e818181818d838383838329008,0x696969de337676768b82595959b9c841010,0x32994ca9b1c17abd5ec8e46d76bb5ddf5b89210]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac18:= An 239 32495 0 [2892238813,5960373999,5020850039,2892242909] (Aux57 239 32495 0 0 1 3 0x3b6e492491692453491d92472c9149a472591492dadbb492082082070841451851040c2080040 5 [181896,174280,177416] [0x7fff00208,0x12492492492d00608,0x1274ccf243e410608,0xdf6edcdc9e408610,0x1aaaaaaa00408,0xdc91c92492400618,0xde6e492256d10608,0x444dd555ee666cc28810,0x420b5ae10ab9b083e3068a08,0x18d2949ad6dacb5c69458a10,0x1d75d5d78a271c71b6e186158c10,0xf54f9e76596609206a086588c10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac19:= An 4060 4060 1 [5960372188] (Aux57 4060 4060 1 0 1 3 0xf236e78db93b6db7e46dcf249246dc9c60410410450410411010410c1042040 2 [181896,178312,146056,181889,178305,146049,181826,178242,145986,69987,66403,34147,69980,66396,34140,69917,66333,34077] [0x2febfd548436,0x1593c924924d0621,0xeeefaef4f4eef550819]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac20:= An 2012 2012 1 [5960370140] (Aux57 2012 2012 1 0 1 5 0xd42105ae189961084f058420b5ea102c210c4e10842102c2109e060410410450410411010410c1042040 6 [181896,178305,69987,66396] [0x554bfafe08436,0x19d1c6cd9c39f0debd954253e7c28e20,0x45b115491111a8918818,0x8436d6c21584210842000a18,0x739ced3df5ad5ad9ce628a36,0x1ab56ad72b0610a46056ae4c3b628e28,0x5575555600428]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac21:= An 102 102 0 [5960368230] (Aux57 102 102 0 0 1 5 0xd39ce739da739ce8c63173a10842108c5ce8c44041041043041041081041081040040 4 [181896,152090] [0x3943c3c3c3c048c8c8c8c8c040404059010,0x144773b3d53c3d508810,0x6bbbbecb3352c4410810,0x346342108416bf39c94d8a10]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac22:= An 1884 1884 1 [5960370012] (Aux57 1884 1884 1 0 1 7 0xc51664032d22e298660348d1ad2a551a019698a2cc3301a45c532040810204054aa3468d6860410410450410411010410c1042040 3 [181896,153168,69987,41259] [0x1fffc0236,0x8206f282082082082582d800c36,0xe6aaae680436,0x82c820820c5b820825820800c18,0x3c66eb1b4450205a81019c09b000e18,0x1e9a171a3824d46ad5f0d55553ebf1e9020,0xc361b0f12e766b35cb338aa91a8ecb84129218,0xa281b2ca3b4b8f78ed2edb48c18,0x4e810216780f9940ef0204081010e36,0x2c94b254a3b360a9bed5ac753650e28,0x82d3a58208208208324e0800c36,0x8205a0ce081683d960820bc8c18,0x15af50ad747423a9a08af4639790e18]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 6000000 in
def Ac23:= An 7100 7100 0 [5960375228] (Aux57 7100 7100 0 0 1 4 0x3a21562ca2e22e0a2e31999b2396214aee221b19b1a2e0a2e17a2159b319a22e0ad623962222ec96217a2222222156238f04138d30b2812481c6045103042040 2 [181896,178256,152769,141849,119554,104994,82251,67691,45396,34476,8989,5349] [0x5295ce1631d5def656b0a28,0xb0b1d111110b11c0828,0xfffe0228,0x50b2d733126ce2fbf2d0fb90c29,0xa14f7cd20c841759c208a20,0x5cd2d92d628a5904904903d0c20,0xc9fc924327e0628,0x1b7b2b6d327e0628,0x12b727356b4a0621,0x10911d55111091180828,0x10eb198911106b188820,0x16577684f5f55e6e8821,0x6adb0dc98e8492d8caa8a20,0x79998c2d6ebd1b69aad0a21,0x52953fc92c9490b8d2f0a20,0x4a6b5ac214a416b9cee8a21,0x5504f01ecb2fbf5c13c76c10c11]
  (by decide +kernel)) (by decide +kernel) (by decide +kernel)

theorem Ag {P: PairTable} {m: Mix} (hp: Doubly P) (h: Fits {Q | Doubly Q} P m)
    {L: List ℕ} (tested: PLift (AP L))
    (ok: ∀ b ∈ Amasks, b ∈ L ∨
      b ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,760,662,692,657,684]: List ℕ)) :
    Candidate 0 P ∨ Shape P 684:= by
  obtain ⟨b,hb,hs⟩:= Aux48 P
  exact (ok b hb).elim (fun e => tested.down hp h b e hs) (fun e => Aux54 hp b e hs)

theorem L2a {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Doubly Q} P m) :
    (Candidate 0 P ∨ Shape P 684) ∧
    (Shape P 684 →
      (∀ l, 0 < m.w l → yz (m.t l) ≠ pmatrix (Equiv.refl C)) ∧
      ∃ J : Finset Slot, 1 / 2 ≤ ∑ l ∈ J, m.w l ∧
        ∀ l ∈ J, ∃ p ∈ fivePerms, xz (m.t l) = pmatrix p) := by
  exact ⟨Ag hp h (Aj (Aj (Aj (Aj Ac0 (Aj Ac1 Ac2)) (Aj Ac3 (Aj Ac4 Ac5))) (Aj (Aj Ac6 (Aj Ac7 Ac8)) (Aj Ac9 (Aj Ac10 Ac11)))) (Aj (Aj (Aj Ac12 (Aj Ac13 Ac14)) (Aj Ac15 (Aj Ac16 Ac17))) (Aj (Aj Ac18 (Aj Ac19 Ac20)) (Aj Ac21 (Aj Ac22 Ac23))))) (by decide +kernel),Aux46 hp h⟩
theorem L2b_aux1 {Q : PairTable} (h : Doubly Q) : Doubly (fun i j => Q j i) :=
  ⟨fun i j => h.1 j i, h.2.2, h.2.1⟩

theorem L2b_aux2 {Q : PairTable} (h : Doubly Q) {x y : C} (hxy : 0 < Q x y)
    (r : C) (hr : r ≠ x) : ∃ v, v ≠ y ∧ 0 < Q r v := by
  by_contra! hn
  have one := L2a_aux2 h r y (fun z hz => not_lt.mpr (hn z hz))
  have less := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => if r = i then (1 : ℝ) else 0) (g := fun i => Q i y)
    (by intro i _; split; next hi => rw [← hi, one]
        next => exact h.1 i y)
    ⟨x, Finset.mem_univ _, by simpa [hr] using hxy⟩
  simp [h.2.2] at less

theorem L2b_aux3 {Q : PairTable} (h : Doubly Q) {x y : C} (he : Edge Q x y)
    (hx : ∀ z, Edge Q x z → z = y) : 0 < Q x y ∧ 0 < Q y x := by
  have hr := h.2.1 x
  have hc := h.2.2 x
  have eq : Q x y = Q y x := by
    have aux : ∀ z, Q x z - Q z x = if y = z then Q x y - Q y x else 0 := by
      intro z
      by_cases hz : y = z
      · simp [hz]
      rw [if_neg hz]
      by_cases hz' : x = z
      · simp [hz']
      have sub : ¬ 0 < Q x z + Q z x := fun hh => hz (hx z ⟨hz',hh⟩).symm
      linarith [h.1 x z, h.1 z x]
    have su := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ => aux z
    rw [Finset.sum_sub_distrib, hr, hc, Finset.sum_ite_eq, if_pos (Finset.mem_univ y)] at su
    linarith
  constructor <;> linarith [he.2]

theorem L2b_aux4 {Q : PairTable} (h : Doubly Q) {x y u : C} (_he : Edge Q x y)
    (hx : ∀ z, Edge Q x z → z = y) (hu : Edge Q y u) (hu' : u ≠ x) :
    0 < Q x x := by
  by_contra hn
  have rest (v : C) (hv : v ≠ y) : ¬ 0 < Q x v + Q v x := by
    intro hh
    by_cases hne : x = v
    · rw [← hne] at hh; linarith
    exact hv (hx v ⟨hne, hh⟩)
  have first : ¬ 0 < Q u y := by
    intro h1
    obtain ⟨v,hv,h2⟩ := L2b_aux2 h h1 x hu'.symm
    exact rest v hv (add_pos_of_pos_of_nonneg h2 (h.1 _ _))
  have second : ¬ 0 < Q y u := by
    intro h1
    obtain ⟨v,hv,h2⟩ := L2b_aux2 (L2b_aux1 h) h1 x hu'.symm
    exact rest v hv (add_pos_of_nonneg_of_pos (h.1 _ _) h2)
  linarith [hu.2]

theorem L2b_aux5 {m : Mix} (hw : ∀ l, 0 ≤ m.w l) (hs : ∑ l, m.w l = 1)
    {f : Slot → ℝ} {b : ℝ} (ub : ∀ l, 0 < m.w l → f l ≤ b)
    (avg : ∑ l, m.w l * f l = b) (l : Slot) (hl : 0 < m.w l) : f l = b := by
  by_contra ne
  have lo := (ub l hl).lt_of_ne ne
  have bad := Finset.sum_lt_sum (s := Finset.univ) (f := fun r => m.w r * f r)
    (g := fun r => m.w r * b)
    (by
      intro r _
      rcases (hw r).eq_or_lt with hr | hr
      · rw [← hr, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (ub r hr) hr.le)
    ⟨l, Finset.mem_univ _, mul_lt_mul_of_pos_left lo hl⟩
  rw [avg, ← Finset.sum_mul, hs, one_mul] at bad
  exact (lt_irrefl _ bad)

theorem L2b_aux6 {x : ℕ} (hx : x ≠ 0) : ∃ i, x.testBit i = true := by
  by_contra! h
  apply hx
  exact Nat.eq_of_testBit_eq fun i => by simpa [Nat.zero_testBit] using h i

theorem L2b_aux7 {P : PairTable} (_hp : Doubly P) (p : Perm) (a : ℕ)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    {i k : C} (hne : i ≠ k) :
    Edge P (p i) (p k) ↔ a.testBit (bitIndex (min i k) (max i k)) = true := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le,hs _ _ hl]
  rw [min_eq_right hl.le,max_eq_left hl.le,← hs _ _ hl]
  exact ⟨L2a_aux3,L2a_aux3⟩

theorem L2b_aux8 {Q : PairTable} (h : Doubly Q) {p : Perm} {z : ℕ} {B : C → C → ℕ}
    (he : ∀ x y, x ≠ y → ((B x y).testBit z = true ↔ Edge Q (p x) (p y)))
    (hd : ∀ x, 0 < Q (p x) (p x) → (B x x).testBit z = true)
    (x y : C) (hy : 0 < Q (p x) (p y)) : (B x y).testBit z = true := by
  by_cases hxy : x = y
  · subst y; exact hd _ hy
  exact (he x y hxy).mpr ⟨p.injective.ne hxy,add_pos_of_pos_of_nonneg hy (h.1 _ _)⟩

theorem L2b_aux9 {Q : PairTable} (h : Doubly Q) (p : Perm) (z u : ℕ) (hu : u.testBit z = true)
    (M : C → C → ℕ) (hm : ∀ x y, 0 < Q (p x) (p y) → (M x y).testBit z = true)
    (x y : C) (hxy : 0 < Q (p x) (p y)) :
    let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    ((al fun r => if r = x then u else row r y) &&&
     (al fun v => if v = y then u else col x v)).testBit z = true := by
  intro ex al row col
  rw [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · apply (L2a_aux9 (fun r => if r = x then u else row r y) z).mpr
    intro r
    split
    · exact hu
    next hn =>
      obtain ⟨s,hs,he⟩ := L2b_aux2 h hxy (p r) (p.injective.ne hn)
      obtain ⟨v,rfl⟩ := p.surjective s
      apply (L2a_aux8 (fun w => if w = y then 0 else M r w) z).mpr
      exact ⟨v, by rw [if_neg (show v ≠ y from fun e => hs (congrArg p e))]; exact hm _ _ he⟩
  apply (L2a_aux9 (fun v => if v = y then u else col x v) z).mpr
  intro v
  split
  · exact hu
  next hn =>
    obtain ⟨s,hs,he⟩ := L2b_aux2 (L2b_aux1 h) hxy (p v) (p.injective.ne hn)
    obtain ⟨r,rfl⟩ := p.surjective s
    apply (L2a_aux8 (fun w => if w = x then 0 else M w v) z).mpr
    exact ⟨r, by rw [if_neg (show r ≠ x from fun e => hs (congrArg p e))]; exact hm _ _ he⟩

theorem L2b_aux10 (f : C → ℝ) (hn : ∀ i, 0 ≤ f i) (h : 0 < ∑ i, f i)
    (p : Perm) (z : ℕ) (g : C → ℕ) (hg : ∀ i, 0 < f (p i) → (g i).testBit z = true) :
    (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5).testBit z = true := by
  obtain ⟨i,-,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hn i)).mp h
  obtain ⟨k,rfl⟩ := p.surjective i
  exact (L2a_aux8 g z).mpr ⟨k,hg _ hi⟩

theorem L2b_aux11 (w n k i : ℕ) (h : (w ||| (w >>> (n*k))).testBit i = true) :
    ∃ j, j % n = i % n ∧ w.testBit j = true := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
  rcases h with h|h
  · exact ⟨i,rfl,h⟩
  rw [Nat.add_comm (n*k)] at h
  exact ⟨i+n*k,Nat.add_mul_mod_self_left _ _ _,h⟩

theorem L2b_aux12 (w0 n : ℕ) (h :
      let w1 := w0 ||| (w0 >>> (n * 1))
      let w2 := w1 ||| (w1 >>> (n * 2))
      let w3 := w2 ||| (w2 >>> (n * 4))
      let w4 := w3 ||| (w3 >>> (n * 8))
      let w5 := w4 ||| (w4 >>> (n * 16))
      let w6 := w5 ||| (w5 >>> (n * 32))
      let w7 := w6 ||| (w6 >>> (n * 64))
      let w8 := w7 ||| (w7 >>> (n * 128))
      let w9 := w8 ||| (w8 >>> (n * 256))
      let w10 := w9 ||| (w9 >>> (n * 512))
      let w11 := w10 ||| (w10 >>> (n * 1024))
      let w12 := w11 ||| (w11 >>> (n * 2048))
      w12 % 2^n = 2^n-1) (i : ℕ) (hi : i < n) :
    ∃ j, j % n = i ∧ w0.testBit j = true := by
  let w1 := w0 ||| (w0 >>> (n * 1))
  let w2 := w1 ||| (w1 >>> (n * 2))
  let w3 := w2 ||| (w2 >>> (n * 4))
  let w4 := w3 ||| (w3 >>> (n * 8))
  let w5 := w4 ||| (w4 >>> (n * 16))
  let w6 := w5 ||| (w5 >>> (n * 32))
  let w7 := w6 ||| (w6 >>> (n * 64))
  let w8 := w7 ||| (w7 >>> (n * 128))
  let w9 := w8 ||| (w8 >>> (n * 256))
  let w10 := w9 ||| (w9 >>> (n * 512))
  let w11 := w10 ||| (w10 >>> (n * 1024))
  let w12 := w11 ||| (w11 >>> (n * 2048))
  have he : (w12 % 2^n).testBit i = (2^n-1).testBit i :=
    congrArg (fun x : ℕ => x.testBit i) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and] at he
  obtain ⟨i11,e11,he⟩ := L2b_aux11 w11 n 2048 i he
  obtain ⟨i10,e10,he⟩ := L2b_aux11 w10 n 1024 i11 he
  obtain ⟨i9,e9,he⟩ := L2b_aux11 w9 n 512 i10 he
  obtain ⟨i8,e8,he⟩ := L2b_aux11 w8 n 256 i9 he
  obtain ⟨i7,e7,he⟩ := L2b_aux11 w7 n 128 i8 he
  obtain ⟨i6,e6,he⟩ := L2b_aux11 w6 n 64 i7 he
  obtain ⟨i5,e5,he⟩ := L2b_aux11 w5 n 32 i6 he
  obtain ⟨i4,e4,he⟩ := L2b_aux11 w4 n 16 i5 he
  obtain ⟨i3,e3,he⟩ := L2b_aux11 w3 n 8 i4 he
  obtain ⟨i2,e2,he⟩ := L2b_aux11 w2 n 4 i3 he
  obtain ⟨i1,e1,he⟩ := L2b_aux11 w1 n 2 i2 he
  obtain ⟨i0,e0,he⟩ := L2b_aux11 w0 n 1 i1 he
  exact ⟨i0, by rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Nat.mod_eq_of_lt hi], he⟩

def L2b_aux13 : C → ℕ := ![2321,
    1961,
    1781,
    1421,
    1241,
    1241]

def L2b_aux14 : C → C → C → ℕ :=
  let G : C → C → ℕ :=
    let e0 : ℕ := 0x180121c580810480601c584121fe03f8019380839397f87e3f800ffe06f5820fe003ff810080785239bd7853a1020c2119cc018021c307c06bc03e00865088d785098e061e0000000187800000001fe001e18001e187f81981f8019f99f801981f8000018198181e19f99f9819819e1e400801801800230600d7f0060005010235fc05010607f55fc1e2c3c404d7415eeb97dfe181877181800c0770c0661c619ef1e3d7e03d0767bfc5014070db58d13c842148d0535084255001a134728e01530118443101861860001820c6198c002198164c112014a4405059800080600022043e004000180043e0000c010f0180fe00400800780200110001170020440117001801801ff8000411081120088011c7000020040081c00400400808780000100
    let e1 : ℕ := 0xaff50534eb8c94db800c45091832a5cba51a32536e040294244937294e316810548a83dd80908c8d720a06a0d83830c0422015b3a6041028d29d28071089726c15814130c2ef50c2ef4030600c188a8b41bab0c2ef4022c0086d0a0c19baa000b418608b08b1e6a000000a60000a88a8861821040d3e461040255f1100289be1000084004101056d3e172ec29fb5dc14febac01a8a1c77a265af1f0b8af4a1c71afd0e2d3d1463b800015d6455591506500929548e2a004901495c0e141890701152028814480a524a5a028650882450030082268900a8111054412c90002a02a8008409501000a5400440020802200a34630000108024004200902200500100e0209842a09222a1d4002a20000000aaa002b6104100002480000002110008950004
    let e2 : ℕ := 0x6090b250101240030b25049019a940fe6cc1182cdf67af48ec7320f57f045236cd2236240a032d435fc32ce020830846ac04140a3c04c99670270c1901432cf014f40141580000005059000015800674065014065567c25803556d76d60425803540003443454076d774e3445247f410040402008808c0492a4f8108100840cb13f00843f91a3efa0d742809602eb7dd66ff5c1438dc44405018dd0180a38af38ffc2f8bc285bcff6280a1893cb928da4240a3488d904243a0000eae8b5082648045219042522448000288b1166080816441b208a02454802826600008044010228906040081002881604200085a5600da10020100e0800012004056080048405600188495606182088808a00480100071c008010028120100100200102380010
    let e3 : ℕ := 0x1800181f80007f806001f807e01fffffffe181800181ffe01f800000007f8607e00000001ffe01fe001fe1fe1e404108001fffe0187f00000f0080007e1e001e01e01fe07e00007e001f8007e001fffffe00000000000007e000001ffe00007e000000001ffe000001ffe001ffe001ffe821087ff8000002001e00020001e000078001e0007ffef181ff9bff00db0001f8737f607f81f87f8007e1f87e1e00001f8001f8781f807fe1fe61999e00619819f20780180c6d800670801fe380200744981e07000380001f8007f80001c000701c38780007900c03266600001fe000000070000001c000070000e0001fffe000000821080000003e00021e000078001e0007ffe000000000120600010c32666000010000001f00000208210f0000000400
    let e4 : ℕ := 0x1555f82639f9183b781022260838813267e6e460ede20202982240c9f998cb904093f206664026262e484380726070c302880398e61814070c17370060222cf93807084861999e61999e00618018660601e67e61999e01818060061e18667e00001861e6066061fe00000001e000066066186108182e1e1840602b0f80602261f800420020808219b77c0d4397b6e83abddd5c00781e38f819a78fe66e1aa0638e7f8db82e8c31ee80000bae22ab88a81a804d0ca3456002481266c01ac064e08222c081840e0078181ec0019e006180c0c0040896480c412108a20d32002010f100802078100201e00001800030003018318e000422200010888008848000078008e0298018060607e0054200000014caad80041040000007000000844224c000040
    let e5 : ℕ := 0x604582264e020e55fc39f8edf01c387f962041204640561047f0e01e10e03891c03f87880584073b632e62e6081041c6603e1786028e0309c0039804470862e62ce498001e18001e0667e199f98181e199e0000006606000187e00001866006007e181800060799e1867e660679e1982086306057e0008180040801804080818b83e2c1f90416afa1d2f82bdb583ca01a6bbf9861c6686659e1b8f8ff41830c000fc3180f82f01ffbb0c2ef4030622c6a929424090d64028a90361c83090d0194888608c1018186181b0618018043001c18612a029482421111154048401f000100018020000602021e0103c000c060c1f020800440002001e01008e002220084805600601807f8009044000892400536800800021000380008200084470000080
    let e6 : ℕ := 0x180007800007f80007ffffff8000000000001fe0001ffffffe0000000000007ffffffffffe00000001ffffe000100c20ffe000000107ff0000000ffff800001fffe00000000001f80001ffff80000000000001f80001ffff80000000000001ffffffffe000000001ffffffffe000000000041f0000000107c00000007ffe000007ffffe0000000136fe0003ffc01c7ff8038f3fdf8000007ffe0001ff8001fff80007fe0007fff807ffe0061e0187807f8782602603c1f002609303c003c007f80f00e007003c01f80001c0000e0003fc00ffc00010600300f03f800007000000038000000ff000003fffff000000000000000041f0000107c00006000007ffffe00000000000000000906010603003f800000000107c00000204007e000000001000
    let e7 : ℕ := 0x1faaaf8a88be2e893ea5688ba24e0604092a18ba24f8a89e2e8805104a2c7068a20054488a07f59580971c15801c0c30800054ae6b8400295703594ab8000e2006a0e3a4bae22abae22ab88aae22a0606aa000bae22ab81aae0a286a22a000bae0a28a606a06a00022a22a00006a000001861082af8023842abe0010eabe0002080004200208082f600eff9dfc0db3dfe036f00007faeb87fae0360b8361ffedb600360df836df8000001e79981e66078001207a1e3c000920190bde005c02003cc8120290140c22c3436d8003600c001b06c18001200700300e19e004920001164801020b0024202c9022321046110600000000000089200002248001228008920122828600e098aaa0001e00000000005b96e0820842100000000000008944b0002
    let e8 : ℕ := 0x1ffff8000007fffff80000000000000000001fffffe00000000000000000007ffffffffffffffffffe000000001ff03f0000000001f8000000000fffffffffe000000000000001fffffe000000000000000001fffffe000000000000000001fffffffffffffffffe00000000000000000007e000000001f8000000007ffffffff800000000000003f000003ffffe07ffffc0fc0000000007ffffffe000001fffffff8000007fffff8000007e001f8007ff803803803fe00038103f400040007fff0070000003ffe00000e0000700003ffff00000003801c00ffc00000380000001c0000000fffffffc0000000000000000000007e000001f8000007fffff8000000000000000000000103800381c0fc00000000001f80000004081f80000000002000
    let e9 : ℕ := 0x1ffffffffff80000000000000000000000001fffffffffffffffffffffffff80000000000000000000000000001fffc00000000001fffffffffff0000000000000000001fffffe000000000000000000000001fffffffffffffffffffffffe000000000000000000000000000000000001f80000000001ffffffffff80000000000000000000001c77ffffc0000007ffffff0001fffffff80000000000001fffffffffffff80000000001f80001ffff80001c003ffc00001c011c780007fff80000070007ffc00000007000007ffffc00000000001c001fff00000001c00000001ffffffff0000000000000000000000000001f80000001fffffff800000000000000000000000000011c001c01ff000000000007e0000000080fe000000000004000
    let e10 : ℕ := 0x1fffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000001ffffffffffffffe000000000000000000000000000001fffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000001fffffffffffe000000000000000000000000000000001f87fffffffffff80000000001ffffffffffffffffffffe000000000000000000000001fffffe000000001fffc0000000e001e07ffff80000000007fff800000000007fffff80000000000000001fffe00000000001ffffffffe000000000000000000000000000000000001ffffffffe000000000000000000000000000000000001e0001ffe000000000001f8000000000ff00000000000008000
    let e11 : ℕ := 0x600041060105c70180106071c1fffc000184171c04180181c7fff00007065c71fffc0001ff1f9f9dc1c19f9dc203084191f00180420cf8008c07c007199f111819f1f0000000061e00000061e01fe0001e00061e00000061fe0001e01e01861fe0001fe1fe1fe1e01e01e01fe1fe1fe00100460060004018011800180199fe04460019fe07f80ad81e053c0beb2f815f65afee06061806061e71d8071d981871e7601c6771c67ff9dde0141585059567d611411122b4b01144a801c10381706e2d011808c22618618000604018023036c023667084402808a8055e00010180000400c0008093e0000c0009f001f001ff00000100478004011e0000180044780018006001ffe000000484108442200101f800000080210e00081001000f800000200
    let e12 : ℕ := 0x1a2c450b30460bfab4ebd36ed45cbc85c0404903205094130aa43f1a819490a53c932612032a0cdec5a8d780104163980272ce1882503260a0158a11815853a972125014065014070db5c36d6343414ef400000108d101341806000c1908106d00a3440008b0ef4c19cba8b19f3422082948112c5e0210040022040500042614fc897e202099cdf60d42d6f6eec1402c99fef20e30b889af0ae77f1eb4145000717460702d586beee92576a0498452744d0c501213a2050c602f610034b082a30432022842488aa016d060022090404a241c540512428220888aa02405420c00100420020040810408d0051a44010d1a06082000048008040384020980802420050154224855506048240004514004004da200008404810002080020021260008
    let e13 : ℕ := 0x18004114042b0d00c01142c3460a3571e610ac341018050b1308dc758a9ab2c4b03c5ddf8f5f5fa2c2a75fb6040c210653804141103982240a4c050e66ae48146af2e00000001415800001416401599815801415800001401659816416451401659959f59f59e15816419559f65f95e004021040110100110808400506651f920210691fc47e5b801b28357769836bbd35f7e0141450111358f6500f661428f5d8a039d8e39ffd777e00a0a62826a9fae08a084856a7008a258001680548b5d1a804502289505511000051004410a2d3012998e424018085402a1e0001008800040104008491418011004882c80ac00ad6c004010170100405c00001811017000180061570181860242104241200100007e0000200841240204004001003c00020
    let e14 : ℕ := 0x600067e0006060007ffe0007ffe00000000001fe01fe00001fffffffff8007f8000000001ffffe001fe001ffe080830fe1e0000008400ffff00080007fe001e001ffe01f8000000000000007fffe00000000007e001f8007ffffffe000001f80000001ffe000001ffe000001fffffe0010000f8000000843ffe00004001e0000780001ffff8000ce81ffe0003f03ffe6036cbfa07ffe000001f800007fe1fe07e007e1ff87e00787fe1f8001e0667e6066701821e0318e10188c83a0003fc00788e0e000f0038007e000380001fe000380e03f80021800f00c38780000e00000007f8000000e0000380000ffffe00000000010000f800084200005e0000780001ffff80000000000008218021800c387800000040003e00001001041f00000000800
    ![![0, e7, e1, e12, e2, e13], ![e7, 0, e4, e5, e0, e11], ![e1, e4, 0, e3, e14, e6], ![e12, e5, e3, 0, e8, e9], ![e2, e0, e14, e8, 0, e10], ![e13, e11, e6, e9, e10, 0]]
  let K : C → ℕ := ![0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1ffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
  fun j i k => if i = k then K j else G i k % 2 ^ L2b_aux13 j

-- The nine contiguous parts are relabelled separately. Every stage
-- uses whole parts, with a constant permission for loops in each.
def L2b_aux15 : Fin 9 → ℕ := ![0,121,561,856,901,1241,1421,1781,1961]
def L2b_aux16 : Fin 9 → ℕ := ![121,440,295,45,340,180,360,180,360]
def L2b_aux17 (j : C) (t : Fin 9) (x y : C) : ℕ :=
  (L2b_aux14 j x y / 2^L2b_aux15 t) % 2^L2b_aux16 t
def L2b_aux18 := L2b_aux17 0

theorem L2b_aux19 (r : ℕ) (hr : r < 2321) :
    ∃ t : Fin 9, L2b_aux15 t ≤ r ∧ r < L2b_aux15 t + L2b_aux16 t := by
  by_cases h0 : r < 121
  · exact ⟨0, (by omega : 0 ≤ r), h0⟩
  by_cases h1 : r < 561
  · exact ⟨1, (by omega : 121 ≤ r), h1⟩
  by_cases h2 : r < 856
  · exact ⟨2, (by omega : 561 ≤ r), h2⟩
  by_cases h3 : r < 901
  · exact ⟨3, (by omega : 856 ≤ r), h3⟩
  by_cases h4 : r < 1241
  · exact ⟨4, (by omega : 901 ≤ r), h4⟩
  by_cases h5 : r < 1421
  · exact ⟨5, (by omega : 1241 ≤ r), h5⟩
  by_cases h6 : r < 1781
  · exact ⟨6, (by omega : 1421 ≤ r), h6⟩
  by_cases h7 : r < 1961
  · exact ⟨7, (by omega : 1781 ≤ r), h7⟩
  exact ⟨8, (by omega : 1961 ≤ r), hr⟩

theorem L2b_aux20 : ∀ (j : C) (t : Fin 9), L2b_aux15 t < L2b_aux13 j →
    L2b_aux15 t + L2b_aux16 t ≤ L2b_aux13 j ∧
    (∀ x y, x ≠ y → L2b_aux17 j t x y = L2b_aux18 t x y) ∧
    ((∀ x, L2b_aux17 j t x x = 0) ∨
      (∀ x, L2b_aux17 j t x x = 2^L2b_aux16 t - 1)) := by decide +kernel

theorem L2b_aux21 (j : C) (t : Fin 9) (x y : C) (r : ℕ) (hr : r < L2b_aux16 t) :
    (L2b_aux14 j x y).testBit (r + L2b_aux15 t) = (L2b_aux17 j t x y).testBit r := by
  rw [L2b_aux17, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
    Nat.testBit_div_two_pow]

def L2b_aux22 (j : Fin 9) (i k : C) : ℕ :=
  let n := L2b_aux16 j
  let m := n * (n+1)
  let u := 2^m - 1
  let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
  let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let q := Equiv.swap i k
  let w0 := u &&& ((u / (2^(n+1)-1)) * (2^n-1)) &&&
    al (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))
  let w1 := w0 ||| (w0 >>> (n * 1))
  let w2 := w1 ||| (w1 >>> (n * 2))
  let w3 := w2 ||| (w2 >>> (n * 4))
  let w4 := w3 ||| (w3 >>> (n * 8))
  let w5 := w4 ||| (w4 >>> (n * 16))
  let w6 := w5 ||| (w5 >>> (n * 32))
  let w7 := w6 ||| (w6 >>> (n * 64))
  let w8 := w7 ||| (w7 >>> (n * 128))
  let w9 := w8 ||| (w8 >>> (n * 256))
  let w10 := w9 ||| (w9 >>> (n * 512))
  let w11 := w10 ||| (w10 >>> (n * 1024))
  let w12 := w11 ||| (w11 >>> (n * 2048))
  w12 % 2^n

def L2b_aux23 (j : Fin 9) : Bool :=
  let n := L2b_aux16 j
  let m := n * (n+1)
  let u := 2^m - 1
  let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
  let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
  decide (0 < n ∧ (∀ x y, B x y % 2^n = L2b_aux18 j x y ∧ B x y / 2^n = B x y % 2^(m-n) ∧
    D x y % 2^(n+1) = L2b_aux18 j x y ∧ D x y / 2^(n+1) = D x y % 2^(m-(n+1))))


theorem L2b_aux24 {P : C → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ x, P x := by
  intro x
  fin_cases x <;> assumption

theorem L2b_aux25 {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) :
    ∀ x, P x := by
  intro x
  fin_cases x <;> assumption

def L2b_aux26 : PLift (L2b_aux23 0 = true) := ⟨by decide +kernel⟩
def L2b_aux27 : PLift (∀ k : C, 0 < k → L2b_aux22 0 0 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux28 : PLift (∀ k : C, 1 < k → L2b_aux22 0 1 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux29 : PLift (∀ k : C, 2 < k → L2b_aux22 0 2 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux30 : PLift (∀ k : C, 3 < k → L2b_aux22 0 3 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux31 : PLift (∀ k : C, 4 < k → L2b_aux22 0 4 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux32 : PLift (∀ k : C, 5 < k → L2b_aux22 0 5 k = 2^L2b_aux16 0-1) := ⟨by decide +kernel⟩
def L2b_aux33 : PLift (L2b_aux23 1 = true) := ⟨by decide +kernel⟩
def L2b_aux34 : PLift (∀ k : C, 0 < k → L2b_aux22 1 0 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux35 : PLift (∀ k : C, 1 < k → L2b_aux22 1 1 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux36 : PLift (∀ k : C, 2 < k → L2b_aux22 1 2 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux37 : PLift (∀ k : C, 3 < k → L2b_aux22 1 3 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux38 : PLift (∀ k : C, 4 < k → L2b_aux22 1 4 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux39 : PLift (∀ k : C, 5 < k → L2b_aux22 1 5 k = 2^L2b_aux16 1-1) := ⟨by decide +kernel⟩
def L2b_aux40 : PLift (L2b_aux23 2 = true) := ⟨by decide +kernel⟩
def L2b_aux41 : PLift (∀ k : C, 0 < k → L2b_aux22 2 0 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux42 : PLift (∀ k : C, 1 < k → L2b_aux22 2 1 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux43 : PLift (∀ k : C, 2 < k → L2b_aux22 2 2 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux44 : PLift (∀ k : C, 3 < k → L2b_aux22 2 3 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux45 : PLift (∀ k : C, 4 < k → L2b_aux22 2 4 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux46 : PLift (∀ k : C, 5 < k → L2b_aux22 2 5 k = 2^L2b_aux16 2-1) := ⟨by decide +kernel⟩
def L2b_aux47 : PLift (L2b_aux23 3 = true) := ⟨by decide +kernel⟩
def L2b_aux48 : PLift (∀ k : C, 0 < k → L2b_aux22 3 0 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux49 : PLift (∀ k : C, 1 < k → L2b_aux22 3 1 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux50 : PLift (∀ k : C, 2 < k → L2b_aux22 3 2 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux51 : PLift (∀ k : C, 3 < k → L2b_aux22 3 3 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux52 : PLift (∀ k : C, 4 < k → L2b_aux22 3 4 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux53 : PLift (∀ k : C, 5 < k → L2b_aux22 3 5 k = 2^L2b_aux16 3-1) := ⟨by decide +kernel⟩
def L2b_aux54 : PLift (L2b_aux23 4 = true) := ⟨by decide +kernel⟩
def L2b_aux55 : PLift (∀ k : C, 0 < k → L2b_aux22 4 0 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux56 : PLift (∀ k : C, 1 < k → L2b_aux22 4 1 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux57 : PLift (∀ k : C, 2 < k → L2b_aux22 4 2 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux58 : PLift (∀ k : C, 3 < k → L2b_aux22 4 3 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux59 : PLift (∀ k : C, 4 < k → L2b_aux22 4 4 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux60 : PLift (∀ k : C, 5 < k → L2b_aux22 4 5 k = 2^L2b_aux16 4-1) := ⟨by decide +kernel⟩
def L2b_aux61 : PLift (L2b_aux23 5 = true) := ⟨by decide +kernel⟩
def L2b_aux62 : PLift (∀ k : C, 0 < k → L2b_aux22 5 0 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux63 : PLift (∀ k : C, 1 < k → L2b_aux22 5 1 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux64 : PLift (∀ k : C, 2 < k → L2b_aux22 5 2 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux65 : PLift (∀ k : C, 3 < k → L2b_aux22 5 3 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux66 : PLift (∀ k : C, 4 < k → L2b_aux22 5 4 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux67 : PLift (∀ k : C, 5 < k → L2b_aux22 5 5 k = 2^L2b_aux16 5-1) := ⟨by decide +kernel⟩
def L2b_aux68 : PLift (L2b_aux23 6 = true) := ⟨by decide +kernel⟩
def L2b_aux69 : PLift (∀ k : C, 0 < k → L2b_aux22 6 0 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux70 : PLift (∀ k : C, 1 < k → L2b_aux22 6 1 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux71 : PLift (∀ k : C, 2 < k → L2b_aux22 6 2 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux72 : PLift (∀ k : C, 3 < k → L2b_aux22 6 3 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux73 : PLift (∀ k : C, 4 < k → L2b_aux22 6 4 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux74 : PLift (∀ k : C, 5 < k → L2b_aux22 6 5 k = 2^L2b_aux16 6-1) := ⟨by decide +kernel⟩
def L2b_aux75 : PLift (L2b_aux23 7 = true) := ⟨by decide +kernel⟩
def L2b_aux76 : PLift (∀ k : C, 0 < k → L2b_aux22 7 0 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux77 : PLift (∀ k : C, 1 < k → L2b_aux22 7 1 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux78 : PLift (∀ k : C, 2 < k → L2b_aux22 7 2 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux79 : PLift (∀ k : C, 3 < k → L2b_aux22 7 3 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux80 : PLift (∀ k : C, 4 < k → L2b_aux22 7 4 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux81 : PLift (∀ k : C, 5 < k → L2b_aux22 7 5 k = 2^L2b_aux16 7-1) := ⟨by decide +kernel⟩
def L2b_aux82 : PLift (L2b_aux23 8 = true) := ⟨by decide +kernel⟩
def L2b_aux83 : PLift (∀ k : C, 0 < k → L2b_aux22 8 0 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux84 : PLift (∀ k : C, 1 < k → L2b_aux22 8 1 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux85 : PLift (∀ k : C, 2 < k → L2b_aux22 8 2 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux86 : PLift (∀ k : C, 3 < k → L2b_aux22 8 3 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux87 : PLift (∀ k : C, 4 < k → L2b_aux22 8 4 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩
def L2b_aux88 : PLift (∀ k : C, 5 < k → L2b_aux22 8 5 k = 2^L2b_aux16 8-1) := ⟨by decide +kernel⟩

theorem L2b_aux89 : ∀ (j : Fin 9) (i k : C), i < k → L2b_aux22 j i k = 2^L2b_aux16 j-1 := by
  apply L2b_aux25 <;> apply L2b_aux24
  · exact L2b_aux27.down
  · exact L2b_aux28.down
  · exact L2b_aux29.down
  · exact L2b_aux30.down
  · exact L2b_aux31.down
  · exact L2b_aux32.down
  · exact L2b_aux34.down
  · exact L2b_aux35.down
  · exact L2b_aux36.down
  · exact L2b_aux37.down
  · exact L2b_aux38.down
  · exact L2b_aux39.down
  · exact L2b_aux41.down
  · exact L2b_aux42.down
  · exact L2b_aux43.down
  · exact L2b_aux44.down
  · exact L2b_aux45.down
  · exact L2b_aux46.down
  · exact L2b_aux48.down
  · exact L2b_aux49.down
  · exact L2b_aux50.down
  · exact L2b_aux51.down
  · exact L2b_aux52.down
  · exact L2b_aux53.down
  · exact L2b_aux55.down
  · exact L2b_aux56.down
  · exact L2b_aux57.down
  · exact L2b_aux58.down
  · exact L2b_aux59.down
  · exact L2b_aux60.down
  · exact L2b_aux62.down
  · exact L2b_aux63.down
  · exact L2b_aux64.down
  · exact L2b_aux65.down
  · exact L2b_aux66.down
  · exact L2b_aux67.down
  · exact L2b_aux69.down
  · exact L2b_aux70.down
  · exact L2b_aux71.down
  · exact L2b_aux72.down
  · exact L2b_aux73.down
  · exact L2b_aux74.down
  · exact L2b_aux76.down
  · exact L2b_aux77.down
  · exact L2b_aux78.down
  · exact L2b_aux79.down
  · exact L2b_aux80.down
  · exact L2b_aux81.down
  · exact L2b_aux83.down
  · exact L2b_aux84.down
  · exact L2b_aux85.down
  · exact L2b_aux86.down
  · exact L2b_aux87.down
  · exact L2b_aux88.down

theorem L2b_aux90 (t : Fin 9) (v w : C) (hvw : v < w) (a : ℕ) (ha : a < L2b_aux16 t) :
    ∃ b, b < L2b_aux16 t ∧ ∀ x y, (L2b_aux18 t (Equiv.swap v w x) (Equiv.swap v w y)).testBit b =
      (L2b_aux18 t x y).testBit a := by
  have good : ∀ j : Fin 9,
      let n := L2b_aux16 j
      let m := n * (n+1)
      let u := 2^m - 1
      let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
      let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
      let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
      (0 < n ∧ (∀ x y, B x y % 2^n = L2b_aux18 j x y ∧ B x y / 2^n = B x y % 2^(m-n) ∧
        D x y % 2^(n+1) = L2b_aux18 j x y ∧ D x y / 2^(n+1) = D x y % 2^(m-(n+1)))) ∧
      ∀ i k : C, i < k →
      L2b_aux22 j i k = 2^n-1 := by
    intro j
    refine ⟨?_, ?_⟩
    · suffices hh : L2b_aux23 j = true from of_decide_eq_true hh
      revert j
      apply L2b_aux25
      · exact L2b_aux26.down
      · exact L2b_aux33.down
      · exact L2b_aux40.down
      · exact L2b_aux47.down
      · exact L2b_aux54.down
      · exact L2b_aux61.down
      · exact L2b_aux68.down
      · exact L2b_aux75.down
      · exact L2b_aux82.down
    exact L2b_aux89 j
  have localSwap (j : Fin 9) (i k : C) (hik : i < k) (r : ℕ) (hr : r < L2b_aux16 j) :
      ∃ s, s < L2b_aux16 j ∧ ∀ x y, (L2b_aux18 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit s =
        (L2b_aux18 j x y).testBit r := by
    let n := L2b_aux16 j
    let m := n * (n+1)
    let u := 2^m - 1
    let B (x y : C) := L2b_aux18 j x y * (u / (2^n - 1))
    let D (x y : C) := L2b_aux18 j x y * (u / (2^(n+1) - 1))
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let q := Equiv.swap i k
    let w0 := u &&& ((u / (2^(n+1)-1)) * (2^n-1)) &&&
        al (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))
    obtain ⟨z,hzr,hz⟩ := L2b_aux12 w0 n ((good j).2 i k hik) r hr
    unfold w0 at hz
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at hz
    obtain ⟨⟨hu,hd⟩,hw⟩ := hz
    have hmz : z < m := by simpa [u, Nat.testBit_two_pow_sub_one] using hu
    have hn : 0 < n := (good j).1.1
    have hm : n+1 ≤ m := by unfold m; rw [Nat.mul_succ]; nlinarith
    have hs : z % (n+1) < n := by
      have h00 : (u / (2^(n+1)-1)) * (2^n-1) % 2^(n+1) = 2^n-1 ∧
          (u / (2^(n+1)-1)) * (2^n-1) / 2^(n+1) =
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(m-(n+1)) := by
        have facts : ∀ j : Fin 9, let n := L2b_aux16 j; let m := n * (n+1); let u := 2^m-1
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(n+1) = 2^n-1 ∧
          (u / (2^(n+1)-1)) * (2^n-1) / 2^(n+1) =
          (u / (2^(n+1)-1)) * (2^n-1) % 2^(m-(n+1)) := by decide +kernel
        exact facts j
      rw [L2a_aux7 (by omega : 0 < n+1) hm h00.1 h00.2 z hmz,
        Nat.testBit_two_pow_sub_one] at hd
      exact of_decide_eq_true hd
    refine ⟨_,hs,?_⟩
    have all6 (f : C → ℕ) : (al f).testBit z = true ↔ ∀ v, (f v).testBit z = true :=
      L2a_aux9 f z
    intro x y
    have hw₁ := (all6 (fun x => al fun y => u ^^^ (B x y ^^^ D (q x) (q y)))).mp hw x
    have hw := (all6 (fun y => u ^^^ (B x y ^^^ D (q x) (q y)))).mp hw₁ y
    have h1 := (good j).1.2 x y
    have h2 := (good j).1.2 (q x) (q y)
    rw [Nat.testBit_xor, hu, Nat.testBit_xor, Bool.true_xor,
      L2a_aux7 (B := B x y) hn (show n ≤ m by omega) h1.1 h1.2.1 z hmz, hzr,
      L2a_aux7 (B := D (q x) (q y)) (by omega : 0 < n+1) hm h2.2.2.1 h2.2.2.2 z hmz] at hw
    change (L2b_aux18 j (q x) (q y)).testBit (z % (n+1)) = (L2b_aux18 j x y).testBit r
    revert hw
    generalize (L2b_aux18 j x y).testBit r = b
    generalize (L2b_aux18 j (q x) (q y)).testBit (z % (n+1)) = c
    cases b <;> cases c <;> decide
  exact localSwap t v w hvw a ha

theorem L2b_aux91 (j i k : C) (hik : i < k) (r : ℕ) (hr : r < L2b_aux13 j) :
    ∃ s, s < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit s =
      (L2b_aux14 j x y).testBit r := by
  have mx : ∀ q, L2b_aux13 q ≤ 2321 := by decide
  obtain ⟨t,lo,hi⟩ := L2b_aux19 r (lt_of_lt_of_le hr (mx _))
  obtain ⟨hs,hrw,hd⟩ := L2b_aux20 j t (lt_of_le_of_lt lo hr)
  let a := r - L2b_aux15 t
  have ha : a < L2b_aux16 t := by unfold a; omega
  obtain ⟨b,hb,he⟩ := L2b_aux90 t i k hik a ha
  refine ⟨b + L2b_aux15 t, by omega, ?_⟩
  intro x y
  rw [show r = a + L2b_aux15 t from (Nat.sub_add_cancel lo).symm,
    L2b_aux21 _ _ _ _ _ hb, L2b_aux21 _ _ _ _ _ ha]
  by_cases hne : x = y
  · subst y
    rcases hd with hd | hd
    · rw [hd, hd, Nat.zero_testBit, Nat.zero_testBit]
    rw [hd, hd, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true ha, decide_eq_true hb]
  rw [hrw _ _ ((Equiv.swap i k).injective.ne hne), hrw _ _ hne]
  exact he x y

theorem L2b_aux92 :
  ∀ (j : C) {Q : PairTable} (p : Perm), Candidate j.val Q → ∃ r, r < L2b_aux13 j ∧
    (∀ x y, x ≠ y → ((L2b_aux14 j x y).testBit r = true ↔ Edge Q (p x) (p y))) ∧
    (∀ x, 0 < Q (p x) (p x) → (L2b_aux14 j x x).testBit r = true) := by
  let codes (j : C) := ([0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060] : List ℕ) ++
    (if j.val < 1 then [760] else []) ++ (if j.val < 2 then [662] else []) ++
    (if j.val < 3 then [692] else []) ++ (if j.val < 4 then [657] else [])
  let may (j : C) (a : ℕ) := decide (a ∉ ([1880,1884,2012,4060] : List ℕ) ∧ (a = 920 → j.val < 5))
  have changeLabels (j : C) (p : Perm) (r : ℕ) (hr : r < L2b_aux13 j) :
      ∃ s, s < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (p x) (p y)).testBit s = (L2b_aux14 j x y).testBit r := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact ⟨r,hr,fun _ _ => rfl⟩
    | swap_mul f i k ne ih =>
      obtain ⟨b,hb,eq⟩ := ih
      have tr : ∃ c, c < L2b_aux13 j ∧ ∀ x y, (L2b_aux14 j (Equiv.swap i k x) (Equiv.swap i k y)).testBit c =
          (L2b_aux14 j x y).testBit b := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact L2b_aux91 j _ _ h _ hb
        rw [Equiv.swap_comm]; exact L2b_aux91 j _ _ h _ hb
      obtain ⟨c,hc,eq'⟩ := tr
      exact ⟨c,hc,fun x y => (eq' (f x) (f y)).trans (eq x y)⟩
  have complete : ∀ j : C, ∀ a ∈ codes j,
      let full := 2^L2b_aux13 j - 1
      let pick (b : ℕ) (x y : C) :=
        if a.testBit b then L2b_aux14 j x y else full ^^^ L2b_aux14 j x y
      (full &&& (if may j a then L2b_aux14 j 0 0 else full) &&&
        pick 0 0 1 &&&
        pick 1 0 2 &&&
        pick 2 0 3 &&&
        pick 3 0 4 &&&
        pick 4 0 5 &&&
        pick 5 1 2 &&&
        pick 6 1 3 &&&
        pick 7 1 4 &&&
        pick 8 1 5 &&&
        pick 9 2 3 &&&
        pick 10 2 4 &&&
        pick 11 2 5 &&&
        pick 12 3 4 &&&
        pick 13 3 5 &&&
        pick 14 4 5) ≠ 0 := by
    decide +kernel
  have sy : ∀ j x y, L2b_aux14 j x y = L2b_aux14 j y x := by decide +kernel
  intro j Q p hp
  have cod : ∃ a ∈ codes j, Shape Q a ∧ (may j a = false → NoLoops Q) := by
    rcases hp.2 with ⟨a,ha,hs⟩ | ⟨hs,-⟩ | ⟨hs,hn⟩ | ⟨⟨a,ha,hs⟩,hn⟩ |
      ⟨hj,hs⟩ | ⟨hj,hs⟩ | ⟨hj,hs⟩ | ⟨hj,hs⟩
    · have hh : ∀ j : C, ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
          a ∈ codes j ∧ may j a = true := by decide +kernel
      exact ⟨a,(hh j a ha).1,hs,by simp [(hh j a ha).2]⟩
    · exact ⟨656, by simp [codes],hs,by simp [may]⟩
    · refine ⟨920, by simp [codes],hs,fun e => hn ?_⟩
      by_contra! h
      simp [may,h] at e
    · have hh : ∀ j : C, ∀ a ∈ ([1880,1884,2012,4060] : List ℕ), a ∈ codes j := by
        decide +kernel
      exact ⟨a,hh j a ha,hs,fun _ => hn⟩
    · exact ⟨760,by simp [codes]; omega,hs,by simp [may]⟩
    · exact ⟨662,by simp [codes]; omega,hs,by simp [may]⟩
    · exact ⟨692,by simp [codes,hj],hs,by simp [may]⟩
    · exact ⟨657,by simp [codes,hj],hs,by simp [may]⟩
  obtain ⟨a,ha,⟨q,hq⟩,hn⟩ := cod
  let g := q.trans p.symm
  have hh := complete j a ha
  obtain ⟨r,hr⟩ := L2b_aux6 hh
  let full := 2^L2b_aux13 j - 1
  let pick (b : ℕ) (x y : C) :=
    if a.testBit b then L2b_aux14 j x y else full ^^^ L2b_aux14 j x y
  simp only [Nat.testBit_and, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hd⟩,e01⟩,e02⟩,e03⟩,e04⟩,e05⟩,e12⟩,e13⟩,e14⟩,e15⟩,e23⟩,e24⟩,e25⟩,e34⟩,e35⟩,e45⟩ := hr
  have chosen : ∀ i k : C, i < k →
      (pick (bitIndex i k) i k).testBit r = true := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | (exfalso; revert hik; decide) | assumption
  have corr (i k : C) (hik : i < k) :
      (L2b_aux14 j i k).testBit r = true ↔ Edge Q (q i) (q k) := by
    rw [hq i k hik]
    have sel := chosen i k hik
    unfold pick at sel
    split at sel
    · rename_i h; exact iff_of_true sel h
    · rename_i h
      rw [Nat.testBit_xor, hu, Bool.true_xor] at sel
      simp [h, show (L2b_aux14 j i k).testBit r = false by simpa using sel]
  obtain ⟨s,hs,ht⟩ := changeLabels j g r (by simpa [Nat.testBit_two_pow_sub_one] using hu)
  refine ⟨s,hs,?_,?_⟩
  · intro x y hne
    obtain ⟨i,rfl⟩ := g.surjective x
    obtain ⟨k,rfl⟩ := g.surjective y
    have pg (u : C) : p (g u) = q u := p.apply_symm_apply _
    rw [pg,pg,ht]
    rcases lt_or_gt_of_ne (show i ≠ k by intro h; exact hne (congrArg g h)) with he|he
    · exact corr i k he
    rw [sy, corr k i he]
    exact ⟨L2a_aux3,L2a_aux3⟩
  intro x hx
  obtain ⟨v,rfl⟩ := g.surjective x
  rw [ht]
  cases h : may j a with
  | false => rw [hn h] at hx; exact (lt_irrefl _ hx).elim
  | true =>
    rw [if_pos h] at hd
    simpa only [L2b_aux14, if_pos rfl] using hd

theorem L2b_aux93 {P : PairTable} (hp : Doubly P) {U : Cube} (hq : Doubly (xz U))
    (p : Perm) (comp : Compatible P (xz U) (yz U))
    (req u z : ℕ) (hu : u.testBit z = true)
    (hr : ∀ x : C, req.testBit x.val = true → 0 < P (p x) (p x))
    (A : C → C → Bool) (B D : C → C → ℕ)
    (ea : ∀ x y, x ≠ y → (A x y = true ↔ Edge P (p x) (p y)))
    (eb : ∀ x y, x ≠ y → ((B x y).testBit z = true ↔ Edge (xz U) (p x) (p y)))
    (ed : ∀ x y, x ≠ y → ((D x y).testBit z = true ↔ Edge (yz U) (p x) (p y)))
    (xy' xz' yz' : C → C → ℕ)
    (uP : ∀ x y, 0 < P (p x) (p y) → (xy' x y).testBit z = true)
    (uB : ∀ x y, 0 < xz U (p x) (p y) → (xz' x y).testBit z = true)
    (uD : ∀ x y, 0 < yz U (p x) (p y) → (yz' x y).testBit z = true) :
    let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
    let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
    let no (v : ℕ) := u ^^^ v
    let ok := al fun x => al fun y =>
      (if x = y then (if req.testBit x.val then xy' x x else u)
       else if x < y then
         (if A x y then xy' x y ||| xy' y x else u) &&&
         (no (B x y) ||| xz' x y ||| xz' y x) &&&
         (no (D x y) ||| yz' x y ||| yz' y x)
       else u) &&&
      (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
    let ban := ex fun x => ex fun y =>
      if x < y && A x y then ex fun r => ex fun s =>
        if r < s && x != r && x != s && y != r && y != s then
          B r s &&& (ex fun v => ex fun w =>
            if v < w && x != v && x != w && y != v && y != w &&
              r != v && r != w && s != v && s != w then D v w else 0)
        else 0
      else 0
    let valid := ok &&& no ban
    valid.testBit z = true := by
  intro ex al no ok ban valid
  have orDir {Q : PairTable} (M : C → C → ℕ)
      (hh : ∀ x y, 0 < Q (p x) (p y) → (M x y).testBit z = true)
      (x y : C) (hxy : Edge Q (p x) (p y)) : (M x y ||| M y x).testBit z = true := by
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact (L2a_aux4 hxy).imp (hh x y) (hh y x)
  have neg (v : ℕ) : (no v).testBit z = true ↔ ¬ v.testBit z = true := by
    unfold no; rw [Nat.testBit_xor,hu,Bool.true_xor]; simp
  have all6 (f : C → ℕ) : (al f).testBit z = true ↔ ∀ i, (f i).testBit z = true :=
    L2a_aux9 f z
  have any6 (f : C → ℕ) : (ex f).testBit z = true ↔ ∃ i, (f i).testBit z = true :=
    L2a_aux8 f z
  have or_assoc_bit (x y w : ℕ) : (x ||| y ||| w).testBit z = true ↔
      x.testBit z = true ∨ (y ||| w).testBit z = true := by
    simp [Nat.testBit_or,or_assoc]
  let op (x y : C) :=
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  have hok : ok.testBit z = true := by
    apply (all6 (fun x => al (op x))).mpr; intro x
    apply (all6 (op x)).mpr; intro y
    unfold op
    rw [Nat.testBit_and, Bool.and_eq_true]
    constructor
    · by_cases hxy : x = y
      · rw [if_pos hxy]
        split
        · exact uP x x (hr x ‹_›)
        exact hu
      rw [if_neg hxy]
      split
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · split
          · exact orDir xy' uP x y ((ea x y hxy).mp ‹_›)
          exact hu
        · rw [or_assoc_bit]
          by_cases e : (B x y).testBit z = true
          · exact Or.inr (orDir xz' uB x y ((eb x y hxy).mp e))
          exact Or.inl ((neg _).mpr e)
        · rw [or_assoc_bit]
          by_cases e : (D x y).testBit z = true
          · exact Or.inr (orDir yz' uD x y ((ed x y hxy).mp e))
          exact Or.inl ((neg _).mpr e)
      exact hu
    split
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨⟨?_,?_⟩,?_⟩
      · exact L2b_aux10 _ (hp.1 (p x)) (by rw [hp.2.1]; norm_num) p z (xy' x) (uP x)
      · exact L2b_aux10 (fun i => P i (p x)) (fun i => hp.1 i (p x))
          (by rw [hp.2.2]; norm_num) p z (fun v => xy' v x) (fun v => uP v x)
      exact L2b_aux10 (fun i => xz U i (p x)) (fun i => hq.1 i (p x))
        (by rw [hq.2.2]; norm_num) p z (fun v => xz' v x) (fun v => uB v x)
    exact hu
  let last (x y r s v w : C) :=
    if v < w && x != v && x != w && y != v && y != w &&
      r != v && r != w && s != v && s != w then D v w else 0
  let mid (x y r s : C) :=
    if r < s && x != r && x != s && y != r && y != s then
      B r s &&& (ex fun v => ex (last x y r s v))
    else 0
  let fstPair (x y : C) :=
    if x < y && A x y then ex fun r => ex (mid x y r)
    else 0
  have hban : (no ban).testBit z = true := by
    apply (neg ban).mpr
    intro bad'
    obtain ⟨x,hx⟩ := (any6 (fun x => ex (fstPair x))).mp bad'
    obtain ⟨y,hy⟩ := (any6 (fstPair x)).mp hx
    unfold fstPair at hy
    split at hy
    case isFalse => simp at hy
    rename_i ea'
    obtain ⟨r',hr'⟩ := (any6 (fun r => ex (mid x y r))).mp hy
    obtain ⟨s',hs'⟩ := (any6 (mid x y r')).mp hr'
    unfold mid at hs'
    split at hs'
    case isFalse => simp at hs'
    rename_i eb'
    rw [Nat.testBit_and, Bool.and_eq_true] at hs'
    obtain ⟨hbb,hv⟩ := hs'
    obtain ⟨v,hv⟩ := (any6 (fun v => ex (last x y r' s' v))).mp hv
    obtain ⟨w,hw⟩ := (any6 (last x y r' s' v)).mp hv
    unfold last at hw
    split at hw
    case isFalse => simp at hw
    rename_i ed'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ea' eb' ed'
    obtain ⟨h1,hax⟩ := ea'
    obtain ⟨⟨⟨⟨h2,hxr⟩,hxs⟩,hyr⟩,hys⟩ := eb'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3,hxv⟩,hxw⟩,hyv⟩,hyw⟩,hrv⟩,hrw⟩,hsv⟩,hsw⟩ := ed'
    have inj := L2a_aux10 h1 h2 h3 hxr hxs hyr hys hxv hxw hyv hyw hrv hrw hsv hsw
    exact comp ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p,
      (ea x y h1.ne).mp hax, (eb r' s' h2.ne).mp hbb, (ed v w h3.ne).mp hw⟩
  unfold valid
  rw [Nat.testBit_and, hok, hban]; rfl

-- Only the first pool index is sliced. A strip has k rows and n columns.
-- Since n is one modulo k, each row and column meet in a bit of the strip.
theorem L2b_aux94 {n k i j : ℕ} (hk : 0 < k) (he : n % k = 1) (hi : i < k) (hj : j < n) :
    ∃ z, z < n * k ∧ z % k = i ∧ z % n = j := by
  let t := (i + k - j % k) % k
  have lt : t < k := Nat.mod_lt _ hk
  refine ⟨j + n * t, ?_, ?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]⟩
  · have h := Nat.mul_le_mul_left n (show t + 1 ≤ k by omega)
    rw [Nat.mul_succ] at h
    omega
  have heq : j % k + (i + k - j % k) = i + k := by
    have := Nat.mod_lt j hk
    omega
  rw [Nat.add_mod, Nat.mul_mod, he, one_mul, Nat.mod_eq_of_lt lt]
  unfold t
  rw [Nat.mod_mod, Nat.add_mod_mod, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

-- Strip widths, with n congruent to one modulo the width at every stage.
def L2b_aux95 : C → ℕ := ![116,196,178,284,248,248]
def L2b_aux96 : C → ℕ := ![21,11,11,6,6,6]

def L2b_aux97 (j : C) (a allow req : ℕ) (bad : (C → C → C → ℕ) → ℕ) (b : ℕ) : Bool :=
  let n := L2b_aux13 j
  let k := L2b_aux95 j
  let m := n * k
  let u := 2^m - 1
  let F (x y : C) := (L2b_aux14 j x y / 2^(k * b)) % 2^k
  let B (x y : C) := F x y * (u / (2^k - 1))
  let D (x y : C) := L2b_aux14 j x y * (u / (2^n - 1))
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let no (v : ℕ) := u ^^^ v
  let A (x y : C) := if x = y then allow.testBit x.val else
    a.testBit (bitIndex (min x y) (max x y))
  let T (x y z : C) := if A x y then B x z &&& D y z else 0
  let cut (M : C → C → ℕ) (x y : C) :=
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    (al fun r => if r = x then u else row r y) &&&
    (al fun v => if v = y then u else col x v)
  let t (x y z : C) :=
    T x y z &&& cut (fun r v => ex (T r v)) x y &&&
      cut (fun r v => ex fun w => T r w v) x z &&&
      cut (fun r v => ex fun w => T w r v) y z
  let xy' (x y : C) := ex (t x y)
  let xz' (x z : C) := ex fun y => t x y z
  let yz' (y z : C) := ex fun x => t x y z
  let ok := al fun x => al fun y =>
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  let ban := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s then
        B r s &&& (ex fun v => ex fun w =>
          if v < w && x != v && x != w && y != v && y != w &&
            r != v && r != w && s != v && s != w then D v w else 0)
      else 0
    else 0
  let valid := ok &&& no ban
  decide ((∀ x y, B x y % 2^k = F x y ∧ B x y / 2^k = B x y % 2^(m-k) ∧
      D x y % 2^n = L2b_aux14 j x y ∧ D x y / 2^n = D x y % 2^(m-n)) ∧
    valid &&& bad t = 0)

set_option maxHeartbeats 400000 in
theorem L2b_aux98 (j : C) (a allow req : ℕ) (bad : (C → C → C → ℕ) → ℕ)
    (check : ∀ i : Fin (L2b_aux96 j), L2b_aux97 j a allow req bad i.val = true)
    {P : PairTable} {m' : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate j.val Q} P m') (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (ha : ∀ i : C, 0 < P (p i) (p i) → allow.testBit i.val = true)
    (hr : ∀ i : C, req.testBit i.val = true → 0 < P (p i) (p i))
    (l : Slot) (hl : 0 < m'.w l) :
    ∃ (t : C → C → C → ℕ) (b : ℕ), (bad t).testBit b = false ∧
      ∀ i k v, 0 < m'.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  obtain ⟨⟨nn, -, hq, hd, comp⟩, eq⟩ := h.2.2.1 l hl
  let U := m'.t l
  change Candidate j.val (xz U) at hq
  change Candidate j.val (yz U) at hd
  change xy U = P at eq
  change Compatible (xy U) (xz U) (yz U) at comp
  rw [eq] at comp
  obtain ⟨r,hrn,er,dr⟩ := L2b_aux92 j p hq
  obtain ⟨s,hsn,es,ds⟩ := L2b_aux92 j p hd
  have sizes : ∀ i, 0 < L2b_aux95 i ∧ L2b_aux13 i % L2b_aux95 i = 1 ∧
      L2b_aux13 i ≤ L2b_aux96 i * L2b_aux95 i := by decide +kernel
  let b := r / L2b_aux95 j
  let n := L2b_aux13 j
  let k := L2b_aux95 j
  let m := n * k
  let u := 2^m - 1
  let F (x y : C) := (L2b_aux14 j x y / 2^(k * b)) % 2^k
  let B (x y : C) := F x y * (u / (2^k - 1))
  let D (x y : C) := L2b_aux14 j x y * (u / (2^n - 1))
  let ex (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
  let al (f : C → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3 &&& f 4 &&& f 5
  let no (v : ℕ) := u ^^^ v
  let A (x y : C) := if x = y then allow.testBit x.val else
    a.testBit (bitIndex (min x y) (max x y))
  let T (x y z : C) := if A x y then B x z &&& D y z else 0
  let cut (M : C → C → ℕ) (x y : C) :=
    let row (r v : C) := ex fun w => if w = v then 0 else M r w
    let col (r v : C) := ex fun w => if w = r then 0 else M w v
    (al fun r => if r = x then u else row r y) &&&
    (al fun v => if v = y then u else col x v)
  let t (x y z : C) :=
    T x y z &&& cut (fun r v => ex (T r v)) x y &&&
      cut (fun r v => ex fun w => T r w v) x z &&&
      cut (fun r v => ex fun w => T w r v) y z
  let xy' (x y : C) := ex (t x y)
  let xz' (x z : C) := ex fun y => t x y z
  let yz' (y z : C) := ex fun x => t x y z
  let ok := al fun x => al fun y =>
    (if x = y then (if req.testBit x.val then xy' x x else u)
     else if x < y then
       (if A x y then xy' x y ||| xy' y x else u) &&&
       (no (B x y) ||| xz' x y ||| xz' y x) &&&
       (no (D x y) ||| yz' x y ||| yz' y x)
     else u) &&&
    (if x = y then (ex (xy' x) &&& ex (fun v => xy' v x) &&& ex (fun v => xz' v x)) else u)
  let ban := ex fun x => ex fun y =>
    if x < y && A x y then ex fun r => ex fun s =>
      if r < s && x != r && x != s && y != r && y != s then
        B r s &&& (ex fun v => ex fun w =>
          if v < w && x != v && x != w && y != v && y != w &&
            r != v && r != w && s != v && s != w then D v w else 0)
      else 0
    else 0
  let valid := ok &&& no ban
  obtain ⟨hk,he,hsize⟩ := sizes j
  have hb : b < L2b_aux96 j := (Nat.div_lt_iff_lt_mul hk).mpr (lt_of_lt_of_le hrn hsize)
  have verify : ((∀ x y, B x y % 2^k = F x y ∧ B x y / 2^k = B x y % 2^(m-k) ∧
      D x y % 2^n = L2b_aux14 j x y ∧ D x y / 2^n = D x y % 2^(m-n)) ∧
    valid &&& bad t = 0) := by
    have htest := check ⟨b,hb⟩
    unfold L2b_aux97 at htest
    exact of_decide_eq_true htest
  have hrem : r % k < k := Nat.mod_lt _ hk
  obtain ⟨z,hz,zr,zs⟩ := L2b_aux94 hk he hrem hsn
  have hu : u.testBit z = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hrn
  have hmk : k ≤ m := by
    exact le_trans (by rw [one_mul] : k ≤ 1 * k) (Nat.mul_le_mul_right _ hn)
  have hmn : n ≤ m := by
    exact le_trans (by rw [mul_one] : n ≤ n * 1) (Nat.mul_le_mul_left _ hk)
  have beq (x y : C) : (B x y).testBit z = (L2b_aux14 j x y).testBit r := by
    obtain ⟨h0,h1,-⟩ := verify.1 x y
    rw [L2a_aux7 (B := B x y) (m := m) (b := F x y) hk hmk h0 h1 z hz, zr]
    unfold F
    rw [Nat.testBit_mod_two_pow, decide_eq_true hrem, Bool.true_and, Nat.testBit_div_two_pow,
      show r % k + k * b = r from Nat.mod_add_div r k]
  have deq (x y : C) : (D x y).testBit z = (L2b_aux14 j x y).testBit s := by
    obtain ⟨-,-,h0,h1⟩ := verify.1 x y
    exact (L2a_aux7 (B := D x y) (m := m) (b := L2b_aux14 j x y) hn
      hmn h0 h1 z hz).trans (congrArg (L2b_aux14 j x y).testBit zs)
  have eb (x y : C) (hne : x ≠ y) : (B x y).testBit z = true ↔ Edge (xz U) (p x) (p y) :=
    by rw [beq]; exact er x y hne
  have ed (x y : C) (hne : x ≠ y) : (D x y).testBit z = true ↔ Edge (yz U) (p x) (p y) :=
    by rw [deq]; exact es x y hne
  have ea (x y : C) (hne : x ≠ y) : A x y = true ↔ Edge P (p x) (p y) := by
    unfold A; rw [if_neg hne]
    exact (L2b_aux7 hp p a hs hne).symm
  have hit (x y v : C) (h1 : 0 < U (p x) (p y) (p v)) :
      0 < P (p x) (p y) ∧ 0 < xz U (p x) (p v) ∧ 0 < yz U (p y) (p v) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← eq]
      exact h1.trans_le (L2a_aux1 _ (nn (p x) (p y)) (p v))
    · exact h1.trans_le (L2a_aux1 _ (fun w => nn (p x) w (p v)) (p y))
    exact h1.trans_le (L2a_aux1 _ (fun w => nn w (p y) (p v)) (p x))
  have base (x y v : C) (hh : 0 < U (p x) (p y) (p v)) :
      (T x y v).testBit z = true := by
    obtain ⟨h1,h2,h3⟩ := hit x y v hh
    have hxy : A x y = true := by
      by_cases e : x = y
      · subst y; exact (if_pos rfl : A x x = allow.testBit x.val).trans (ha x h1)
      exact (ea x y e).mpr ⟨p.injective.ne e,add_pos_of_pos_of_nonneg h1 (hp.1 _ _)⟩
    unfold T
    rw [if_pos hxy, Nat.testBit_and, Bool.and_eq_true, beq, deq]
    exact ⟨L2b_aux8 hq.1 er dr x v h2, L2b_aux8 hd.1 es ds y v h3⟩
  have pm (F : C → C → C → ℕ) (hf : ∀ x y v, 0 < U (p x) (p y) (p v) →
      (F x y v).testBit z = true) :
      (∀ x y, 0 < P (p x) (p y) → (ex (F x y)).testBit z = true) ∧
      (∀ x v, 0 < xz U (p x) (p v) → (ex fun y => F x y v).testBit z = true) ∧
      (∀ y v, 0 < yz U (p y) (p v) → (ex fun x => F x y v).testBit z = true) := by
    refine ⟨?_,?_,?_⟩
    · intro x y h0
      rw [← eq] at h0
      exact L2b_aux10 _ (nn (p x) (p y)) h0 p z _ (hf x y)
    · intro x v h0
      exact L2b_aux10 _ (fun w => nn (p x) w (p v)) h0 p z (fun y => F x y v) (fun y => hf x y v)
    intro y v h0
    exact L2b_aux10 _ (fun w => nn w (p y) (p v)) h0 p z (fun x => F x y v) (fun x => hf x y v)
  obtain ⟨hP,hB,hD⟩ := pm T base
  have mem (x y v : C) (hh : 0 < U (p x) (p y) (p v)) :
      (t x y v).testBit z = true := by
    obtain ⟨h1,h2,h3⟩ := hit x y v hh
    unfold t
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨base x y v hh, L2b_aux9 hp p z u hu _ hP x y h1⟩,
      L2b_aux9 hq.1 p z u hu _ hB x v h2⟩, L2b_aux9 hd.1 p z u hu _ hD y v h3⟩
  obtain ⟨uP,uB,uD⟩ := pm t mem
  have hv : valid.testBit z = true :=
    L2b_aux93 hp hq.1 p comp req u z hu hr A B D ea eb ed xy' xz' yz' uP uB uD
  refine ⟨t,z,?_,mem⟩
  have key : valid &&& bad t = 0 := verify.2
  have endeq := congrArg (fun a : ℕ => a.testBit z) key
  change (valid &&& bad t).testBit z = Nat.testBit 0 z at endeq
  rwa [Nat.testBit_and, hv, Bool.true_and, Nat.zero_testBit] at endeq

def L2b_aux99 := L2b_aux97 0 760 63 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux100 : PLift (L2b_aux99 0 = true) := ⟨by decide +kernel⟩
def L2b_aux101 : PLift (L2b_aux99 1 = true) := ⟨by decide +kernel⟩
def L2b_aux102 : PLift (L2b_aux99 2 = true) := ⟨by decide +kernel⟩
def L2b_aux103 : PLift (L2b_aux99 3 = true) := ⟨by decide +kernel⟩
def L2b_aux104 : PLift (L2b_aux99 4 = true) := ⟨by decide +kernel⟩
def L2b_aux105 : PLift (L2b_aux99 5 = true) := ⟨by decide +kernel⟩
def L2b_aux106 : PLift (L2b_aux99 6 = true) := ⟨by decide +kernel⟩
def L2b_aux107 : PLift (L2b_aux99 7 = true) := ⟨by decide +kernel⟩
def L2b_aux108 : PLift (L2b_aux99 8 = true) := ⟨by decide +kernel⟩
def L2b_aux109 : PLift (L2b_aux99 9 = true) := ⟨by decide +kernel⟩
def L2b_aux110 : PLift (L2b_aux99 10 = true) := ⟨by decide +kernel⟩
def L2b_aux111 : PLift (L2b_aux99 11 = true) := ⟨by decide +kernel⟩
def L2b_aux112 : PLift (L2b_aux99 12 = true) := ⟨by decide +kernel⟩
def L2b_aux113 : PLift (L2b_aux99 13 = true) := ⟨by decide +kernel⟩
def L2b_aux114 : PLift (L2b_aux99 14 = true) := ⟨by decide +kernel⟩
def L2b_aux115 : PLift (L2b_aux99 15 = true) := ⟨by decide +kernel⟩
def L2b_aux116 : PLift (L2b_aux99 16 = true) := ⟨by decide +kernel⟩
def L2b_aux117 : PLift (L2b_aux99 17 = true) := ⟨by decide +kernel⟩
def L2b_aux118 : PLift (L2b_aux99 18 = true) := ⟨by decide +kernel⟩
def L2b_aux119 : PLift (L2b_aux99 19 = true) := ⟨by decide +kernel⟩
def L2b_aux120 : PLift (L2b_aux99 20 = true) := ⟨by decide +kernel⟩
theorem L2b_aux121 : ∀ i : Fin 21, L2b_aux99 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux100.down
  · exact L2b_aux101.down
  · exact L2b_aux102.down
  · exact L2b_aux103.down
  · exact L2b_aux104.down
  · exact L2b_aux105.down
  · exact L2b_aux106.down
  · exact L2b_aux107.down
  · exact L2b_aux108.down
  · exact L2b_aux109.down
  · exact L2b_aux110.down
  · exact L2b_aux111.down
  · exact L2b_aux112.down
  · exact L2b_aux113.down
  · exact L2b_aux114.down
  · exact L2b_aux115.down
  · exact L2b_aux116.down
  · exact L2b_aux117.down
  · exact L2b_aux118.down
  · exact L2b_aux119.down
  · exact L2b_aux120.down

theorem L2b_aux122 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (760 : ℕ).testBit (bitIndex i k) = true))
    (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 0 760 63 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux121 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux123 := L2b_aux97 0 760 51 32 (fun t =>
        (t 5 5 0))
def L2b_aux124 : PLift (L2b_aux123 0 = true) := ⟨by decide +kernel⟩
def L2b_aux125 : PLift (L2b_aux123 1 = true) := ⟨by decide +kernel⟩
def L2b_aux126 : PLift (L2b_aux123 2 = true) := ⟨by decide +kernel⟩
def L2b_aux127 : PLift (L2b_aux123 3 = true) := ⟨by decide +kernel⟩
def L2b_aux128 : PLift (L2b_aux123 4 = true) := ⟨by decide +kernel⟩
def L2b_aux129 : PLift (L2b_aux123 5 = true) := ⟨by decide +kernel⟩
def L2b_aux130 : PLift (L2b_aux123 6 = true) := ⟨by decide +kernel⟩
def L2b_aux131 : PLift (L2b_aux123 7 = true) := ⟨by decide +kernel⟩
def L2b_aux132 : PLift (L2b_aux123 8 = true) := ⟨by decide +kernel⟩
def L2b_aux133 : PLift (L2b_aux123 9 = true) := ⟨by decide +kernel⟩
def L2b_aux134 : PLift (L2b_aux123 10 = true) := ⟨by decide +kernel⟩
def L2b_aux135 : PLift (L2b_aux123 11 = true) := ⟨by decide +kernel⟩
def L2b_aux136 : PLift (L2b_aux123 12 = true) := ⟨by decide +kernel⟩
def L2b_aux137 : PLift (L2b_aux123 13 = true) := ⟨by decide +kernel⟩
def L2b_aux138 : PLift (L2b_aux123 14 = true) := ⟨by decide +kernel⟩
def L2b_aux139 : PLift (L2b_aux123 15 = true) := ⟨by decide +kernel⟩
def L2b_aux140 : PLift (L2b_aux123 16 = true) := ⟨by decide +kernel⟩
def L2b_aux141 : PLift (L2b_aux123 17 = true) := ⟨by decide +kernel⟩
def L2b_aux142 : PLift (L2b_aux123 18 = true) := ⟨by decide +kernel⟩
def L2b_aux143 : PLift (L2b_aux123 19 = true) := ⟨by decide +kernel⟩
def L2b_aux144 : PLift (L2b_aux123 20 = true) := ⟨by decide +kernel⟩
theorem L2b_aux145 : ∀ i : Fin 21, L2b_aux123 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux124.down
  · exact L2b_aux125.down
  · exact L2b_aux126.down
  · exact L2b_aux127.down
  · exact L2b_aux128.down
  · exact L2b_aux129.down
  · exact L2b_aux130.down
  · exact L2b_aux131.down
  · exact L2b_aux132.down
  · exact L2b_aux133.down
  · exact L2b_aux134.down
  · exact L2b_aux135.down
  · exact L2b_aux136.down
  · exact L2b_aux137.down
  · exact L2b_aux138.down
  · exact L2b_aux139.down
  · exact L2b_aux140.down
  · exact L2b_aux141.down
  · exact L2b_aux142.down
  · exact L2b_aux143.down
  · exact L2b_aux144.down

theorem L2b_aux146 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (760 : ℕ).testBit (bitIndex i k) = true))
    (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 0 760 51 32 (fun t =>
        (t 5 5 0)) L2b_aux145 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 0)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 5 5 0 he] at hb

def L2b_aux147 := L2b_aux97 1 662 63 32 (fun t =>
        (t 1 1 4 ||| t 4 4 1))
def L2b_aux148 : PLift (L2b_aux147 0 = true) := ⟨by decide +kernel⟩
def L2b_aux149 : PLift (L2b_aux147 1 = true) := ⟨by decide +kernel⟩
def L2b_aux150 : PLift (L2b_aux147 2 = true) := ⟨by decide +kernel⟩
def L2b_aux151 : PLift (L2b_aux147 3 = true) := ⟨by decide +kernel⟩
def L2b_aux152 : PLift (L2b_aux147 4 = true) := ⟨by decide +kernel⟩
def L2b_aux153 : PLift (L2b_aux147 5 = true) := ⟨by decide +kernel⟩
def L2b_aux154 : PLift (L2b_aux147 6 = true) := ⟨by decide +kernel⟩
def L2b_aux155 : PLift (L2b_aux147 7 = true) := ⟨by decide +kernel⟩
def L2b_aux156 : PLift (L2b_aux147 8 = true) := ⟨by decide +kernel⟩
def L2b_aux157 : PLift (L2b_aux147 9 = true) := ⟨by decide +kernel⟩
def L2b_aux158 : PLift (L2b_aux147 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux159 : ∀ i : Fin 11, L2b_aux147 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux148.down
  · exact L2b_aux149.down
  · exact L2b_aux150.down
  · exact L2b_aux151.down
  · exact L2b_aux152.down
  · exact L2b_aux153.down
  · exact L2b_aux154.down
  · exact L2b_aux155.down
  · exact L2b_aux156.down
  · exact L2b_aux157.down
  · exact L2b_aux158.down

theorem L2b_aux160 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 1) (p 1) ∧ ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 63 32 (fun t =>
        (t 1 1 4 ||| t 4 4 1)) L2b_aux159 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 4)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 1 1 4 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 4 4 1 he] at hb

def L2b_aux161 := L2b_aux97 1 662 45 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux162 : PLift (L2b_aux161 0 = true) := ⟨by decide +kernel⟩
def L2b_aux163 : PLift (L2b_aux161 1 = true) := ⟨by decide +kernel⟩
def L2b_aux164 : PLift (L2b_aux161 2 = true) := ⟨by decide +kernel⟩
def L2b_aux165 : PLift (L2b_aux161 3 = true) := ⟨by decide +kernel⟩
def L2b_aux166 : PLift (L2b_aux161 4 = true) := ⟨by decide +kernel⟩
def L2b_aux167 : PLift (L2b_aux161 5 = true) := ⟨by decide +kernel⟩
def L2b_aux168 : PLift (L2b_aux161 6 = true) := ⟨by decide +kernel⟩
def L2b_aux169 : PLift (L2b_aux161 7 = true) := ⟨by decide +kernel⟩
def L2b_aux170 : PLift (L2b_aux161 8 = true) := ⟨by decide +kernel⟩
def L2b_aux171 : PLift (L2b_aux161 9 = true) := ⟨by decide +kernel⟩
def L2b_aux172 : PLift (L2b_aux161 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux173 : ∀ i : Fin 11, L2b_aux161 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux162.down
  · exact L2b_aux163.down
  · exact L2b_aux164.down
  · exact L2b_aux165.down
  · exact L2b_aux166.down
  · exact L2b_aux167.down
  · exact L2b_aux168.down
  · exact L2b_aux169.down
  · exact L2b_aux170.down
  · exact L2b_aux171.down
  · exact L2b_aux172.down

theorem L2b_aux174 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h1 : ¬ 0 < P (p 1) (p 1)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (45 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro; decide
    · intro; decide
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 45 32 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux173 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux175 := L2b_aux97 1 662 33 32 (fun t =>
        (((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2)))
def L2b_aux176 : PLift (L2b_aux175 0 = true) := ⟨by decide +kernel⟩
def L2b_aux177 : PLift (L2b_aux175 1 = true) := ⟨by decide +kernel⟩
def L2b_aux178 : PLift (L2b_aux175 2 = true) := ⟨by decide +kernel⟩
def L2b_aux179 : PLift (L2b_aux175 3 = true) := ⟨by decide +kernel⟩
def L2b_aux180 : PLift (L2b_aux175 4 = true) := ⟨by decide +kernel⟩
def L2b_aux181 : PLift (L2b_aux175 5 = true) := ⟨by decide +kernel⟩
def L2b_aux182 : PLift (L2b_aux175 6 = true) := ⟨by decide +kernel⟩
def L2b_aux183 : PLift (L2b_aux175 7 = true) := ⟨by decide +kernel⟩
def L2b_aux184 : PLift (L2b_aux175 8 = true) := ⟨by decide +kernel⟩
def L2b_aux185 : PLift (L2b_aux175 9 = true) := ⟨by decide +kernel⟩
def L2b_aux186 : PLift (L2b_aux175 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux187 : ∀ i : Fin 11, L2b_aux175 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux176.down
  · exact L2b_aux177.down
  · exact L2b_aux178.down
  · exact L2b_aux179.down
  · exact L2b_aux180.down
  · exact L2b_aux181.down
  · exact L2b_aux182.down
  · exact L2b_aux183.down
  · exact L2b_aux184.down
  · exact L2b_aux185.down
  · exact L2b_aux186.down

theorem L2b_aux188 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ∀ l, 0 < m.w l → ∃ (t : C → C → C → ℕ) (b : ℕ),
      ((((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2))).testBit b = false ∧
      ∀ i k v, 0 < m.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (33 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (32 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 1 662 33 32 (fun t =>
        (((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& (t 5 5 1 ||| t 5 5 4)) ||| ((t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) &&& t 5 0 2) ||| ((t 5 5 1 ||| t 5 5 4) &&& t 5 0 2))) L2b_aux187 hp h p hs ha hr
  exact run

def L2b_aux189 := L2b_aux97 2 692 63 48 (fun t =>
        (t 4 4 1))
def L2b_aux190 : PLift (L2b_aux189 0 = true) := ⟨by decide +kernel⟩
def L2b_aux191 : PLift (L2b_aux189 1 = true) := ⟨by decide +kernel⟩
def L2b_aux192 : PLift (L2b_aux189 2 = true) := ⟨by decide +kernel⟩
def L2b_aux193 : PLift (L2b_aux189 3 = true) := ⟨by decide +kernel⟩
def L2b_aux194 : PLift (L2b_aux189 4 = true) := ⟨by decide +kernel⟩
def L2b_aux195 : PLift (L2b_aux189 5 = true) := ⟨by decide +kernel⟩
def L2b_aux196 : PLift (L2b_aux189 6 = true) := ⟨by decide +kernel⟩
def L2b_aux197 : PLift (L2b_aux189 7 = true) := ⟨by decide +kernel⟩
def L2b_aux198 : PLift (L2b_aux189 8 = true) := ⟨by decide +kernel⟩
def L2b_aux199 : PLift (L2b_aux189 9 = true) := ⟨by decide +kernel⟩
def L2b_aux200 : PLift (L2b_aux189 10 = true) := ⟨by decide +kernel⟩
theorem L2b_aux201 : ∀ i : Fin 11, L2b_aux189 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux190.down
  · exact L2b_aux191.down
  · exact L2b_aux192.down
  · exact L2b_aux193.down
  · exact L2b_aux194.down
  · exact L2b_aux195.down
  · exact L2b_aux196.down
  · exact L2b_aux197.down
  · exact L2b_aux198.down
  · exact L2b_aux199.down
  · exact L2b_aux200.down

theorem L2b_aux202 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 2 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (692 : ℕ).testBit (bitIndex i k) = true))
    (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 2 692 63 48 (fun t =>
        (t 4 4 1)) L2b_aux201 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 1 he] at hb

def L2b_aux203 := L2b_aux97 3 657 63 48 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux204 : PLift (L2b_aux203 0 = true) := ⟨by decide +kernel⟩
def L2b_aux205 : PLift (L2b_aux203 1 = true) := ⟨by decide +kernel⟩
def L2b_aux206 : PLift (L2b_aux203 2 = true) := ⟨by decide +kernel⟩
def L2b_aux207 : PLift (L2b_aux203 3 = true) := ⟨by decide +kernel⟩
def L2b_aux208 : PLift (L2b_aux203 4 = true) := ⟨by decide +kernel⟩
def L2b_aux209 : PLift (L2b_aux203 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux210 : ∀ i : Fin 6, L2b_aux203 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux204.down
  · exact L2b_aux205.down
  · exact L2b_aux206.down
  · exact L2b_aux207.down
  · exact L2b_aux208.down
  · exact L2b_aux209.down

theorem L2b_aux211 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 63 48 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux210 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux212 := L2b_aux97 3 657 51 49 (fun t =>
        (t 4 4 1))
def L2b_aux213 : PLift (L2b_aux212 0 = true) := ⟨by decide +kernel⟩
def L2b_aux214 : PLift (L2b_aux212 1 = true) := ⟨by decide +kernel⟩
def L2b_aux215 : PLift (L2b_aux212 2 = true) := ⟨by decide +kernel⟩
def L2b_aux216 : PLift (L2b_aux212 3 = true) := ⟨by decide +kernel⟩
def L2b_aux217 : PLift (L2b_aux212 4 = true) := ⟨by decide +kernel⟩
def L2b_aux218 : PLift (L2b_aux212 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux219 : ∀ i : Fin 6, L2b_aux212 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux213.down
  · exact L2b_aux214.down
  · exact L2b_aux215.down
  · exact L2b_aux216.down
  · exact L2b_aux217.down
  · exact L2b_aux218.down

theorem L2b_aux220 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (49 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 51 49 (fun t =>
        (t 4 4 1)) L2b_aux219 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 1 he] at hb

def L2b_aux221 := L2b_aux97 3 657 51 50 (fun t =>
        (t 5 5 0))
def L2b_aux222 : PLift (L2b_aux221 0 = true) := ⟨by decide +kernel⟩
def L2b_aux223 : PLift (L2b_aux221 1 = true) := ⟨by decide +kernel⟩
def L2b_aux224 : PLift (L2b_aux221 2 = true) := ⟨by decide +kernel⟩
def L2b_aux225 : PLift (L2b_aux221 3 = true) := ⟨by decide +kernel⟩
def L2b_aux226 : PLift (L2b_aux221 4 = true) := ⟨by decide +kernel⟩
def L2b_aux227 : PLift (L2b_aux221 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux228 : ∀ i : Fin 6, L2b_aux221 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux222.down
  · exact L2b_aux223.down
  · exact L2b_aux224.down
  · exact L2b_aux225.down
  · exact L2b_aux226.down
  · exact L2b_aux227.down

theorem L2b_aux229 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h1 : 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (50 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 51 50 (fun t =>
        (t 5 5 0)) L2b_aux228 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 0)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 5 5 0 he] at hb

def L2b_aux230 := L2b_aux97 3 657 48 48 (fun t =>
        (t 4 4 2))
def L2b_aux231 : PLift (L2b_aux230 0 = true) := ⟨by decide +kernel⟩
def L2b_aux232 : PLift (L2b_aux230 1 = true) := ⟨by decide +kernel⟩
def L2b_aux233 : PLift (L2b_aux230 2 = true) := ⟨by decide +kernel⟩
def L2b_aux234 : PLift (L2b_aux230 3 = true) := ⟨by decide +kernel⟩
def L2b_aux235 : PLift (L2b_aux230 4 = true) := ⟨by decide +kernel⟩
def L2b_aux236 : PLift (L2b_aux230 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux237 : ∀ i : Fin 6, L2b_aux230 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux231.down
  · exact L2b_aux232.down
  · exact L2b_aux233.down
  · exact L2b_aux234.down
  · exact L2b_aux235.down
  · exact L2b_aux236.down

theorem L2b_aux238 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (657 : ℕ).testBit (bitIndex i k) = true))
    (h0 : ¬ 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 4) (p 4) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (48 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro e; exact (h0 e).elim
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (48 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 3 657 48 48 (fun t =>
        (t 4 4 2)) L2b_aux237 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 4 4 2 he] at hb

def L2b_aux239 := L2b_aux97 4 920 63 0 (fun t =>
        (t 2 2 3 ||| t 3 3 2))
def L2b_aux240 : PLift (L2b_aux239 0 = true) := ⟨by decide +kernel⟩
def L2b_aux241 : PLift (L2b_aux239 1 = true) := ⟨by decide +kernel⟩
def L2b_aux242 : PLift (L2b_aux239 2 = true) := ⟨by decide +kernel⟩
def L2b_aux243 : PLift (L2b_aux239 3 = true) := ⟨by decide +kernel⟩
def L2b_aux244 : PLift (L2b_aux239 4 = true) := ⟨by decide +kernel⟩
def L2b_aux245 : PLift (L2b_aux239 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux246 : ∀ i : Fin 6, L2b_aux239 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux240.down
  · exact L2b_aux241.down
  · exact L2b_aux242.down
  · exact L2b_aux243.down
  · exact L2b_aux244.down
  · exact L2b_aux245.down

theorem L2b_aux247 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
     :
    ¬ 0 < P (p 2) (p 2) ∧ ¬ 0 < P (p 3) (p 3) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (0 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> intro e <;> exfalso <;> revert e <;> decide
  have run := L2b_aux98 4 920 63 0 (fun t =>
        (t 2 2 3 ||| t 3 3 2)) L2b_aux246 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 3)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 2 2 3 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 3 3 2 he] at hb

def L2b_aux248 := L2b_aux97 4 920 51 17 (fun t =>
        (t 1 1 5 ||| t 5 5 1))
def L2b_aux249 : PLift (L2b_aux248 0 = true) := ⟨by decide +kernel⟩
def L2b_aux250 : PLift (L2b_aux248 1 = true) := ⟨by decide +kernel⟩
def L2b_aux251 : PLift (L2b_aux248 2 = true) := ⟨by decide +kernel⟩
def L2b_aux252 : PLift (L2b_aux248 3 = true) := ⟨by decide +kernel⟩
def L2b_aux253 : PLift (L2b_aux248 4 = true) := ⟨by decide +kernel⟩
def L2b_aux254 : PLift (L2b_aux248 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux255 : ∀ i : Fin 6, L2b_aux248 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux249.down
  · exact L2b_aux250.down
  · exact L2b_aux251.down
  · exact L2b_aux252.down
  · exact L2b_aux253.down
  · exact L2b_aux254.down

theorem L2b_aux256 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) :
    ¬ 0 < P (p 1) (p 1) ∧ ¬ 0 < P (p 5) (p 5) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (17 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 51 17 (fun t =>
        (t 1 1 5 ||| t 5 5 1)) L2b_aux255 hp h p hs ha hr
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 5)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 1 1 5 he] at hb
  · intro hh
    obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
    obtain ⟨t,b,hb,ht⟩ := run l hl
    simp [Nat.testBit_or, ht 5 5 1 he] at hb

def L2b_aux257 := L2b_aux97 4 920 17 17 (fun t =>
        (t 0 0 1))
def L2b_aux258 : PLift (L2b_aux257 0 = true) := ⟨by decide +kernel⟩
def L2b_aux259 : PLift (L2b_aux257 1 = true) := ⟨by decide +kernel⟩
def L2b_aux260 : PLift (L2b_aux257 2 = true) := ⟨by decide +kernel⟩
def L2b_aux261 : PLift (L2b_aux257 3 = true) := ⟨by decide +kernel⟩
def L2b_aux262 : PLift (L2b_aux257 4 = true) := ⟨by decide +kernel⟩
def L2b_aux263 : PLift (L2b_aux257 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux264 : ∀ i : Fin 6, L2b_aux257 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux258.down
  · exact L2b_aux259.down
  · exact L2b_aux260.down
  · exact L2b_aux261.down
  · exact L2b_aux262.down
  · exact L2b_aux263.down

theorem L2b_aux265 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : ¬ 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (17 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro e; exact (h5 e).elim
  have hr : ∀ i : C, (17 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 17 17 (fun t =>
        (t 0 0 1)) L2b_aux264 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux266 := L2b_aux97 4 920 3 1 (fun t =>
        (t 0 0 1))
def L2b_aux267 : PLift (L2b_aux266 0 = true) := ⟨by decide +kernel⟩
def L2b_aux268 : PLift (L2b_aux266 1 = true) := ⟨by decide +kernel⟩
def L2b_aux269 : PLift (L2b_aux266 2 = true) := ⟨by decide +kernel⟩
def L2b_aux270 : PLift (L2b_aux266 3 = true) := ⟨by decide +kernel⟩
def L2b_aux271 : PLift (L2b_aux266 4 = true) := ⟨by decide +kernel⟩
def L2b_aux272 : PLift (L2b_aux266 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux273 : ∀ i : Fin 6, L2b_aux266 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux267.down
  · exact L2b_aux268.down
  · exact L2b_aux269.down
  · exact L2b_aux270.down
  · exact L2b_aux271.down
  · exact L2b_aux272.down

theorem L2b_aux274 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (920 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : ¬ 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (3 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro he; exact (h2 he).elim
    · intro he; exact (h3 he).elim
    · intro he; exact (h4 he).elim
    · intro he; exact (h5 he).elim
  have hr : ∀ i : C, (1 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 4 920 3 1 (fun t =>
        (t 0 0 1)) L2b_aux273 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux275 := L2b_aux97 5 656 51 33 (fun t =>
        (t 0 0 2))
def L2b_aux276 : PLift (L2b_aux275 0 = true) := ⟨by decide +kernel⟩
def L2b_aux277 : PLift (L2b_aux275 1 = true) := ⟨by decide +kernel⟩
def L2b_aux278 : PLift (L2b_aux275 2 = true) := ⟨by decide +kernel⟩
def L2b_aux279 : PLift (L2b_aux275 3 = true) := ⟨by decide +kernel⟩
def L2b_aux280 : PLift (L2b_aux275 4 = true) := ⟨by decide +kernel⟩
def L2b_aux281 : PLift (L2b_aux275 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux282 : ∀ i : Fin 6, L2b_aux275 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux276.down
  · exact L2b_aux277.down
  · exact L2b_aux278.down
  · exact L2b_aux279.down
  · exact L2b_aux280.down
  · exact L2b_aux281.down

theorem L2b_aux283 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h2 : ¬ 0 < P (p 2) (p 2)) (h3 : ¬ 0 < P (p 3) (p 3)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (51 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro e; exact (h2 e).elim
    · intro e; exact (h3 e).elim
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (33 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 5 656 51 33 (fun t =>
        (t 0 0 2)) L2b_aux282 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 2)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 2 he] at hb

def L2b_aux284 := L2b_aux97 5 656 45 33 (fun t =>
        (t 0 0 1))
def L2b_aux285 : PLift (L2b_aux284 0 = true) := ⟨by decide +kernel⟩
def L2b_aux286 : PLift (L2b_aux284 1 = true) := ⟨by decide +kernel⟩
def L2b_aux287 : PLift (L2b_aux284 2 = true) := ⟨by decide +kernel⟩
def L2b_aux288 : PLift (L2b_aux284 3 = true) := ⟨by decide +kernel⟩
def L2b_aux289 : PLift (L2b_aux284 4 = true) := ⟨by decide +kernel⟩
def L2b_aux290 : PLift (L2b_aux284 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux291 : ∀ i : Fin 6, L2b_aux284 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux285.down
  · exact L2b_aux286.down
  · exact L2b_aux287.down
  · exact L2b_aux288.down
  · exact L2b_aux289.down
  · exact L2b_aux290.down

theorem L2b_aux292 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : ¬ 0 < P (p 1) (p 1)) (h4 : ¬ 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ¬ 0 < P (p 0) (p 0) := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (45 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro e; exact (h1 e).elim
    · intro; decide
    · intro; decide
    · intro e; exact (h4 e).elim
    · intro; decide
  have hr : ∀ i : C, (33 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> first | intro; assumption | intro e; exfalso; revert e; decide
  have run := L2b_aux98 5 656 45 33 (fun t =>
        (t 0 0 1)) L2b_aux291 hp h p hs ha hr
  intro hh
  obtain ⟨l,hl,he⟩ := L2a_aux5 h hh (p 1)
  obtain ⟨t,b,hb,ht⟩ := run l hl
  simp [ht 0 0 1 he] at hb

def L2b_aux293 := L2b_aux97 5 656 63 63 (fun t =>
        let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5))))
def L2b_aux294 : PLift (L2b_aux293 0 = true) := ⟨by decide +kernel⟩
def L2b_aux295 : PLift (L2b_aux293 1 = true) := ⟨by decide +kernel⟩
def L2b_aux296 : PLift (L2b_aux293 2 = true) := ⟨by decide +kernel⟩
def L2b_aux297 : PLift (L2b_aux293 3 = true) := ⟨by decide +kernel⟩
def L2b_aux298 : PLift (L2b_aux293 4 = true) := ⟨by decide +kernel⟩
def L2b_aux299 : PLift (L2b_aux293 5 = true) := ⟨by decide +kernel⟩
theorem L2b_aux300 : ∀ i : Fin 6, L2b_aux293 i.val = true := by
  intro i
  fin_cases i
  · exact L2b_aux294.down
  · exact L2b_aux295.down
  · exact L2b_aux296.down
  · exact L2b_aux297.down
  · exact L2b_aux298.down
  · exact L2b_aux299.down

theorem L2b_aux301 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h0 : 0 < P (p 0) (p 0)) (h1 : 0 < P (p 1) (p 1)) (h2 : 0 < P (p 2) (p 2)) (h3 : 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4)) (h5 : 0 < P (p 5) (p 5)) :
    ∀ l, 0 < m.w l → ∃ (t : C → C → C → ℕ) (b : ℕ),
      (let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5)))).testBit b = false ∧
      ∀ i k v, 0 < m.t l (p i) (p k) (p v) → (t i k v).testBit b = true := by
  have ha : ∀ i : C, 0 < P (p i) (p i) → (63 : ℕ).testBit i.val = true := by
    intro i
    fin_cases i
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
    · intro; decide
  have hr : ∀ i : C, (63 : ℕ).testBit i.val = true → 0 < P (p i) (p i) := by
    intro i
    fin_cases i <;> intro <;> assumption
  have run := L2b_aux98 5 656 63 63 (fun t =>
        let l0 := (t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4);
        let l1 := (t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5);
        let l2 := (t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5);
        let l3 := (t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5);
        let l4 := (t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5);
        let l5 := (t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4);
        let eo := (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4);
        (t 0 0 5 &&& (eo ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
        (eo &&& ((l0 &&& l1 &&& l2 &&& l3) |||
          (l0 &&& l1 &&& l2 &&& l4) |||
          (l0 &&& l1 &&& l2 &&& l5) |||
          (l0 &&& l1 &&& l3 &&& l4) |||
          (l0 &&& l1 &&& l3 &&& l5) |||
          (l0 &&& l1 &&& l4 &&& l5) |||
          (l0 &&& l2 &&& l3 &&& l4) |||
          (l0 &&& l2 &&& l3 &&& l5) |||
          (l0 &&& l2 &&& l4 &&& l5) |||
          (l0 &&& l3 &&& l4 &&& l5) |||
          (l1 &&& l2 &&& l3 &&& l4) |||
          (l1 &&& l2 &&& l3 &&& l5) |||
          (l1 &&& l2 &&& l4 &&& l5) |||
          (l1 &&& l3 &&& l4 &&& l5) |||
          (l2 &&& l3 &&& l4 &&& l5)))) L2b_aux300 hp h p hs ha hr
  exact run

theorem L2b_aux302 {S : Set PairTable} {P : PairTable} {m : Mix} (h : Fits S P m)
    (p : Perm) (i j : C) (hp : 0 < P (p i) (p j))
    (a b c d e f : C) (inj : Function.Injective ![a,b,c,d,e,f]) :
    ∃ F G : Slot → ℝ, (∑ l, m.w l * F l) = 2 / 3 ∧ (∑ l, m.w l * G l) = 1 / 3 ∧
    ∀ l, 0 < m.w l → ∀ (t : C → C → C → ℕ) (k : ℕ),
      (∀ x y z, 0 < m.t l (p x) (p y) (p z) → (t x y z).testBit k = true) →
      F l ≤ (if (t i j a ||| t i j b ||| t i j c ||| t i j d).testBit k then 1 else 0) ∧
      G l ≤ (if (t i j e ||| t i j f).testBit k then 1 else 0) := by
  let r (l : Slot) (v : C) := m.t l (p i) (p j) (p v) / P (p i) (p j)
  let F (l : Slot) := r l a + r l b + r l c + r l d
  let G (l : Slot) := r l e + r l f
  have avg (v : C) : (∑ l, m.w l * r l v) = 1 / 6 := L2a_aux6 h hp (p v)
  refine ⟨F,G,?_,?_,?_⟩
  · simp only [F,mul_add,Finset.sum_add_distrib,avg]
    norm_num
  · simp only [G,mul_add,Finset.sum_add_distrib,avg]
    norm_num
  intro l hl t k ht
  obtain ⟨h1,h2⟩ := h.2.2.1 l hl
  have nn (v : C) : 0 ≤ r l v := div_nonneg (h1.1 _ _ _) hp.le
  have total : F l + G l = 1 := by
    let g := (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).trans p
    have su := g.sum_comp (m.t l (p i) (p j))
    rw [Fin.sum_univ_six] at su
    change _ = xy (m.t l) (p i) (p j) at su
    rw [h2] at su
    unfold F G r
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_assoc]
    exact (congrArg (fun z => z / P (p i) (p j)) su).trans (div_self hp.ne')
  have miss (v : C) (h0 : ¬ (t i j v).testBit k = true) : r l v ≤ 0 := by
    by_contra! hv
    apply h0
    apply ht
    have hv' := (lt_div_iff₀ hp).mp hv
    rwa [zero_mul] at hv'
  constructor
  · split
    · unfold G at total; linarith [nn e,nn f]
    next h0 =>
      simp only [Nat.testBit_or, Bool.or_eq_true, not_or] at h0
      unfold F
      linarith only [miss a h0.1.1.1,miss b h0.1.1.2,miss c h0.1.2,miss d h0.2]
  split
  · unfold F at total; linarith [nn a,nn b,nn c,nn d]
  next h0 =>
    simp only [Nat.testBit_or, Bool.or_eq_true, not_or] at h0
    unfold G
    linarith only [miss e h0.1,miss f h0.2]

theorem L2b_aux303 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (662 : ℕ).testBit (bitIndex i k) = true))
    (h05 : 0 < P (p 0) (p 5)) (h50 : 0 < P (p 5) (p 0)) (h5 : 0 < P (p 5) (p 5)) :
    False := by
  obtain ⟨h1,h4⟩ := L2b_aux160 hp h p hs h5
  obtain ⟨h2,h3⟩ := L2b_aux174 hp h p hs h1 h4 h5
  have h12 := L2b_aux188 hp h p hs h1 h2 h3 h4 h5
  obtain ⟨F,Fc,a,-,u⟩ := L2b_aux302 h p 0 5 h05 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  obtain ⟨Gc,G,-,b,v⟩ := L2b_aux302 h p 5 5 h5 0 2 3 5 1 4 (by unfold Function.Injective; decide +kernel)
  let f (l : Slot) := F l + G l
  have bound (l : Slot) (hl : 0 < m.w l) :
      f l ≤ 1 ∧ (0 < m.t l (p 5) (p 0) (p 2) → f l ≤ 0) := by
    obtain ⟨t,k,hb,ht⟩ := h12 l hl
    have hu := (u l hl t k ht).1
    have hv := (v l hl t k ht).2
    unfold f
    generalize (t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4) = A at hu hb
    generalize (t 5 5 1 ||| t 5 5 4) = B at hv hb
    have hw := ht 5 0 2
    simp only [Nat.testBit_or,Nat.testBit_and] at hb
    cases ha : A.testBit k <;> cases hc : B.testBit k <;>
      simp [ha,hc] at hu hv hb <;> constructor
    all_goals first | linarith only [hu,hv] | intro pos; first | linarith only [hu,hv] | simp [hw pos] at hb
  have av : (∑ l, m.w l * f l) = 1 := by
    simp only [f,mul_add,Finset.sum_add_distrib,a,b]; norm_num
  obtain ⟨l,hl,hx⟩ := L2a_aux5 h h50 (p 2)
  linarith only [(bound l hl).2 hx,L2b_aux5 h.1 h.2.1 (fun i hi => (bound i hi).1) av l hl]

theorem L2b_aux304 (a b c d e f g h : Bool)
    (hb : ((h && (g || a || b || c || d || e || f)) ||
      (g && ((a && b && c && d) ||
          (a && b && c && e) ||
          (a && b && c && f) ||
          (a && b && d && e) ||
          (a && b && d && f) ||
          (a && b && e && f) ||
          (a && c && d && e) ||
          (a && c && d && f) ||
          (a && c && e && f) ||
          (a && d && e && f) ||
          (b && c && d && e) ||
          (b && c && d && f) ||
          (b && c && e && f) ||
          (b && d && e && f) ||
          (c && d && e && f)))) = false) :
    let n (x : Bool) : ℕ := if x then 1 else 0
    let s := n a + n b + n c + n d + n e + n f + 3 * n g
    s ≤ 6 ∧ (h = true → s = 0) := by
  revert a b c d e f g h
  decide +kernel

theorem L2b_aux305 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (p : Perm)
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ (656 : ℕ).testBit (bitIndex i k) = true))
    (h05 : 0 < P (p 0) (p 5)) (h0 : 0 < P (p 0) (p 0)) (h1 : 0 < P (p 1) (p 1))
    (h2 : 0 < P (p 2) (p 2)) (h3 : 0 < P (p 3) (p 3)) (h4 : 0 < P (p 4) (p 4))
    (h5 : 0 < P (p 5) (p 5)) : False := by
  have test := L2b_aux301 hp h p hs h0 h1 h2 h3 h4 h5
  obtain ⟨F0,_G0,a0,-,u0⟩ := L2b_aux302 h p 0 0 h0 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F1,_G1,a1,-,u1⟩ := L2b_aux302 h p 1 1 h1 0 2 3 5 1 4 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F2,_G2,a2,-,u2⟩ := L2b_aux302 h p 2 2 h2 0 1 4 5 2 3 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F3,_G3,a3,-,u3⟩ := L2b_aux302 h p 3 3 h3 0 1 4 5 3 2 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F4,_G4,a4,-,u4⟩ := L2b_aux302 h p 4 4 h4 0 2 3 5 4 1 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F5,_G5,a5,-,u5⟩ := L2b_aux302 h p 5 5 h5 1 2 3 4 5 0 (by unfold Function.Injective; decide +kernel)
  obtain ⟨F6,_G6,a6,-,u6⟩ := L2b_aux302 h p 0 5 h05 1 2 3 4 0 5 (by unfold Function.Injective; decide +kernel)
  let f (l : Slot) := F0 l + F1 l + F2 l + F3 l + F4 l + F5 l + 3 * F6 l
  have bound (l : Slot) (hl : 0 < m.w l) :
      f l ≤ 6 ∧ (0 < m.t l (p 0) (p 0) (p 5) → f l ≤ 0) := by
    obtain ⟨t,k,hb,ht⟩ := test l hl
    have v0 := (u0 l hl t k ht).1
    let l0 := t 0 0 1 ||| t 0 0 2 ||| t 0 0 3 ||| t 0 0 4
    have v1 := (u1 l hl t k ht).1
    let l1 := t 1 1 0 ||| t 1 1 2 ||| t 1 1 3 ||| t 1 1 5
    have v2 := (u2 l hl t k ht).1
    let l2 := t 2 2 0 ||| t 2 2 1 ||| t 2 2 4 ||| t 2 2 5
    have v3 := (u3 l hl t k ht).1
    let l3 := t 3 3 0 ||| t 3 3 1 ||| t 3 3 4 ||| t 3 3 5
    have v4 := (u4 l hl t k ht).1
    let l4 := t 4 4 0 ||| t 4 4 2 ||| t 4 4 3 ||| t 4 4 5
    have v5 := (u5 l hl t k ht).1
    let l5 := t 5 5 1 ||| t 5 5 2 ||| t 5 5 3 ||| t 5 5 4
    have v6 := (u6 l hl t k ht).1
    let l6 := t 0 5 1 ||| t 0 5 2 ||| t 0 5 3 ||| t 0 5 4
    change ((t 0 0 5 &&& (l6 ||| l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5)) |||
      (l6 &&& ((l0 &&& l1 &&& l2 &&& l3) |||
        (l0 &&& l1 &&& l2 &&& l4) |||
        (l0 &&& l1 &&& l2 &&& l5) |||
        (l0 &&& l1 &&& l3 &&& l4) |||
        (l0 &&& l1 &&& l3 &&& l5) |||
        (l0 &&& l1 &&& l4 &&& l5) |||
        (l0 &&& l2 &&& l3 &&& l4) |||
        (l0 &&& l2 &&& l3 &&& l5) |||
        (l0 &&& l2 &&& l4 &&& l5) |||
        (l0 &&& l3 &&& l4 &&& l5) |||
        (l1 &&& l2 &&& l3 &&& l4) |||
        (l1 &&& l2 &&& l3 &&& l5) |||
        (l1 &&& l2 &&& l4 &&& l5) |||
        (l1 &&& l3 &&& l4 &&& l5) |||
        (l2 &&& l3 &&& l4 &&& l5)))).testBit k = false at hb
    simp only [Nat.testBit_or,Nat.testBit_and] at hb
    have hh := L2b_aux304 (l0.testBit k) (l1.testBit k) (l2.testBit k) (l3.testBit k) (l4.testBit k) (l5.testBit k) (l6.testBit k) ((t 0 0 5).testBit k) hb
    let n (x : Bool) : ℕ := if x then 1 else 0
    let s := n (l0.testBit k) + n (l1.testBit k) + n (l2.testBit k) + n (l3.testBit k) +
      n (l4.testBit k) + n (l5.testBit k) + 3 * n (l6.testBit k)
    have hf : f l ≤ (s : ℝ) := by
      unfold f s
      push_cast
      have cr (b : Bool) : ((n b : ℕ) : ℝ) = if b then 1 else 0 := by cases b <;> simp [n]
      simp only [cr]
      unfold l0 l1 l2 l3 l4 l5 l6
      linarith only [v0,v1,v2,v3,v4,v5,v6]
    change s ≤ 6 ∧ ((t 0 0 5).testBit k = true → s = 0) at hh
    refine ⟨hf.trans (by exact_mod_cast hh.1), fun he => ?_⟩
    rwa [hh.2 (ht 0 0 5 he),Nat.cast_zero] at hf
  have av : (∑ l, m.w l * f l) = 6 := by
    have eq (l : Slot) : m.w l * (3 * F6 l) = 3 * (m.w l * F6 l) := by ring
    simp only [f,mul_add,eq,Finset.sum_add_distrib,← Finset.mul_sum,a0,a1,a2,a3,a4,a5,a6]
    norm_num
  obtain ⟨l,hl,hx⟩ := L2a_aux5 h h0 (p 5)
  linarith only [(bound l hl).2 hx,L2b_aux5 h.1 h.2.1 (fun i hi => (bound i hi).1) av l hl]

theorem L2b_aux306 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (x y : C) (one : ∀ z : C, x ≠ z →
      a.testBit (bitIndex (min x z) (max x z)) = true → z = y) :
    ∀ v, Edge P (p x) v → v = p y := by
  intro v he
  obtain ⟨z,rfl⟩ := p.surjective v
  have hn : x ≠ z := fun hz => he.1 (congrArg p hz)
  exact congrArg p (one z hn ((L2b_aux7 hp p a hs hn).mp he))

theorem L2b_aux307 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (x y u : C) (one : ∀ z : C, x ≠ z →
      a.testBit (bitIndex (min x z) (max x z)) = true → z = y)
    (bit : x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
      a.testBit (bitIndex (min x y) (max x y)) = true ∧
      a.testBit (bitIndex (min y u) (max y u)) = true) : 0 < P (p x) (p x) := by
  obtain ⟨h1,h2,h3,b1,b2⟩ := bit
  exact L2b_aux4 hp ((L2b_aux7 hp p a hs h1).mpr b1) (L2b_aux306 hp hs _ _ one)
    ((L2b_aux7 hp p a hs h2).mpr b2) (p.injective.ne h3)

theorem L2b_aux308 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 0 Q} P m) (s : Shape P 760) : False := by
  obtain ⟨p,hs⟩ := s
  have h5 := L2b_aux307 hp hs 5 0 4 (by decide) (by decide)
  obtain ⟨h2,h3⟩ := L2b_aux122 hp h p hs h5
  exact L2b_aux146 hp h p hs h2 h3 h5 h5

theorem L2b_aux309 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 1 Q} P m) (s : Shape P 662) : False := by
  obtain ⟨p,hs⟩ := s
  have h5 := L2b_aux307 hp hs 5 0 2 (by decide) (by decide)
  obtain ⟨h50,h05⟩ := L2b_aux3 hp (L2a_aux3 ((hs 0 5 (by decide)).mpr (by decide)))
    (L2b_aux306 hp hs 5 0 (by decide))
  exact L2b_aux303 hp h p hs h05 h50 h5

theorem L2b_aux310 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 2 Q} P m) (s : Shape P 692) : False := by
  obtain ⟨p,hs⟩ := s
  have h4 := L2b_aux307 hp hs 4 1 2 (by decide) (by decide)
  have h5 := L2b_aux307 hp hs 5 0 3 (by decide) (by decide)
  exact L2b_aux202 hp h p hs h4 h5 h4

theorem L2b_aux311 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 3 Q} P m) (s : Shape P 657) : False := by
  obtain ⟨p,hs⟩ := s
  have h4 := L2b_aux307 hp hs 4 1 0 (by decide) (by decide)
  have h5 := L2b_aux307 hp hs 5 0 1 (by decide) (by decide)
  obtain ⟨h2,h3⟩ := L2b_aux211 hp h p hs h4 h5
  have h0 : ¬ 0 < P (p 0) (p 0) := fun he => L2b_aux220 hp h p hs he h2 h3 h4 h5 h4
  have h1 : ¬ 0 < P (p 1) (p 1) := fun he => L2b_aux229 hp h p hs he h2 h3 h4 h5 h5
  exact L2b_aux238 hp h p hs h0 h1 h2 h3 h4 h5 h4

theorem L2b_aux312 {P : PairTable} {a : ℕ} (hp : Doubly P) {p : Perm}
    (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔ a.testBit (bitIndex i k) = true))
    (q : Perm) (hq : ∀ i k : C, i < k →
      a.testBit (bitIndex (min (q i) (q k)) (max (q i) (q k))) = a.testBit (bitIndex i k)) :
    ∀ i k : C, i < k → (Edge P ((q.trans p) i) ((q.trans p) k) ↔
      a.testBit (bitIndex i k) = true) := by
  intro i k hik
  exact (L2b_aux7 hp p a hs (q.injective.ne hik.ne)).trans (by rw [hq i k hik])

theorem L2b_aux313 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 4 Q} P m) (s : Shape P 920) : NoLoops P := by
  have pair (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (920 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0))
      (h4 : 0 < P (p 4) (p 4)) : False := by
    obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
    obtain ⟨h1,h5⟩ := L2b_aux256 hp h p hs h0 h2 h3 h4
    exact L2b_aux265 hp h p hs h0 h1 h2 h3 h4 h5 h0
  have first (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (920 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0)) : False := by
    obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
    have h5 : ¬ 0 < P (p 5) (p 5) :=
      pair _ (L2b_aux312 hp hs (Equiv.swap 4 5) (by decide +kernel)) h0
    exact L2b_aux274 hp h p hs h0 h2 h3 (pair p hs h0) h5 h0
  obtain ⟨p,hs⟩ := s
  intro x
  apply le_antisymm _ (hp.1 _ _)
  apply not_lt.mp
  obtain ⟨i,rfl⟩ := p.surjective x
  obtain ⟨h2,h3⟩ := L2b_aux247 hp h p hs
  let flip : Perm := (Equiv.swap 0 4).trans (Equiv.swap 1 5)
  fin_cases i
  · exact first p hs
  · exact first _ (L2b_aux312 hp hs (Equiv.swap 0 1) (by decide +kernel))
  · exact h2
  · exact h3
  · exact first _ (L2b_aux312 hp hs flip (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs (flip.trans (Equiv.swap 4 5)) (by decide +kernel))

theorem L2b_aux314 {P : PairTable} (hp : Doubly P) {x y : C} (e : Edge P x y)
    (alone : ∀ v, Edge P y v → v = x) (loop : 0 < P x x) : 0 < P y y := by
  obtain ⟨v,hv,he⟩ := L2b_aux2 hp loop _ e.1.symm
  by_cases h : y = v
  · rwa [← h] at he
  exact (hv (alone v ⟨h,add_pos_of_pos_of_nonneg he (hp.1 _ _)⟩)).elim

theorem L2b_aux315 {P : PairTable} {m : Mix} (hp : Doubly P)
    (h : Fits {Q | Candidate 5 Q} P m) (s : Shape P 656) : NoLoops P := by
  have first (p : Perm) (hs : ∀ i k : C, i < k → (Edge P (p i) (p k) ↔
      (656 : ℕ).testBit (bitIndex i k) = true)) (h0 : 0 < P (p 0) (p 0)) : False := by
    have e05 := (hs 0 5 (by decide)).mpr (by decide)
    have e14 := (hs 1 4 (by decide)).mpr (by decide)
    have e23 := (hs 2 3 (by decide)).mpr (by decide)
    have h05 := (L2b_aux3 hp e05 (L2b_aux306 hp hs 0 5 (by decide))).1
    have h5 := L2b_aux314 hp e05 (L2b_aux306 hp hs 5 0 (by decide)) h0
    have h1 : 0 < P (p 1) (p 1) := by
      by_contra hn
      exact L2b_aux292 hp h p hs h0 hn
        (fun hh => hn (L2b_aux314 hp (L2a_aux3 e14) (L2b_aux306 hp hs 1 4 (by decide)) hh)) h5 h0
    have h2 : 0 < P (p 2) (p 2) := by
      by_contra hn
      exact L2b_aux283 hp h p hs h0 hn
        (fun hh => hn (L2b_aux314 hp (L2a_aux3 e23) (L2b_aux306 hp hs 2 3 (by decide)) hh)) h5 h0
    have h4 := L2b_aux314 hp e14 (L2b_aux306 hp hs 4 1 (by decide)) h1
    have h3 := L2b_aux314 hp e23 (L2b_aux306 hp hs 3 2 (by decide)) h2
    exact L2b_aux305 hp h p hs h05 h0 h1 h2 h3 h4 h5
  obtain ⟨p,hs⟩ := s
  intro x
  apply le_antisymm _ (hp.1 _ _)
  apply not_lt.mp
  obtain ⟨i,rfl⟩ := p.surjective x
  fin_cases i
  · exact first p hs
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 1).trans (Equiv.swap 5 4)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 2).trans (Equiv.swap 5 3)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 3).trans (Equiv.swap 5 2)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs ((Equiv.swap 0 4).trans (Equiv.swap 5 1)) (by decide +kernel))
  · exact first _ (L2b_aux312 hp hs (Equiv.swap 0 5) (by decide +kernel))

theorem L2b {P : PairTable} {m : Mix} {j : ℕ} (hj : j < 6) (hp : Candidate j P)
    (h : Fits {Q | Candidate j Q} P m) : Candidate (j+1) P := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with hi | ⟨hs,hn⟩ | ⟨hs,hn⟩ | hd | ⟨hj',hs⟩ | ⟨hj',hs⟩ | ⟨hj',hs⟩ | ⟨hj',hs⟩
  · exact Or.inl hi
  · refine Or.inr (Or.inl ⟨hs,fun hl => ?_⟩)
    have eq : j = 5 := by omega
    subst j
    exact L2b_aux315 hp.1 h hs
  · refine Or.inr (Or.inr (Or.inl ⟨hs,fun hl => ?_⟩))
    by_cases he : 5 ≤ j
    · exact hn he
    have eq : j = 4 := by omega
    subst j
    exact L2b_aux313 hp.1 h hs
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · have eq : j = 0 := by omega
    subst j
    exact (L2b_aux308 hp.1 h hs).elim
  · by_cases he : j = 1
    · subst j; exact (L2b_aux309 hp.1 h hs).elim
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hs⟩)))))
  · by_cases he : j = 2
    · subst j; exact (L2b_aux310 hp.1 h hs).elim
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hs⟩))))))
  by_cases he : j = 3
  · subst j; exact (L2b_aux311 hp.1 h hs).elim
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,hs⟩))))))

def marked (a : ℕ) (i j : C) : Bool :=
  decide (i ≠ j) && a.testBit (bitIndex (min i j) (max i j))

set_option maxHeartbeats 2000000 in
theorem noThree :
    ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
    ∀ i j : C, marked a i j = true →
    ∀ k l : C, k ≠ i → k ≠ j → l ≠ i → l ≠ j → marked a k l = true →
    ∀ m r : C, m ≠ i → m ≠ j → m ≠ k → m ≠ l →
      r ≠ i → r ≠ j → r ≠ k → r ≠ l → marked a m r ≠ true := by
  decide +kernel

theorem insideNotPM {P : PairTable} (h : Inside P) : ¬ PM P := by
  obtain ⟨a, ha, p, hp⟩ := h
  rintro ⟨f, h1, h2, h3⟩
  let g := f.trans p.symm
  have mark (i j : C) (hne : i ≠ j) (hed : 0 < P (f i) (f j) + P (f j) (f i)) :
      marked a (g i) (g j) = true := by
    have ho (u : C) : p (g u) = f u := p.apply_symm_apply _
    rcases lt_or_gt_of_ne (g.injective.ne hne) with hl | hl
    · have hh := (hp _ _ hl).mp (by rw [ho, ho]; exact ⟨f.injective.ne hne, hed⟩)
      simp [marked, hl.ne, min_eq_left hl.le, max_eq_right hl.le, hh]
    · have hh := (hp _ _ hl).mp (by
        rw [ho, ho]
        exact ⟨f.injective.ne hne.symm, by rwa [add_comm]⟩)
      simp [marked, hl.ne', min_eq_right hl.le, max_eq_left hl.le, hh]
  apply noThree _ ha _ _ (mark 0 1 (by decide) h1) _ _ _ _ _ _ (mark 2 3 (by decide) h2)
    _ _ _ _ _ _ _ _ _ _ (mark 4 5 (by decide) h3) <;> exact g.injective.ne (by decide)

def leftTriple : Finset C := Finset.univ.filter fun i => i.val < 3

theorem crossLaw {P : PairTable} (hnn : Doubly P) (h : Across P) (hz : NoLoops P) :
    PM P ∧ ∃ B : Finset C, B.card = 3 ∧ Respects B P := by
  obtain ⟨a, ha, p, hp⟩ := h
  obtain ⟨across, e05, cases'⟩ := crossCodes _ ha
  have pm : PM P := by
    have e := ((hp 0 5 (by decide)).mpr e05).2
    rcases cases' with h | h
    · let f : C → C := ![0,5,1,4,2,3]
      have hin : Function.Injective f := by
        unfold Function.Injective f
        decide +kernel
      exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans p, e,
        ((hp 1 4 (by decide)).mpr h.1).2, ((hp 2 3 (by decide)).mpr h.2).2⟩
    · let f : C → C := ![0,5,1,3,2,4]
      have hin : Function.Injective f := by
        unfold Function.Injective f
        decide +kernel
      exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans p, e,
        ((hp 1 3 (by decide)).mpr h.1).2, ((hp 2 4 (by decide)).mpr h.2).2⟩
  refine ⟨pm, leftTriple.image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ p.injective]
    decide +kernel
  have mem (i : C) : p i ∈ leftTriple.image p ↔ i.val < 3 := by
    simp [Finset.mem_image, p.injective.eq_iff, leftTriple]
  intro i j hij
  obtain ⟨x, rfl⟩ := p.surjective i
  obtain ⟨y, rfl⟩ := p.surjective j
  rw [mem, mem]
  have hne : x ≠ y := by
    rintro rfl
    rw [hz] at hij
    exact lt_irrefl 0 hij
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := across _ _ hlt ((hp _ _ hlt).mp
      ⟨p.injective.ne hne, add_pos_of_pos_of_nonneg hij (hnn.1 _ _)⟩)
    simp [pm, h1.1, not_lt.mpr h1.2]
  · have h1 := across _ _ hlt ((hp _ _ hlt).mp
      ⟨p.injective.ne hne.symm, add_pos_of_nonneg_of_pos (hnn.1 _ _) hij⟩)
    simp [pm, h1.1, not_lt.mpr h1.2]

theorem L2c {P : PairTable} (hp : Candidate 6 P) :
    ((PM P ∧ Across P) ∨ (¬ PM P ∧ Inside P)) ∧
    (PM P → (∀ i, P i i = 0) ∧ ∃ B : Finset C, B.card = 3 ∧ Respects B P) := by
  have aux (ha : Across P) (hz : NoLoops P) :=
    And.intro (And.intro (crossLaw hp.1 ha hz).1 ha) (And.intro hz (crossLaw hp.1 ha hz).2)
  rcases hp.2 with hi | h | h | h | h | h | h | h
  · exact ⟨Or.inr ⟨insideNotPM hi, hi⟩, fun h => (insideNotPM hi h).elim⟩
  · have hw := aux ⟨656, by decide, h.1⟩ (h.2 le_rfl)
    exact ⟨Or.inl hw.1, fun _ => hw.2⟩
  · have hw := aux ⟨920, by decide, h.1⟩ (h.2 (by decide))
    exact ⟨Or.inl hw.1, fun _ => hw.2⟩
  · obtain ⟨⟨a, ha, hw⟩, hz⟩ := h
    have h1 := aux ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha), hw⟩ hz
    exact ⟨Or.inl h1.1, fun _ => h1.2⟩
  all_goals omega

-- Coprime periods let one bit position select both labelled graphs.
namespace D811
abbrev Step := ℕ × ℕ

def exchange (x : ℕ) (v : Step) : ℕ :=
  let t := (x ^^^ (x >>> v.1)) &&& v.2
  x ^^^ t ^^^ (t <<< v.1)

def run (s : List Step) (x : ℕ) := s.foldl exchange x
def legal (s : List Step) := ∀ v ∈ s, v.2 &&& (v.2 <<< v.1) = 0

-- Initially position a is the literal 15-bit graph a.
def full : ℕ := 2^32768 - 1
def col (d : ℕ) : ℕ := (full / (2^d + 1)) <<< d
def stride (i j : C) := 2 ^ bitIndex (min i j) (max i j)
def edgeCol (i j : C) : ℕ := if i = j then 0 else col (stride i j)

-- Swapping two edge coordinates is one simultaneous exchange.
def star (k : C) : List Step :=
  ([1,2,3,4,5] : List C).map fun i =>
    let d := stride 0 i
    let e := stride k i
    if i = k then (0,0) else (e-d, col d &&& (full ^^^ col e))

def orbit (l : List ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (l.foldr (fun a t => (1 <<< a) ||| t) 0)
    (fun _ x => ([1,2,3,4,5] : List C).foldl (fun y k => y ||| run (star k) y) x) 7

def reps : List ℕ := [0,1,3,36,7,35,37,44,60,120,616,632,5905,656,920,1880,1884,2012,4060]
def used := orbit reps
def major := orbit [656,920,1880,1884,2012,4060]
def minor := orbit [0,36,5905]
def exactM := orbit [656]

-- Bitonic sorting of just the occupancy column. A comparison at
-- distance d uses the layer width w to choose its direction.
def layer (w d x : ℕ) : Step :=
  let y := x >>> d
  (d, (full ^^^ col d) &&& (x ^^^ y) &&& (y ^^^ col w))

def packNet : List Step :=
  (Nat.rec (motive := fun _ => ℕ × List Step) (used, [])
    (fun j p => Nat.rec (motive := fun _ => ℕ × List Step) p
      (fun k q =>
        let v := layer (2^(j+1)) (2^(j-k)) q.1
        (exchange q.1 v, v :: q.2)) (j+1)) 15).2.reverse

def compact (x : ℕ) := run packNet (used &&& x)
def Z (i j : C) := compact (edgeCol i j)
def M := compact major
def S := compact minor
def E := compact exactM

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem checkStep : ∀ k : C, k ≠ 0 →
    (∀ v ∈ star k, v.2 &&& (v.2 <<< v.1) = 0) ∧
    run (star k) used = used ∧ run (star k) major = major ∧
    run (star k) minor = minor ∧ run (star k) exactM = exactM ∧
    ∀ i j : C, run (star k) (edgeCol (Equiv.swap 0 k i) (Equiv.swap 0 k j)) = edgeCol i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem checkStart : ∀ a ∈ reps, used.testBit a = true ∧
    (∀ i j, (edgeCol i j).testBit a = marked a i j) ∧
    major.testBit a = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
    minor.testBit a = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
    exactM.testBit a = decide (a = 656) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem checkPack : (∀ v ∈ packNet, v.2 &&& (v.2 <<< v.1) = 0) ∧
    run packNet used = 2^1241 - 1 := by
  decide +kernel

theorem carry (ls : List Step) (hd : legal ls) (n : ℕ) :
    ∃ r, ∀ x, (run ls x).testBit r = x.testBit n := by
  have one (d m u : ℕ) (h : m &&& (m <<< d) = 0) :
      ∃ v, ∀ x, (exchange x (d,m)).testBit v = x.testBit u := by
    have dis (j : ℕ) (hj : m.testBit j = true) : (m <<< d).testBit j = false := by
      have hh := congrArg (fun z : ℕ => z.testBit j) h
      simpa [Nat.testBit_and, hj] using hh
    by_cases l : m.testBit u = true
    · have b : m.testBit (d+u) = false := by
        apply Bool.eq_false_iff.mpr
        intro hu
        simpa [Nat.testBit_shiftLeft, l] using dis _ hu
      refine ⟨d+u, fun x => ?_⟩
      simp [exchange, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, l, b]
      cases x.testBit u <;> cases x.testBit (d+u) <;> decide
    by_cases r : (m <<< d).testBit u = true
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at r
      have := of_decide_eq_true r.1
      have h0 := dis _ r.2
      rw [Nat.testBit_shiftLeft] at h0
      refine ⟨u-d, fun x => ?_⟩
      simp only [exchange, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.testBit_shiftRight, r.2, show d + (u-d) = u by omega]
      cases h1 : decide (u-d ≥ d) <;> cases h2 : m.testBit (u-d-d) <;>
        simp [h1, h2] at h0 ⊢
    refine ⟨u, fun x => ?_⟩
    rw [Nat.testBit_shiftLeft] at r
    cases h1 : decide (u ≥ d) <;> cases h2 : m.testBit (u-d) <;>
      simp [exchange, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, l, h1, h2] at r ⊢
  induction ls generalizing n with
  | nil => exact ⟨n, fun _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨t, ht⟩ := one v.1 v.2 n (hd v (by simp))
    obtain ⟨r, hr⟩ := ih (fun w hw => hd w (List.mem_cons_of_mem _ hw)) t
    exact ⟨r, fun x => (hr (exchange x v)).trans (ht x)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rank (a : ℕ) (ha : a ∈ reps) (g : Perm) :
    ∃ n : Fin 1241, (∀ i j, (Z i j).testBit n.val = marked a (g i) (g j)) ∧
      M.testBit n.val = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
      S.testBit n.val = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
      E.testBit n.val = decide (a = 656) := by
  let ok := fun f : Perm => ∃ n, used.testBit n = true ∧
    (∀ i j, (edgeCol i j).testBit n = marked a (f i) (f j)) ∧
    major.testBit n = decide (a ∈ ([656,920,1880,1884,2012,4060] : List ℕ)) ∧
    minor.testBit n = decide (a ∈ ([0,36,5905] : List ℕ)) ∧
    exactM.testBit n = decide (a = 656)
  have shift (f : Perm) (k : C) (hk : k ≠ 0) (hf : ok f) : ok (f * Equiv.swap 0 k) := by
    obtain ⟨n, hu, hn, hm, hs, he⟩ := hf
    obtain ⟨valid, cu, cm, cs, ce, hh⟩ := checkStep k hk
    obtain ⟨r, hr⟩ := carry (star k) valid n
    refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← cu, hr, hu]
    · intro i j
      rw [← hh i j, hr]
      exact hn _ _
    · rw [← cm, hr, hm]
    · rw [← cs, hr, hs]
    · rw [← ce, hr, he]
  have h : ok g := by
    induction g using Equiv.Perm.swap_induction_on' with
    | one => exact ⟨a, checkStart a ha⟩
    | mul_swap f x y hxy ih =>
      by_cases hx : x = 0
      · subst x
        exact shift f y hxy.symm ih
      by_cases hy : y = 0
      · subst y
        rw [Equiv.swap_comm]
        exact shift f x hx ih
      have t := shift _ y hy (shift _ x hx (shift f y hy ih))
      have hs : Equiv.swap 0 y * Equiv.swap 0 x * Equiv.swap 0 y = Equiv.swap x y := by
        rw [Equiv.swap_comm 0 x, Equiv.swap_mul_swap_mul_swap hx hxy, Equiv.swap_comm y x]
      rwa [mul_assoc f, mul_assoc f, hs] at t
  obtain ⟨n, hu, hn, hm, hs, he⟩ := h
  obtain ⟨r, hr⟩ := carry packNet checkPack.1 n
  have bound : r < 1241 := by
    have aux (w i : ℕ) (h : (2^w-1 : ℕ).testBit i = true) : i < w := by
      rw [Nat.testBit_two_pow_sub_one] at h
      exact of_decide_eq_true h
    exact aux 1241 r ((congrArg (fun z : ℕ => z.testBit r) checkPack.2.symm).trans
      ((hr used).trans hu))
  have zip (x : ℕ) : (compact x).testBit r = x.testBit n := by
    rw [compact, hr, Nat.testBit_and, hu, Bool.true_and]
  exact ⟨⟨r,bound⟩, fun i j => (zip (edgeCol i j)).trans (hn i j), (zip major).trans hm,
    (zip minor).trans hs, (zip exactM).trans he⟩

abbrev Graph := C → C → ℕ
structure Board where
  edge : Graph
  pm : ℕ

def grid (d x : ℕ) := Nat.rec (motive := fun _ => ℕ) (x % 2^d)
  (fun k f => f ||| (f <<< (2^k * d))) 11
def allBits := (2^(1241*1242) - 1) &&& grid 1242 (2^1241 - 1)
def second (d : ℕ) : Board := ⟨fun i j => grid d (Z i j), grid d M⟩
def anchor (u a : ℕ) : Board :=
  ⟨fun i j => if marked a i j then u else 0, if a = 5905 then 0 else u⟩
def seeds : List ℕ := [656,920,1880,1884,2012,4060,5905]

-- Equal-cardinality cuts used for the three projections.
def cuts (a : ℕ) : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(24,20),(10,24),(6,20),(35,35),(13,13),(1,1),(28,28),(39,53),(43,39),(43,57),(50,50)] else
    if a = 920 then [(56,11),(52,7),(46,60),(25,52),(18,3),(41,7),(56,21),(56,38),(15,29),(11,37),(3,17),(11,38),(25,7),(26,52),(34,48),(42,7),(56,22),(60,45)] else
    if a = 1880 then [(38,56),(22,56),(11,56),(25,7),(44,7),(50,7),(56,38),(37,41),(7,25),(7,41),(7,52),(22,26),(56,13),(56,19)] else
    if a = 1884 then [(38,56),(22,56),(52,7),(50,7),(56,37),(49,7),(14,56),(58,43),(39,43),(36,9),(54,27),(48,17),(34,34),(61,31),(7,25),(7,41),(7,49),(20,5),(20,24),(26,7),(29,29),(32,2),(46,15),(56,11),(56,13),(56,14)] else
    if a = 2012 then [(38,56),(52,7),(56,11),(41,7),(42,7),(22,56),(14,56),(7,25),(7,41),(7,49),(56,21),(56,22)] else
    if a = 4060 then [(37,56),(41,7),(22,56),(52,7),(14,56),(42,7),(24,17),(43,58),(48,20),(5,20),(7,26),(7,41),(7,49),(43,15),(46,39),(56,11),(56,21),(56,22)] else
    [(60,60),(16,16),(59,59),(3,3),(4,4),(47,47)]
def more (a : ℕ) : List (ℕ × ℕ) :=
    if a = 656 then [(62,62),(33,33),(31,31),(47,47),(59,59),(35,28),(22,41),(37,26)] else
    if a = 920 then [(15,15),(44,19),(28,35),(60,60),(39,51),(19,44)] else
    if a = 1880 then [(61,61),(59,59),(25,38),(41,22),(22,41),(49,14),(44,19),(10,10),(33,33),(20,20),(3,40)] else
    if a = 1884 then [(50,13),(37,26),(26,37),(42,21),(25,38),(43,43),(29,29),(54,43),(20,9)] else
    if a = 2012 then [(38,25),(37,26),(19,44),(28,35),(41,22),(59,59),(31,31)] else
    if a = 4060 then [(42,21),(52,11),(25,38),(19,44),(22,41),(37,26)] else
    [(55,55),(31,31),(61,61),(47,47),(59,59),(62,62)]
def rainbow : List (C × C × C × C × C × C) :=
    [(0,1,2,3,4,5),(0,1,2,4,3,5),(0,1,2,5,3,4),(0,1,3,4,2,5),(0,1,3,5,2,4),(0,1,4,5,2,3),
    (0,2,1,3,4,5),(0,2,1,4,3,5),(0,2,1,5,3,4),(0,2,3,4,1,5),(0,2,3,5,1,4),(0,2,4,5,1,3),
    (0,3,1,2,4,5),(0,3,1,4,2,5),(0,3,1,5,2,4),(0,3,2,4,1,5),(0,3,2,5,1,4),(0,3,4,5,1,2),
    (0,4,1,2,3,5),(0,4,1,3,2,5),(0,4,1,5,2,3),(0,4,2,3,1,5),(0,4,2,5,1,3),(0,4,3,5,1,2),
    (0,5,1,2,3,4),(0,5,1,3,2,4),(0,5,1,4,2,3),(0,5,2,3,1,4),(0,5,2,4,1,3),(0,5,3,4,1,2),
    (1,2,0,3,4,5),(1,2,0,4,3,5),(1,2,0,5,3,4),(1,2,3,4,0,5),(1,2,3,5,0,4),(1,2,4,5,0,3),
    (1,3,0,2,4,5),(1,3,0,4,2,5),(1,3,0,5,2,4),(1,3,2,4,0,5),(1,3,2,5,0,4),(1,3,4,5,0,2),
    (1,4,0,2,3,5),(1,4,0,3,2,5),(1,4,0,5,2,3),(1,4,2,3,0,5),(1,4,2,5,0,3),(1,4,3,5,0,2),
    (1,5,0,2,3,4),(1,5,0,3,2,4),(1,5,0,4,2,3),(1,5,2,3,0,4),(1,5,2,4,0,3),(1,5,3,4,0,2),
    (2,3,0,1,4,5),(2,3,0,4,1,5),(2,3,0,5,1,4),(2,3,1,4,0,5),(2,3,1,5,0,4),(2,3,4,5,0,1),
    (2,4,0,1,3,5),(2,4,0,3,1,5),(2,4,0,5,1,3),(2,4,1,3,0,5),(2,4,1,5,0,3),(2,4,3,5,0,1),
    (2,5,0,1,3,4),(2,5,0,3,1,4),(2,5,0,4,1,3),(2,5,1,3,0,4),(2,5,1,4,0,3),(2,5,3,4,0,1),
    (3,4,0,1,2,5),(3,4,0,2,1,5),(3,4,0,5,1,2),(3,4,1,2,0,5),(3,4,1,5,0,2),(3,4,2,5,0,1),
    (3,5,0,1,2,4),(3,5,0,2,1,4),(3,5,0,4,1,2),(3,5,1,2,0,4),(3,5,1,4,0,2),(3,5,2,4,0,1),
    (4,5,0,1,2,3),(4,5,0,2,1,3),(4,5,0,3,1,2),(4,5,1,2,0,3),(4,5,1,3,0,2),(4,5,2,3,0,1)]
def splits : List ℕ := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49]

def scan {α : Type} (s : List α) (f : α → ℕ) := s.foldr (fun v y => f v ||| y) 0
def six (f : C → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5
def inv (u x : ℕ) := u ^^^ x
def support (u : ℕ) (X : Board) : Graph := fun i j =>
  if i = j then inv u X.pm else X.edge i j
def cand (u : ℕ) (X Y Z : Board) : Graph := fun i j =>
  support u X i j &&& six (fun k => support u Y i k &&& support u Z j k)
def escape (v : Step) (G : Graph) :=
  six fun i => if v.1.testBit i.val then
    six (fun j => if v.2.testBit j.val then 0 else G i j) else 0
def possible (u : ℕ) (l : List Step) (G : Graph) : Graph := fun i j =>
  G i j &&& inv u (scan l fun v =>
    if v.1.testBit i.val || !(v.2.testBit j.val) then 0 else inv u (escape v G))
def miss (u : ℕ) (l : List Step) (X Y Z : Board) :=
  let H := possible u l (cand u X Y Z)
  six fun i => six fun j => X.edge i j &&& inv u (H i j ||| H j i)
def clash (X Y Z : Board) := scan rainbow fun v =>
  X.edge v.1 v.2.1 &&& Y.edge v.2.2.1 v.2.2.2.1 &&& Z.edge v.2.2.2.2.1 v.2.2.2.2.2
def reject (u a : ℕ) (X Y Z : Board) :=
  clash X Y Z ||| miss u (cuts a) X Y Z ||| miss u (more a) Y X Z ||| miss u (more a) Z X Y

def wrong (u v : ℕ) (X : Board) :=
  six fun i => six fun j =>
    X.edge i j &&& (if v.testBit i.val = v.testBit j.val then X.pm else inv u X.pm)
def common (u : ℕ) (X Y Z : Board) :=
  scan splits fun v => inv u (wrong u v X ||| wrong u v Y ||| wrong u v Z)
def outside (u : ℕ) (X Y Z : Board) :=
  six fun i => six fun j => (Y.edge i j ||| Z.edge i j) &&& inv u (X.edge i j)
def bridge (u : ℕ) (X Y Z : Board) :=
  six fun i => six fun j => six fun k =>
    X.edge i j &&& Y.edge i k &&& Z.edge j k &&& inv u (X.edge i k)
def goal (u a s t e : ℕ) (X Y Z : Board) :=
  if a = 5905 then
    Y.pm ||| Z.pm ||| inv u (bridge u X Y Z ||| (s &&& t &&& outside u X Y Z))
  else
    (Y.pm ^^^ Z.pm) &&& common u X Y Z &&& (if a = 656 then inv u e ||| t else u)

def audit (u a s t e : ℕ) (X Y Z : Board) :=
  u &&& inv u (reject u a X Y Z) &&& inv u (goal u a s t e X Y Z)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem checked (a : ℕ) (ha : a ∈ seeds) :
    audit allBits a (grid 1241 S) (grid 1242 S) (grid 1241 E)
      (anchor allBits a) (second 1241) (second 1242) = 0 := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def vertices (v : ℕ) := Finset.univ.filter fun i : C => v.testBit i.val = true

theorem sizes (a : ℕ) (ha : a ∈ seeds) :
    (∀ v ∈ cuts a, (vertices v.1).card = (vertices v.2).card) ∧
    (∀ v ∈ more a, (vertices v.1).card = (vertices v.2).card) := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem scanBit {α : Type} (l : List α) (f : α → ℕ) (n : ℕ) :
    (scan l f).testBit n = true ↔ ∃ v ∈ l, (f v).testBit n = true := by
  unfold scan
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

theorem sixBit (f : C → ℕ) (n : ℕ) :
    (six f).testBit n = true ↔ ∃ i, (f i).testBit n = true := by
  simp only [six, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h) <;> exact ⟨_, h⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi <;> tauto

variable {u n : ℕ} {P Q R : PairTable} {X Y Z' : Board} {g : Perm}

theorem invBit (hu : u.testBit n = true) (x : ℕ) :
    (inv u x).testBit n = true ↔ ¬ x.testBit n = true := by
  rw [inv, Nat.testBit_xor, hu]
  cases x.testBit n <;> decide

-- If a positive entry enters a square submatrix through its columns,
-- a positive entry must also leave it through its rows.
theorem leak (hp : Doubly P) (g : Perm) {s t : Finset C} (hst : s.card = t.card)
    {i j : C} (h : 0 < P (g i) (g j)) (hi : i ∉ s) (hj : j ∈ t) :
    ∃ x ∈ s, ∃ y ∉ t, 0 < P (g x) (g y) := by
  by_contra! hn
  let f (x y : C) := P (g x) (g y)
  have row (x : C) (hx : x ∈ s) : ∑ y ∈ t, f x y = 1 := by
    calc
      _ = ∑ y, f x y := Finset.sum_subset (Finset.subset_univ t) fun y _ hy =>
        le_antisymm (hn x hx y hy) (hp.1 _ _)
      _ = 1 := (Equiv.sum_comp g (P (g x))).trans (hp.2.1 _)
  have col (y : C) : f i y + (∑ x ∈ s, f x y) ≤ 1 := by

    calc
      _ = ∑ x ∈ insert i s, f x y := by rw [Finset.sum_insert hi]
      _ ≤ ∑ x, f x y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => hp.1 _ _)
      _ = 1 := (Equiv.sum_comp g (fun x => P x (g y))).trans (hp.2.2 _)
  have hpos : 0 < ∑ y ∈ t, f i y := Finset.sum_pos' (fun _ _ => hp.1 _ _) ⟨j,hj,h⟩
  have hle := Finset.sum_le_sum (s := t) fun y _ => col y
  have heq : (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ _ ∈ s, (1 : ℝ) := Finset.sum_congr rfl row
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := t) (t := s), heq,
    Finset.sum_const, Finset.sum_const, hst] at hle
  exact (not_lt_of_ge hle) (lt_add_of_pos_left _ hpos)

structure Reads (n : ℕ) (g : Perm) (P : PairTable) (X : Board) : Prop where
  edge : ∀ i j, (X.edge i j).testBit n = true ↔ Edge P (g i) (g j)
  pm : X.pm.testBit n = true ↔ PM P

theorem Reads.pos (h : Reads n g P X) (hu : u.testBit n = true)
    (hp : Candidate 6 P) {i j} (hij : 0 < P (g i) (g j)) :
    (support u X i j).testBit n = true ∧ (support u X j i).testBit n = true := by
  unfold support
  by_cases hne : i = j
  · subst j
    have hn : ¬ PM P := fun hm => (ne_of_gt hij) (((L2c hp).2 hm).1 _)
    rw [if_pos rfl, invBit hu, h.pm]
    exact ⟨hn,hn⟩
  rw [if_neg hne, if_neg (Ne.symm hne), h.edge, h.edge]
  exact ⟨⟨g.injective.ne hne, add_pos_of_pos_of_nonneg hij (hp.1.1 _ _)⟩,
    ⟨g.injective.ne (Ne.symm hne), add_pos_of_nonneg_of_pos (hp.1.1 _ _) hij⟩⟩

theorem feasible (hu : u.testBit n = true) (r : Reads n g P X) (hp : Doubly P)
    (Y Z : Board) (l : List Step)
    (hl : ∀ v ∈ l, (vertices v.1).card = (vertices v.2).card)
    (hc : ∀ i j, 0 < P (g i) (g j) → (cand u X Y Z i j).testBit n = true) :
    ¬ (miss u l X Y Z).testBit n = true := by
  have good (i j) (hij : 0 < P (g i) (g j)) :
      (possible u l (cand u X Y Z) i j).testBit n = true := by
    rw [possible, Nat.testBit_and, Bool.and_eq_true, invBit hu, scanBit]
    refine ⟨hc i j hij, ?_⟩
    rintro ⟨v,hv,hv'⟩
    by_cases hi : v.1.testBit i.val = true
    · simp [hi] at hv'
    by_cases hj : v.2.testBit j.val = true
    · simp [hi, hj] at hv'
      apply (invBit hu _).mp hv'
      obtain ⟨x,hx,y,hy,hxy⟩ := leak hp g (hl v hv) hij (by simp [vertices,hi])
        (by simp [vertices,hj])
      simp only [vertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [escape, sixBit]
      refine ⟨x, ?_⟩
      rw [if_pos hx, sixBit]
      exact ⟨y, by rw [if_neg hy]; exact hc x y hxy⟩
    · simp [hj] at hv'
  simp only [miss, sixBit, Nat.testBit_and, Bool.and_eq_true, r.edge, invBit hu,
    Nat.testBit_or, Bool.or_eq_true]
  rintro ⟨i,j,he,hno⟩
  apply hno
  rcases lt_or_ge 0 (P (g i) (g j)) with h|h
  · exact Or.inl (good i j h)
  exact Or.inr (good j i (by linarith only [he.2,h]))

def perm6 (v : C × C × C × C × C × C) : C → C :=
  ![v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2]

theorem safe (hx : Reads n g P X) (hy : Reads n g Q Y) (hz : Reads n g R Z')
    (h : Compatible P Q R) : ¬ (clash X Y Z').testBit n = true := by
  have ok : ∀ v ∈ rainbow, ∀ i j, perm6 v i = perm6 v j → i = j := by decide +kernel
  simp only [clash, scanBit, Nat.testBit_and, Bool.and_eq_true, hx.edge, hy.edge, hz.edge]
  rintro ⟨v,hv,⟨hx',hy'⟩,hz'⟩
  have hin : Function.Injective (perm6 v) := fun _ _ he => ok v hv _ _ he
  exact h ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin)).trans g, hx',hy',hz'⟩

theorem witness {f : C → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ) (fun i _ => hf i)).mp hs
  exact ⟨i,hi⟩

theorem entered {i : C} {f : C → ℝ} (hf : ∀ i, 0 ≤ f i) (hi : 0 < f i) :
    0 < ∑ i, f i := Finset.sum_pos' (fun j _ => hf j) ⟨i, Finset.mem_univ i, hi⟩

theorem live (hu : u.testBit n = true) {a : ℕ} (ha : a ∈ seeds)
    {T : Cube} (h : Admissible {Q | Candidate 6 Q} T)
    (p : Reads n g (xy T) X) (q : Reads n g (xz T) Y) (r : Reads n g (yz T) Z') :
    ¬ (reject u a X Y Z').testBit n = true := by
  have cell (i j k : C) (ht : 0 < T (g i) (g j) (g k)) :
      (cand u X Y Z' i j).testBit n = true ∧
      (cand u Y X Z' i k).testBit n = true ∧
      (cand u Z' X Y j k).testBit n = true := by
    have x := p.pos hu h.2.1 (i := i) (j := j)
      (entered (fun t => h.1 (g i) (g j) t) ht)
    have y := q.pos hu h.2.2.1 (i := i) (j := k)
      (entered (fun t => h.1 (g i) t (g k)) ht)
    have z := r.pos hu h.2.2.2.1 (i := j) (j := k)
      (entered (fun t => h.1 t (g j) (g k)) ht)
    simp only [cand, Nat.testBit_and, Bool.and_eq_true, sixBit]
    exact ⟨⟨x.1,k,y.1,z.1⟩, ⟨y.1,j,x.1,z.2⟩, z.1,i,x.2,y.2⟩
  simp only [reject, Nat.testBit_or, Bool.or_eq_true, not_or]
  obtain ⟨l,m⟩ := sizes a ha
  refine ⟨⟨⟨safe p q r h.2.2.2.2, feasible hu p h.2.1.1 Y Z' _ l ?_⟩,
    feasible hu q h.2.2.1.1 X Z' _ m ?_⟩, feasible hu r h.2.2.2.1.1 X Y _ m ?_⟩
  · intro i j hij
    obtain ⟨k,hk⟩ := witness (fun t => h.1 (g i) (g j) t) hij
    obtain ⟨w,rfl⟩ := g.surjective k
    exact (cell i j w hk).1
  · intro i k hik
    obtain ⟨j,hj⟩ := witness (fun t => h.1 (g i) t (g k)) hik
    obtain ⟨w,rfl⟩ := g.surjective j
    exact (cell i w k hj).2.1
  · intro j k hjk
    obtain ⟨i,hi⟩ := witness (fun t => h.1 t (g j) (g k)) hjk
    obtain ⟨w,rfl⟩ := g.surjective i
    exact (cell w j k hi).2.2

theorem respects (hu : u.testBit n = true) (hp : Candidate 6 P)
    (p : Reads n g P X) (v : ℕ) (h : ¬ (wrong u v X).testBit n = true) :
    Respects ((vertices v).image g) P := by
  intro x y hxy
  obtain ⟨i,rfl⟩ := g.surjective x
  obtain ⟨j,rfl⟩ := g.surjective y
  have mem (k : C) : g k ∈ (vertices v).image g ↔ v.testBit k.val = true := by
    simp [vertices, Finset.mem_image, g.injective.eq_iff]
  rw [mem, mem, ← Bool.eq_iff_iff]
  by_cases he : i = j
  · subst j
    have hn : ¬ PM P := fun hm => (ne_of_gt hxy) (((L2c hp).2 hm).1 _)
    simp [hn]
  have e : Edge P (g i) (g j) := ⟨g.injective.ne he, add_pos_of_pos_of_nonneg hxy (hp.1.1 _ _)⟩
  simp only [wrong, sixBit, Nat.testBit_and, Bool.and_eq_true, p.edge, not_exists] at h
  have hh := fun ht => h i j ⟨e,ht⟩
  by_cases hs : v.testBit i.val = v.testBit j.val
  · rw [if_pos hs, p.pm] at hh
    exact ⟨fun _ => hh, fun _ => hs⟩
  rw [if_neg hs, invBit hu, p.pm] at hh
  simp [hs,not_not.mp hh]

def cutLaw (P Q R : PairTable) :=
  ∃ F : Finset C, F.card = 3 ∧ Respects F P ∧ Respects F Q ∧ Respects F R
def result (a : ℕ) (P Q R : PairTable) :=
  (a ≠ 5905 → (PM R ↔ ¬ PM Q) ∧ cutLaw P Q R ∧ (a = 656 → Shape Q 656 → Small R)) ∧
  (a = 5905 → ¬ PM Q → ¬ PM R →
    (Small Q → Small R → ∀ i j, Edge Q i j ∨ Edge R i j → Edge P i j) ∧
    (∀ i j k, Edge P i j → Edge Q i k → Edge R j k → Edge P i k))

theorem conclude (hu : u.testBit n = true) {a s t e : ℕ} (ha : a ∈ seeds)
    {T : Cube} (h : Admissible {Q | Candidate 6 Q} T)
    (p : Reads n g (xy T) X) (q : Reads n g (xz T) Y) (r : Reads n g (yz T) Z')
    (hs : s.testBit n = true ↔ Small (xz T)) (ht : t.testBit n = true ↔ Small (yz T))
    (he : Shape (xz T) 656 → e.testBit n = true)
    (zero : audit u a s t e X Y Z' = 0) : result a (xy T) (xz T) (yz T) := by
  have yes : (goal u a s t e X Y Z').testBit n = true := by
    have hz : ¬ (audit u a s t e X Y Z').testBit n = true := by simp [zero]
    rw [audit, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
      invBit hu, invBit hu] at hz
    exact Classical.byContradiction fun hn => hz ⟨⟨hu,live hu ha h p q r⟩,hn⟩
  constructor
  · intro hn
    rw [goal, if_neg hn, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and,
      Bool.and_eq_true] at yes
    refine ⟨?_, ?_, ?_⟩
    · have hy := yes.1.1
      rw [Nat.testBit_xor] at hy
      rw [← r.pm, ← q.pm]
      exact (by decide : ∀ x y : Bool, (x ^^ y) = true → (y = true ↔ ¬ x = true)) _ _ hy
    · have hy := yes.1.2
      simp only [common, scanBit, invBit hu, Nat.testBit_or, Bool.or_eq_true, not_or] at hy
      obtain ⟨v,hv,⟨h1,h2⟩,h3⟩ := hy
      have size : ∀ v ∈ splits, (vertices v).card = 3 := by decide +kernel
      exact ⟨_, (Finset.card_image_of_injective _ g.injective).trans (size v hv),
        respects hu h.2.1 p v h1, respects hu h.2.2.1 q v h2, respects hu h.2.2.2.1 r v h3⟩
    · intro h1 h2
      have h3 := yes.2
      rw [if_pos h1, Nat.testBit_or, Bool.or_eq_true, invBit hu, ht] at h3
      exact h3.resolve_left (fun h => h (he h2))
  intro h1 hq hr
  rw [goal, if_pos h1] at yes
  simp only [Nat.testBit_or, Bool.or_eq_true, q.pm, r.pm, hq, hr, false_or, invBit hu,
    Nat.testBit_and, Bool.and_eq_true, hs, ht, not_or] at yes
  constructor
  · intro h2 h3 i j hij
    obtain ⟨x,rfl⟩ := g.surjective i
    obtain ⟨y,rfl⟩ := g.surjective j
    by_contra hno
    apply yes.2
    refine ⟨⟨h2,h3⟩, ?_⟩
    simp only [outside, sixBit, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
      Bool.or_eq_true, q.edge, r.edge, invBit hu, p.edge]
    exact ⟨x,y,hij,hno⟩
  intro i j k hij hik hjk
  obtain ⟨x,rfl⟩ := g.surjective i
  obtain ⟨y,rfl⟩ := g.surjective j
  obtain ⟨z,rfl⟩ := g.surjective k
  by_contra hno
  apply yes.1
  simp only [bridge, sixBit, Nat.testBit_and, Bool.and_eq_true, p.edge, q.edge,
    r.edge, invBit hu]
  exact ⟨x,y,z,⟨⟨hij,hik⟩,hjk⟩,hno⟩

-- Address both periods by solving the two congruences directly.
def atRank (n d i : ℕ) := i < d ∧ ∃ k < 2^11, n = k * d + i

theorem readGrid {d i : ℕ} (h : atRank n d i) (x : ℕ) :
    (grid d x).testBit n = x.testBit i := by
  obtain ⟨hi,b,hb,rfl⟩ := h
  let w := Nat.rec (motive := fun _ => ℕ) (x % 2^d)
    (fun k f => f ||| (f <<< (2^k * d)))
  have aux (k : ℕ) : w k < 2^(2^k * d) ∧
      ∀ j < 2^k, (w k).testBit (j*d+i) = x.testBit i := by
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      intro j hj
      have : j = 0 := by omega
      simp [this, w, Nat.testBit_mod_two_pow, hi]
    | succ k ih =>
      have e : w (k+1) = w k ||| (w k <<< (2^k*d)) := rfl
      rw [e, pow_succ 2 k, Nat.mul_two, Nat.add_mul]
      refine ⟨Nat.or_lt_two_pow (lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide)
        (by omega))) (Nat.shiftLeft_lt ih.1), ?_⟩
      intro j hj
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      rcases lt_or_ge j (2^k) with h|h
      · have hs := Nat.mul_le_mul_right d h
        rw [Nat.succ_mul] at hs
        simp [ih.2 j h, show ¬ j*d+i ≥ 2^k*d by omega]
      have hs := Nat.mul_le_mul_right d h
      have he : 2^k*d ≤ j*d+i := by omega
      have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide) he))
      have heq : j*d+i-2^k*d = (j-2^k)*d+i := by rw [Nat.mul_sub_right_distrib]; omega
      rw [hz, heq, ih.2 _ (by omega)]
      simp [he]
  exact (aux 11).2 b hb

theorem address (q r : Fin 1241) : ∃ n, allBits.testBit n = true ∧
    atRank n 1241 q.val ∧ atRank n 1242 r.val := by
  suffices ∃ n, n < 1241 * 1242 ∧ atRank n 1241 q.val ∧ atRank n 1242 r.val by
    obtain ⟨n,hn,hq,hr⟩ := this
    refine ⟨n,?_,hq,hr⟩
    rw [allBits, Nat.testBit_and, readGrid hr, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hn, decide_eq_true r.isLt]
    rfl
  have := q.isLt
  have := r.isLt
  by_cases h : r.val ≤ q.val
  · exact ⟨(q.val-r.val)*1241+q.val, by omega, ⟨q.isLt, q.val-r.val, by norm_num; omega, rfl⟩,
      by omega, q.val-r.val, by norm_num; omega, by omega⟩
  exact ⟨(q.val+1242-r.val)*1241+q.val, by omega,
    ⟨q.isLt, q.val+1242-r.val, by norm_num; omega, rfl⟩,
    by omega, q.val+1241-r.val, by norm_num; omega, by omega⟩

theorem shapeEdge {a : ℕ} (h : ∀ i j : C, i < j →
    (Edge P (g i) (g j) ↔ a.testBit (bitIndex i j) = true)) (i j : C) :
    Edge P (g i) (g j) ↔ marked a i j = true := by
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · simp [marked, h _ _ hlt, hlt.ne, min_eq_left hlt.le, max_eq_right hlt.le]
  · simp [marked, Edge]
  have e : Edge P (g i) (g j) ↔ Edge P (g j) (g i) := by
    unfold Edge
    rw [ne_comm, add_comm]
  rw [e]
  simp [marked, h _ _ hgt, hgt.ne', min_eq_right hgt.le, max_eq_left hgt.le]

theorem smallNo (h : Small P) : ¬ PM P := by
  apply insideNotPM
  rcases h with h|h|h
  · exact ⟨0, by decide, h⟩
  · exact ⟨36, by decide, h⟩
  · exact ⟨5905, by decide, h⟩

theorem matching (h : Shape P 656) : PM P := by
  obtain ⟨g,hg⟩ := h
  let f : C → C := ![0,5,1,4,2,3]
  have hin : Function.Injective f := by unfold Function.Injective f; decide +kernel
  exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)).trans g,
    ((hg 0 5 (by decide)).mpr (by decide)).2, ((hg 1 4 (by decide)).mpr (by decide)).2,
    ((hg 2 3 (by decide)).mpr (by decide)).2⟩

def asRank (g : Perm) (P : PairTable) (q : Fin 1241) :=
  ∀ d n, atRank n d q.val → Reads n g P (second d) ∧
    ((grid d S).testBit n = true ↔ Small P) ∧ (Shape P 656 → (grid d E).testBit n = true)

theorem locate (g : Perm) (hp : Candidate 6 P) : ∃ q, asRank g P q := by
  have put (a : ℕ) (ha : a ∈ reps) (h : Shape P a)
      (hm : PM P ↔ a ∈ ([656,920,1880,1884,2012,4060] : List ℕ))
      (hs : Small P ↔ a ∈ ([0,36,5905] : List ℕ)) (he : Shape P 656 → a = 656) :
      ∃ q, asRank g P q := by
    obtain ⟨f,hf⟩ := h
    obtain ⟨q,hq,m,s,e⟩ := rank a ha (g.trans f.symm)
    refine ⟨q, ?_⟩
    intro d n hq'
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j
      change (grid d (Z i j)).testBit n = true ↔ _
      rw [readGrid hq', hq]
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
        (shapeEdge hf ((g.trans f.symm) i) ((g.trans f.symm) j)).symm
    · change (grid d M).testBit n = true ↔ _
      rw [readGrid hq', m, decide_eq_true_eq, hm]
    · rw [readGrid hq', s, decide_eq_true_eq, hs]
    · intro h'
      rw [readGrid hq', e, decide_eq_true (he h')]
  by_cases hs : Small P
  · have hn := smallNo hs
    have avoid : Shape P 656 → ∀ a : ℕ, a = 656 := fun h => (hn (matching h)).elim
    rcases hs with h|h|h
    · exact put 0 (by decide) h (by simp [hn]) (by simp [Small,h]) (fun t => avoid t _)
    · exact put 36 (by decide) h (by simp [hn]) (by simp [Small,h]) (fun t => avoid t _)
    · exact put 5905 (by decide) h (by simp [hn]) (by simp [Small,h]) (fun t => avoid t _)
  by_cases he : Shape P 656
  · exact put 656 (by decide) he (by simp [matching he]) (by simp [hs]) (fun _ => rfl)
  have sm (a : ℕ) (hh : Shape P a) : Small P ↔ a ∈ ([0,36,5905] : List ℕ) := by
    simp only [iff_def, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => (hs h).elim, by
      rintro (rfl|rfl|rfl) <;> simp [Small, hh]⟩
  have dis : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ),
      a ∉ ([656,920,1880,1884,2012,4060] : List ℕ) := by decide
  rcases (L2c hp).1 with ⟨hm,a,ha,h⟩|⟨hn,a,ha,h⟩
  · exact put a (List.mem_append_right [0,1,3,36,7,35,37,44,60,120,616,632,5905] ha)
      h (by simp [hm,ha]) (sm a h) (fun t => (he t).elim)
  exact put a (List.mem_append_left [656,920,1880,1884,2012,4060] ha)
    h (by simp [hn,dis a ha]) (sm a h) (fun t => (he t).elim)

end D811

open D811 in
set_option maxHeartbeats 2000000 in
theorem L2d_core {T : Cube} (h : Admissible {Q | Candidate 6 Q} T)
    (a : ℕ) (ha : a ∈ seeds) (g : Perm)
    (hg : ∀ i j : C, i < j → (Edge (xy T) (g i) (g j) ↔ a.testBit (bitIndex i j) = true))
    (hp : PM (xy T) ↔ a ≠ 5905) :
    result a (xy T) (xz T) (yz T) := by
  obtain ⟨q,hq⟩ := locate g h.2.2.1
  obtain ⟨r,hr⟩ := locate g h.2.2.2.1
  obtain ⟨n,hu,hb,hd⟩ := address q r
  obtain ⟨b,s,e⟩ := hq _ _ hb
  obtain ⟨d,t,_⟩ := hr _ _ hd
  refine conclude hu ha h ?_ b d s t e (checked a ha)
  constructor
  · intro i j
    rw [shapeEdge hg]
    by_cases hh : marked a i j = true <;> simp [anchor, hh, hu]
  rw [hp]
  by_cases hh : a = 5905 <;> simp [anchor, hh, hu]

namespace D811

def revP (P : PairTable) : PairTable := fun i j => P j i

theorem revPM {P : PairTable} : PM (revP P) ↔ PM P := by
  unfold PM Hits revP
  simp only [add_comm]

theorem flip {P : PairTable} (hp : Candidate 6 P) : Candidate 6 (revP P) := by
  have same (a : ℕ) : Shape (revP P) a ↔ Shape P a := by
    unfold Shape Edge revP
    simp only [add_comm]
  have d : Doubly (revP P) := ⟨fun i j => hp.1.1 j i,hp.1.2.2,hp.1.2.1⟩
  refine ⟨d, ?_⟩
  simpa only [Inside, same, show NoLoops (revP P) = NoLoops P from rfl] using hp.2

theorem unflip {F : Finset C} {P : PairTable} (h : Respects F (revP P)) : Respects F P := by
  intro i j hij
  have ht := h j i hij
  rw [revPM] at ht
  exact ⟨fun e => ht.mp e.symm, fun e => (ht.mpr e).symm⟩

def rot (T : Cube) : Cube := fun i j k => T k i j
def ready (T : Cube) := Admissible {Q | Candidate 6 Q} T

theorem rotate {T : Cube} (h : ready T) : ready (rot T) := by
  refine ⟨fun i j k => h.1 k i j, h.2.2.2.1, flip h.2.1, flip h.2.2.1, ?_⟩
  rintro ⟨f,x,y,z⟩
  let p : C → C := ![2,3,4,5,0,1]
  have hi : Function.Injective p := by unfold Function.Injective p; decide +kernel
  apply h.2.2.2.2
  refine ⟨(Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)).trans f, ?_, ?_, x⟩
  · exact ⟨y.1, by rw [add_comm]; exact y.2⟩
  exact ⟨z.1, by rw [add_comm]; exact z.2⟩

def splitLaw (T : Cube) :=
  (PM (yz T) ↔ ¬ (PM (xy T) ↔ PM (xz T))) ∧ cutLaw (xy T) (xz T) (yz T)

theorem undo {T : Cube} (h : splitLaw (rot T)) : splitLaw T := by
  change (PM (revP (xz T)) ↔ ¬ (PM (yz T) ↔ PM (revP (xy T)))) ∧
    cutLaw (yz T) (revP (xy T)) (revP (xz T)) at h
  rw [revPM, revPM] at h
  obtain ⟨p,F,hF,r,s,t⟩ := h
  exact ⟨by tauto,F,hF,unflip s,unflip t,r⟩

theorem rooted {T : Cube} (h : ready T) (hm : PM (xy T)) : splitLaw T := by
  obtain ⟨a,ha,g,hg⟩ := ((L2c h.2.1).1.resolve_right (fun hn => hn.1 hm)).2
  have hn : a ≠ 5905 := by rintro rfl; simp at ha
  obtain ⟨p,c,_⟩ := (L2d_core h a (List.mem_append_left [5905] ha) g hg (by simp [hm,hn])).1 hn
  exact ⟨by simp [hm,p], c⟩

end D811

open D811 in
theorem L2d {T : Cube} (h : Admissible {Q | Candidate 6 Q} T) :
    Joint (xy T) (xz T) (yz T) := by
  have step (hx : PM (xy T) ∨ PM (xz T) ∨ PM (yz T)) : splitLaw T := by
    rcases hx with x|y|z
    · exact rooted h x
    · exact undo (undo (rooted (rotate (rotate h)) (revPM.mpr y)))
    exact undo (rooted (rotate h) z)
  refine ⟨?_,fun hx => (step hx).2,?_,?_⟩
  · by_cases hx : PM (xy T) ∨ PM (xz T) ∨ PM (yz T)
    · exact (step hx).1
    tauto
  · intro x y
    have hm := matching x
    obtain ⟨g,hg⟩ := x
    exact ((L2d_core h 656 (by decide) g hg (by simp [hm])).1 (by decide)).2.2 rfl y
  intro x y z
  have hn := smallNo (P := xy T) (Or.inr (Or.inr x))
  obtain ⟨g,hg⟩ := x
  exact ((L2d_core h 5905 (by decide) g hg (by simp [hn])).2 rfl (smallNo y) (smallNo z)).1 y z

theorem L2e_two {x y : C} (hne : x ≠ y) {f : C → ℝ} (hf : ∀ i, 0 ≤ f i) :
    f x + f y ≤ ∑ i, f i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.subset_univ ({x,y} : Finset C)) (fun i _ _ => hf i)
  simpa [hne] using h

theorem L2e_trace {P : PairTable} (hp : Doubly P) (hi : Inside P)
    (hn : ¬ Shape P 5905) : 1 ≤ ∑ i, P i i := by
  have leaves : ∀ a ∈ ([0,1,3,36,7,35,37,44,60,120,616,632,5905] : List ℕ), a ≠ 5905 →
      ∃ x y z : C, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (∀ j, marked a x j = true → j = z) ∧
        (∀ j, marked a y j = true → j = z) := by decide +kernel
  obtain ⟨a,ha,g,hg⟩ := hi
  have ne : a ≠ 5905 := by rintro rfl; exact hn ⟨g,hg⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,hx,hy⟩ := leaves a ha ne
  have row (i : C) (hiz : i ≠ z) (h : ∀ j, marked a i j = true → j = z) :
      P (g i) (g i) + P (g i) (g z) = 1 := by
    let F : Finset C := {g i,g z}
    have he : ∑ j ∈ F, P (g i) j = ∑ j, P (g i) j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      obtain ⟨k,rfl⟩ := g.surjective j
      simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      apply le_antisymm _ (hp.1 _ _)
      by_contra! hh
      have edge : Edge P (g i) (g k) := ⟨Ne.symm hj.1, add_pos_of_pos_of_nonneg hh (hp.1 _ _)⟩
      exact hj.2 (congrArg g (h k ((D811.shapeEdge hg _ _).mp edge)))
    simpa [F, g.injective.ne hiz,hp.2.1] using he
  have hcol := L2e_two (g.injective.ne hxy) (f := fun i => P i (g z)) (fun _ => hp.1 _ _)
  have hdiag := L2e_two (g.injective.ne hxy) (f := fun i => P i i) (fun _ => hp.1 _ _)
  linarith only [row x hxz hx, row y hyz hy, hcol, hdiag, hp.2.2 (g z)]
theorem L2e {P : PairTable} {m : Mix} (hp : Candidate 6 P) (hn : ¬ PM P)
    (h : Fits {Q | Candidate 6 Q ∧ ¬ PM Q} P m) :
    ¬ Shape P 5905 ∧ 1 ≤ ∑ i, P i i := by
  have hi : Inside P := ((L2c hp).1.resolve_left (fun h => hn h.1)).2
  suffices hh : ¬ Shape P 5905 from ⟨hh, L2e_trace hp.1 hi hh⟩
  rintro ⟨g, hg⟩
  have edge : Edge P (g 0) (g 1) := (hg _ _ (by decide)).mpr (by decide)
  have miss : ¬ Edge P (g 0) (g 2) := by rw [hg _ _ (by decide)]; decide
  have miss' : ¬ Edge P (g 1) (g 2) := by rw [hg _ _ (by decide)]; decide
  -- The bridge implication forces the chosen third-colour cell to vanish
  -- in every positive slot. The mixture equation then kills the first cell.
  have vanish (i j k : C) (hij : Edge P i j) (hik : ¬ Edge P i k)
      (hne : i ≠ k) (hne' : j ≠ k) : P i j = 0 := by
    have eq := h.2.2.2 i j k
    have z : ∑ l, m.w l * m.t l i j k = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases hw : 0 < m.w l
      · obtain ⟨ht, heq⟩ := h.2.2.1 l hw
        have ht' := admissibleMono ht
          (show {Q | Candidate 6 Q ∧ ¬ PM Q} ⊆ {Q | Candidate 6 Q} from fun _ hQ => hQ.1)
        have no : ¬ PM (xy (m.t l)) := heq.symm ▸ hn
        have hg' : ∀ u v : C, u < v →
            (Edge (xy (m.t l)) (g u) (g v) ↔ Nat.testBit 5905 (bitIndex u v) = true) := by
          rw [heq]
          exact hg
        have hb := ((L2d_core ht' 5905 (by decide) g hg' (by simp [no])).2 rfl
          ht.2.2.1.2 ht.2.2.2.1.2).2
        rw [heq] at hb
        suffices hz : m.t l i j k = 0 by rw [hz, mul_zero]
        have nn := ht.1 i j k
        by_contra hnot
        have pos : 0 < m.t l i j k := lt_of_le_of_ne nn (Ne.symm hnot)
        have xzpos : 0 < xz (m.t l) i k := Finset.sum_pos' (fun u _ => ht.1 i u k)
          ⟨j, Finset.mem_univ j, pos⟩
        have yzpos : 0 < yz (m.t l) j k := Finset.sum_pos' (fun u _ => ht.1 u j k)
          ⟨i, Finset.mem_univ i, pos⟩
        have nnq : Doubly (xz (m.t l)) := ht.2.2.1.1.1
        have nnr : Doubly (yz (m.t l)) := ht.2.2.2.1.1.1
        exact hik (hb i j k hij ⟨hne, add_pos_of_pos_of_nonneg xzpos (nnq.1 _ _)⟩
          ⟨hne', add_pos_of_pos_of_nonneg yzpos (nnr.1 _ _)⟩)
      · rw [le_antisymm (le_of_not_gt hw) (h.1 _), zero_mul]
    linarith only [z, eq]
  have h01 := vanish _ _ _ edge miss (g.injective.ne (by decide)) (g.injective.ne (by decide))
  have rev : Edge P (g 1) (g 0) := ⟨edge.1.symm, by rw [add_comm]; exact edge.2⟩
  have h10 := vanish _ _ _ rev miss' (g.injective.ne (by decide)) (g.injective.ne (by decide))
  linarith only [edge.2, h01, h10]

-- L2. The finite lemma F, assembled from the bounded checks.
theorem L2 {S : Set PairTable} (h : Model S) : Law S := by
  classical
  have ds : S ⊆ {Q | Doubly Q} := fun Q hQ => h.doubly Q hQ
  have init : S ⊆ {Q | Candidate 0 Q} := by
    intro P hp
    obtain ⟨m, hm⟩ := h.mix P hp
    rcases (L2a (ds hp) (fitsMono hm ds)).1 with good | five
    · exact good
    have force := h.capture P hp fivePerms (fun u hu =>
      ((L2a (ds hp) (fitsMono hu ds)).2 five).2)
    obtain ⟨p, h5, hp', u, hu, l, hl, hid⟩ := force
    have f5 : Shape (pmatrix p) 684 := (Finset.mem_filter.mp h5).2
    exact False.elim (((L2a (ds hp') (fitsMono hu ds)).2 f5).1 l hl hid)
  have every (j : ℕ) (hj : j ≤ 6) : S ⊆ {Q | Candidate j Q} := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have prev := ih (by omega)
      intro P hp
      obtain ⟨m, hm⟩ := h.mix P hp
      exact L2b (by omega : j < 6) (prev hp) (fitsMono hm prev)
  have finalList := every 6 le_rfl
  refine ⟨fun P hp => (L2c (finalList hp)).1, fun P hp => (L2c (finalList hp)).2,
    fun T ht => L2d (admissibleMono ht finalList), ?_⟩
  intro hn P hp
  obtain ⟨m, hm⟩ := h.mix P hp
  exact L2e (finalList hp) (hn P hp) (fitsMono hm (fun Q hQ => ⟨finalList hQ, hn Q hQ⟩))

variable {c : Paint n} {e k : ℝ} {S : Set PairTable} {s : Fin n → Bool}
  {H : Graphs n} {B : Finset C}

theorem inj6 {a b d p q r : C}
    (ab : a ≠ b) (ad : a ≠ d) (ap : a ≠ p) (aq : a ≠ q) (ar : a ≠ r)
    (bd : b ≠ d) (bp : b ≠ p) (bq : b ≠ q) (br : b ≠ r)
    (dp : d ≠ p) (dq : d ≠ q) (dr : d ≠ r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    Function.Injective ![a,b,d,p,q,r] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem heavyPermutation {P : PairTable} (h : Doubly P) :
    ∃ f : C → C, Function.Injective f ∧ ∀ i, 1 / 800 < P i (f i) := by
  classical
  let nb (i : C) := Finset.univ.filter fun j => 1 / 800 < P i j
  have hall (A : Finset C) : A.card ≤ (A.biUnion nb).card := by
    let U := A.biUnion nb
    have cols (j : C) : ∑ i ∈ A, P i j ≤ (if j ∈ U then 1 else 0) + 6 / 800 := by
      by_cases hj : j ∈ U
      · rw [if_pos hj]
        have hle : ∑ i ∈ A, P i j ≤ ∑ i, P i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun i _ _ => h.1 i j)
        linarith [h.2.2 j]
      · rw [if_neg hj, zero_add]
        have small (i : C) (hi : i ∈ A) : P i j ≤ 1 / 800 := by
          by_contra! hx
          exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        have size : A.card ≤ 6 := by simpa [C] using Finset.card_le_univ A
        have hsize : (A.card : ℝ) ≤ 6 := by exact_mod_cast size
        calc
          _ ≤ ∑ _ ∈ A, (1 / 800 : ℝ) := Finset.sum_le_sum small
          _ ≤ 6 / 800 := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => cols j
    rw [Finset.sum_comm, Finset.sum_add_distrib] at hh
    have bound : (A.card : ℝ) ≤ U.card + (6 : ℝ) * (6 / 800) := by
      simpa [h.2.1, C] using hh
    by_contra! hn
    have hn' : (U.card : ℝ) + 1 ≤ A.card := by exact_mod_cast (Nat.succ_le_of_lt hn)
    linarith
  obtain ⟨f, hf, ha⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).mp hall
  exact ⟨f, hf, fun i => (Finset.mem_filter.mp (ha i)).2⟩

theorem L3a (hm : Model S) (hf : Law S) :
    ∀ P ∈ S, PM P → Hits (1 / 800) P := by
  intro P hp hpm
  obtain ⟨B, hB, hres⟩ := (hf.split P hp hpm).2
  obtain ⟨f, hf', ha⟩ := heavyPermutation (hm.doubly P hp)
  let v : Fin 3 ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let u : Fin 3 → C := fun i => (v i).val
  have inj : Function.Injective u := fun _ _ h => v.injective (Subtype.ext h)
  have sep (i j : Fin 3) : u i ≠ f (u j) := by
    intro heq
    have hpos : 0 < P (u j) (f (u j)) := lt_trans (by norm_num) (ha _)
    have hmem : f (u j) ∈ B := heq ▸ (show u i ∈ B from (v i).property)
    exact (hres _ _ hpos).mp (iff_of_true (v j).property hmem) hpm
  have strong (i : C) : 1 / 800 < P i (f i) + P (f i) i :=
    lt_add_of_lt_of_nonneg (ha i) ((hm.doubly P hp).1 _ _)
  let l : C → C := ![u 0, f (u 0), u 1, f (u 1), u 2, f (u 2)]
  have hin : Function.Injective l :=
    inj6 (sep _ _) (inj.ne (by decide)) (sep _ _) (inj.ne (by decide)) (sep _ _)
      (sep _ _).symm (hf'.ne (inj.ne (by decide))) (sep _ _).symm (hf'.ne (inj.ne (by decide)))
      (sep _ _) (inj.ne (by decide)) (sep _ _) (sep _ _).symm
      (hf'.ne (inj.ne (by decide))) (sep _ _)
  exact ⟨Equiv.ofBijective l (Finite.injective_iff_bijective.mp hin),
    strong (u 0), strong (u 1), strong (u 2)⟩

theorem hitsTransfer {P Q : PairTable} {a b : ℝ} (h : Close e P Q)
    (hle : b + 2 * e ≤ a) (hp : Hits a P) : Hits b Q := by
  have step (i j : C) (hij : a < P i j + P j i) : b < Q i j + Q j i := by
    linarith [(abs_le.mp (h i j)).2, (abs_le.mp (h j i)).2]
  obtain ⟨p, h1, h2, h3⟩ := hp
  exact ⟨p, step _ _ h1, step _ _ h2, step _ _ h3⟩

theorem L3 (he : Tiny e) (hm : Model S) (hf : Law S) :
    (∀ P ∈ S, PM P → Hits (1 / 800) P) ∧ Aligned c S e := by
  have h := L3a hm hf
  refine ⟨h, ?_⟩
  intro x y hxy P hp hcl
  constructor
  · intro ho
    exact hitsTransfer (b := 0) hcl (by linarith [he.2]) ho.2
  · intro hpm
    have hrev : Close e P (tab c x y) := by
      intro i j
      rw [abs_sub_comm]
      exact hcl i j
    exact ⟨hxy, hitsTransfer hrev (by linarith [he.2]) (h P hp hpm)⟩

-- Count the diagonal as well, with no restriction on its colour.
theorem L4_count (hr : n % 6 = 1) (hb : Balanced c) (x : Fin n) (i : C) :
    |6 * ((Finset.univ.filter fun t => c s(x,t) = i).card : ℝ) - n| ≤ 6 := by
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let A := Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i
  have ha : A.card = n / 6 := hb x i
  have hl : A.card ≤ J.card := by
    apply Finset.card_le_card
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have hu : J.card ≤ A.card + 1 := by
    apply le_trans _ (Finset.card_insert_le x A)
    apply Finset.card_le_card
    intro t ht
    by_cases h : t = x
    · exact Finset.mem_insert.mpr (Or.inl h)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp ht).2⟩))
  have a : (n : ℝ) ≤ 6 * J.card + 6 := by exact_mod_cast (show n ≤ 6 * J.card + 6 by omega)
  have b : 6 * (J.card : ℝ) ≤ n + 6 := by exact_mod_cast (show 6 * J.card ≤ n + 6 by omega)
  change |6 * (J.card : ℝ) - n| ≤ 6
  rw [abs_le]
  constructor <;> linarith

theorem L4_col (hr : n % 6 = 1) (hb : Balanced c) (t : Fin n) (i : C) :
    |6 * (∑ y, if c s(y,t) = i then (1 : ℝ) else 0) - n| ≤ 6 := by
  have swap (y : Fin n) : s(y,t) = s(t,y) := Sym2.eq_swap
  simp_rw [swap]
  rw [Finset.sum_boole]
  exact L4_count hr hb t i

theorem L4_cell (hn : 0 < n) {x y : Fin n} {i j : C}
    (h : tab c x y i j ≤ e) :
    (∑ t ∈ Finset.univ.filter (fun t => c s(x,t) = i),
      if c s(y,t) = j then (1 : ℝ) else 0) ≤ e * n / 6 := by
  rw [Finset.sum_boole, Finset.filter_filter]
  unfold tab at h
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  linarith only [(div_le_iff₀ hpos).mp h]

theorem L4_diag (c : Paint n) (y z : Fin n) :
    ∑ i, tab c y z i i =
      6 * (∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) / n := by
  have cell (i : C) : tab c y z i i =
      6 * (∑ t, if c s(y,t) = i ∧ c s(z,t) = i then (1 : ℝ) else 0) / n := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [cell]
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  have one (t : Fin n) :
      (∑ i, if c s(y,t) = i ∧ c s(z,t) = i then (1 : ℝ) else 0) =
        if c s(z,t) = c s(y,t) then 1 else 0 := by
    simp [ite_and]
  simp_rw [one]

theorem L4_floor (hn : 0 < n) (he : Tiny e) (ha : Near c e k S)
    (ht : ∀ P ∈ S, 1 ≤ ∑ i, P i i) (y z : Fin n) :
    (n : ℝ) - n / 100000000 ≤
      6 * (∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases h : y = z
  · subst z
    simp
    linarith
  obtain ⟨P, hp, hcl, -⟩ := ha.pair y z h
  have low (i : C) : P i i - e ≤ tab c y z i i := by
    linarith only [(abs_le.mp (hcl i i)).1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => low i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, L4_diag] at hsum
  push_cast at hsum
  have bound := (le_div_iff₀ hpos).mp hsum
  linarith only [bound, mul_le_mul_of_nonneg_right (ht P hp) hpos.le,
    mul_le_mul_of_nonneg_right he.2 hpos.le, hpos]

theorem L4_upper (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (ht : ∀ P ∈ S, 1 ≤ ∑ i, P i i)
    (Y : Finset (Fin n)) (y : Fin n) :
    6 * (∑ z ∈ Y, ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) ≤
      (Y.card : ℝ) * n + (n : ℝ) ^ 2 / 10000000 := by
  let W (z : Fin n) := ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0
  let b := (n : ℝ) - n / 100000000
  have upper : 6 * (∑ z, W z) ≤ (n : ℝ) * (n + 6) := by
    unfold W
    rw [Finset.sum_comm, Finset.mul_sum]
    have per (t : Fin n) :
        6 * (∑ z, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) ≤ (n : ℝ) + 6 := by
      linarith only [(abs_le.mp (L4_col hr hb t (c s(y,t)))).2]
    apply le_trans (Finset.sum_le_sum fun t _ => per t)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, le_refl]
  have nonneg (z : Fin n) : 0 ≤ 6 * W z - b :=
    sub_nonneg.mpr (L4_floor (by omega) he ha ht y z)
  have sub : ∑ z ∈ Y, (6 * W z - b) ≤ ∑ z, (6 * W z - b) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => nonneg z)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at sub
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  change 6 * (∑ z ∈ Y, W z) ≤ _
  unfold b at sub
  linarith only [sub, upper, mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) Y.card) (Nat.cast_nonneg n), sq_nonneg (n : ℝ)]

-- A missing undirected edge gives at least one small directed entry.
theorem L4_large (hn : 10000000000 ≤ n) (ha : Near c e k S)
    (hi : ∀ P ∈ S, Inside P) (x : Fin n) :
    ∃ (i j : C) (Y : Finset (Fin n)), n ≤ 40 * Y.card ∧ ∀ y ∈ Y, tab c x y i j ≤ e := by
  classical
  let E (p : C × C) := Finset.univ.filter fun y => tab c x y p.1 p.2 ≤ e
  have sub : Finset.univ.erase x ⊆ Finset.univ.biUnion E := by
    intro y hy
    obtain ⟨P, hp, hcl, -⟩ := ha.pair x y (Finset.mem_erase.mp hy).1.symm
    obtain ⟨i, j, hij, hmiss⟩ := missing (hi P hp)
    have hsum : P i j + P j i ≤ 0 := le_of_not_gt fun h => hmiss ⟨hij, h⟩
    have either : tab c x y i j ≤ e ∨ tab c x y j i ≤ e := by
      by_contra! h
      linarith only [hsum, h.1, h.2, (abs_le.mp (hcl i j)).2, (abs_le.mp (hcl j i)).2]
    rcases either with h | h
    · exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(j,i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have big : ∃ p, n ≤ 40 * (E p).card := by
    by_contra! h
    have size := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at size
    have small : 40 * (∑ p, (E p).card) ≤ 36 * n := by
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum fun p _ => (h p).le)
      simp [C]
    omega
  obtain ⟨p, hp⟩ := big
  exact ⟨p.1, p.2, E p, hp, fun y hy => (Finset.mem_filter.mp hy).2⟩

theorem L4_variance (w : C → ℝ) (M : ℝ) (hw : ∑ a, w a = M) (j : C) :
    0 ≤ 6 * (∑ a, w a ^ 2) - M ^ 2 ∧
    M ^ 2 / 6 - 2 * M * w j ≤ 6 * (∑ a, w a ^ 2) - M ^ 2 := by
  have dev (a : C) : (w a - M / 6) ^ 2 =
      w a ^ 2 - (M / 3) * w a + M ^ 2 / 36 := by ring
  have h : (w j - M / 6) ^ 2 ≤ ∑ a, (w a - M / 6) ^ 2 :=
    Finset.single_le_sum (f := fun a => (w a - M / 6) ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  simp only [dev, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  push_cast at h
  constructor <;> linarith only [h, sq_nonneg (w j - M / 6), sq_nonneg (w j)]

theorem L4_energy (f : Fin n → C) (Y : Finset (Fin n)) :
    (∑ y ∈ Y, ∑ z ∈ Y, if f z = f y then (1 : ℝ) else 0) =
      ∑ a : C, (∑ z ∈ Y, if f z = a then (1 : ℝ) else 0) ^ 2 := by
  let w (a : C) := ∑ z ∈ Y, if f z = a then (1 : ℝ) else 0
  have cell (a : C) : w a ^ 2 = ∑ y ∈ Y, if f y = a then w a else 0 := by
    rw [pow_two]
    unfold w
    rw [Finset.sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  change (∑ y ∈ Y, w (f y)) = ∑ a, w a ^ 2
  simp_rw [cell]
  rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := Y)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_pos]

theorem L4_gap {N M L W : ℝ} (he : Tiny e) (hn : 0 < N)
    (hm : N ≤ 40 * M) (hl : N ≤ 7 * L) (hw : W ≤ M * (e * N / 6))
    (hd : L * (M ^ 2 / 6) - 2 * M * W ≤ M * (N ^ 2 / 10000000)) : False := by
  have hm' : 0 < M := by linarith
  have cut := mul_le_mul_of_nonneg_right hl (sq_nonneg M)
  have mass := mul_le_mul_of_nonneg_right hm (mul_nonneg hm'.le hn.le)
  have err := mul_le_mul_of_nonneg_right he.2 (mul_nonneg (sq_nonneg M) hn.le)
  have loss := mul_le_mul_of_nonneg_left hw hm'.le
  have pos := mul_pos hm' (mul_pos hn hn)
  linarith only [cut, mass, err, loss, pos, hd]

theorem L4 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hg : ∀ P ∈ S, PM P → Hits (1 / 800) P) :
    ∃ x y, Opp c x y := by
  classical
  by_contra hnone
  have habs := ha.absent fun x y h => hnone ⟨x, y, h⟩
  have hnp (P : PairTable) (hp : P ∈ S) : ¬ PM P :=
    fun h => habs P hp (hg P hp h)
  have hi (P : PairTable) (hp : P ∈ S) : Inside P := by
    rcases hf.shapes P hp with h | h
    · exact (hnp _ hp h.1).elim
    exact h.2
  have ht (P : PairTable) (hp : P ∈ S) : 1 ≤ ∑ i, P i i := (hf.trace hnp P hp).2
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨i, j, Y, hY, hsmall⟩ := L4_large hn ha hi x
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let M : ℝ := Y.card
  let w (t : Fin n) (a : C) := ∑ y ∈ Y, if c s(y,t) = a then (1 : ℝ) else 0
  have hM : (n : ℝ) ≤ 40 * M := by unfold M; exact_mod_cast hY
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hJ : (n : ℝ) ≤ 7 * J.card := by
    have hc : |6 * (J.card : ℝ) - n| ≤ 6 := L4_count hr hb x i
    linarith only [hn', (abs_le.mp hc).1]
  have rare : ∑ t ∈ J, w t j ≤ M * (e * n / 6) := by
    unfold w
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum fun y hy => L4_cell (by omega) (hsmall y hy))
    rw [Finset.sum_const, nsmul_eq_mul]
  have hw (t : Fin n) : ∑ a, w t a = M := by
    unfold w M
    rw [Finset.sum_comm]
    simp
  let D (t : Fin n) := 6 * (∑ a, w t a ^ 2) - M ^ 2
  have sub : (J.card : ℝ) * (M ^ 2 / 6) - 2 * M * (∑ t ∈ J, w t j) ≤ ∑ t, D t := by
    calc
      _ = ∑ t ∈ J, (M ^ 2 / 6 - 2 * M * w t j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ ∑ t ∈ J, D t := Finset.sum_le_sum fun t _ => (L4_variance _ _ (hw t) j).2
      _ ≤ ∑ t, D t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => (L4_variance _ _ (hw t) j).1)
  have total : (∑ y ∈ Y, ∑ z ∈ Y, ∑ t, if c s(z,t) = c s(y,t) then (1 : ℝ) else 0) =
      ∑ t, ∑ a, w t a ^ 2 := by
    simp_rw [Finset.sum_comm (s := Y) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun t _ => L4_energy (fun z => c s(z,t)) Y
  have ub := Finset.sum_le_sum (s := Y) fun y _ => L4_upper hn hr hb he ha ht Y y
  rw [← Finset.mul_sum, total, Finset.sum_const, nsmul_eq_mul] at ub
  have bound : ∑ t, D t ≤ M * ((n : ℝ) ^ 2 / 10000000) := by
    unfold D
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    unfold M
    linarith only [ub]
  exact L4_gap he (by linarith) hM hJ rare (sub.trans bound)

theorem L5 (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (ho : ∃ x y, Opp c x y) : ∃ s, Both s ∧ Cut c s := by
  classical
  have swap (x y : Fin n) : Opp c x y → Opp c y x := by
    rintro ⟨hne, p, h1, h2, h3⟩
    have rev (i j : C) : tab c y x i j = tab c x y j i := by
      simp only [tab, and_comm]
    refine ⟨hne.symm, p, ?_, ?_, ?_⟩ <;> rw [rev, rev, add_comm] <;> assumption
  obtain ⟨x, y, hxy⟩ := ho
  let r : Fin n → Bool := fun z => decide (Opp c x z)
  have irr (z : Fin n) : ¬ Opp c z z := fun h => h.1 rfl
  refine ⟨r, ⟨x, y, ?_⟩, ?_⟩
  · simp [r, hxy, irr]
  intro u v
  by_cases h : u = v
  · subst v
    simp [irr]
  by_cases hu : x = u
  · subst u
    simp [r, irr]
  by_cases hv : x = v
  · subst v
    have huv : Opp c u x ↔ Opp c x u := ⟨swap _ _, swap _ _⟩
    simp [r, huv, irr]
  obtain ⟨T, hT, a, b, d⟩ := ha.tri x u v hu hv h
  have h1 := hl x u hu _ hT.2.1 a.1
  have h2 := hl x v hv _ hT.2.2.1 b.1
  have h3 := hl u v h _ hT.2.2.2.1 d.1
  rw [h3, (hf.joint _ hT).1, ← h1, ← h2]
  simp [r]

theorem L6_pos {A P : PairTable} (h : Close k A P) {i j : C} (hij : k < A i j) :
    0 < P i j := by
  linarith only [hij, (abs_le.mp (h i j)).2]

theorem L6_exclude (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (hc : Cut c s) {x y z : Fin n} (hxy : s x ≠ s y) (hxz : s x = s z) (hne : x ≠ z)
    {i j : C} (hcross : k < tab c x y i j ∨ k < tab c x y j i)
    (hstay : k < tab c x z i j) : False := by
  have h₁ : x ≠ y := ne_of_apply_ne s hxy
  have h₂ : y ≠ z := by
    intro hyz
    exact hxy (hyz.symm ▸ hxz)
  obtain ⟨T, ht, a, b, -⟩ := ha.fine x y z h₁ hne h₂
  have hm : PM (xy T) := (hl x y h₁ _ ht.2.1
    (fun i j => (a i j).trans ha.scales.2)).mp ((hc x y).mpr hxy)
  have hn : ¬ PM (xz T) := by
    intro h
    exact (hc x z).mp ((hl x z hne _ ht.2.2.1
      (fun i j => (b i j).trans ha.scales.2)).mpr h) hxz
  obtain ⟨B, -, hp, hq, -⟩ := (hf.joint _ ht).2.1 (Or.inl hm)
  have same : i ∈ B ↔ j ∈ B := (hq i j (L6_pos b hstay)).mpr hn
  rcases hcross with h | h
  · exact (hp i j (L6_pos a h)).mp same hm
  exact (hp j i (L6_pos a h)).mp same.symm hm

theorem L6_graph (hn : 10000000000 ≤ n) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) :
    ∃ H : Graphs n, (∀ x i, i ∉ H x i) ∧ (∀ x i j, j ∈ H x i ↔ i ∈ H x j) ∧
    ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y) := by
  classical
  let H : Graphs n := fun x i => Finset.univ.filter fun j =>
    ∃ y, s x ≠ s y ∧ (k < tab c x y i j ∨ k < tab c x y j i)
  have mem (x : Fin n) (i j : C) :
      j ∈ H x i ↔ ∃ y, s x ≠ s y ∧ (k < tab c x y i j ∨ k < tab c x y j i) := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x i h
    obtain ⟨y, hy, hij⟩ := (mem _ _ _).mp h
    have hxy := ne_of_apply_ne s hy
    have size : 1 < (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne size y
    obtain ⟨T, ht, a, -, -⟩ :=
      ha.fine x y z hxy (Finset.mem_erase.mp hz).1.symm hzy.symm
    have hm : PM (xy T) := (hl x y hxy _ ht.2.1
      (fun i j => (a i j).trans ha.scales.2)).mp ((hc x y).mpr hy)
    have hp := L6_pos a (hij.elim id id)
    rw [(hf.split _ ht.2.1 hm).1 i] at hp
    exact lt_irrefl _ hp
  · intro x i j
    rw [mem, mem]
    constructor <;> rintro ⟨y, hy, h⟩ <;> exact ⟨y, hy, h.symm⟩
  · intro x z hxz i j hij
    rw [mem]
    constructor
    · rintro ⟨y, hy, h⟩ hs
      exact L6_exclude ha hf hl hc hy hs hxz h hij
    exact fun h => ⟨z, h, Or.inl hij⟩

-- Within the columns carrying i at x, classify row y by the colour graph.
theorem L6_row (hn : 0 < n) (hk : 0 < k) (hs : ∀ x i, i ∉ H x i)
    (hu : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y))
    (x : Fin n) (i : C) (y : Fin n) :
    let J := Finset.univ.filter fun t => c s(x,t) = i
    |(∑ j ∈ H x i, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0) -
      (if s x ≠ s y then (J.card : ℝ) else 0)| ≤ k * n := by
  intro J
  let d (j : C) := ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0
  have wrong (j : C) (h : ¬ (j ∈ H x i ↔ s x ≠ s y)) : d j ≤ k * n / 6 := by
    by_cases heq : x = y
    · subst y
      have hji : i ≠ j := by
        intro hij
        subst j
        exact h (by simp [hs])
      have hz : d j = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [(Finset.mem_filter.mp ht).2, if_neg hji]
      rw [hz]
      positivity
    exact L4_cell hn (le_of_not_gt fun hbig => h (hu x y heq i j hbig))
  have small (D : Finset C) (hd : ∀ j ∈ D, ¬ (j ∈ H x i ↔ s x ≠ s y)) :
      0 ≤ ∑ j ∈ D, d j ∧ ∑ j ∈ D, d j ≤ k * n := by
    constructor
    · exact Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun t _ => by split <;> norm_num
    have size : D.card ≤ 6 := by simpa [C] using Finset.card_le_univ D
    have size' : (D.card : ℝ) ≤ 6 := by exact_mod_cast size
    apply le_trans (Finset.sum_le_sum fun j hj => wrong j (hd j hj))
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right size' (mul_nonneg hk.le (Nat.cast_nonneg n))]
  change |(∑ j ∈ H x i, d j) - _| ≤ _
  by_cases hy : s x ≠ s y
  · have all : ∑ j, d j = J.card := by
      unfold d
      rw [Finset.sum_comm]
      simp
    have part := (Finset.sum_add_sum_compl (H x i) d).trans all
    have err := small (H x i)ᶜ fun j hj h => (Finset.mem_compl.mp hj) (h.mpr hy)
    rw [if_pos hy, abs_le]
    constructor <;> linarith only [err.1, err.2, part]
  · have err := small (H x i) fun j hj h => hy (h.mp hj)
    rw [if_neg hy, abs_le]
    constructor <;> linarith only [err.1, err.2]

theorem L6_sum {α : Type} (A : Finset α) (u v : α → ℝ) (b : ℝ)
    (h : ∀ a, |u a - v a| ≤ b) :
    |(∑ a ∈ A, u a) - ∑ a ∈ A, v a| ≤ (A.card : ℝ) * b := by
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum fun a _ => h a)
  simp

theorem L6_cols (hr : n % 6 = 1) (hb : Balanced c) (J : Finset (Fin n)) (D : Finset C) :
    |6 * (∑ y, ∑ j ∈ D, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0) -
      (D.card : ℝ) * (J.card * (n : ℝ))| ≤ 36 * (J.card : ℝ) := by
  let f (j : C) (y t : Fin n) : ℝ := if c s(y,t) = j then 1 else 0
  have per (j : C) :
      |6 * (∑ y, ∑ t ∈ J, f j y t) - (J.card : ℝ) * n| ≤ (J.card : ℝ) * 6 := by
    have h := L6_sum J (fun t => 6 * ∑ y, f j y t) (fun _ => (n : ℝ)) 6
      (fun t => L4_col hr hb t j)
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h := L6_sum D (fun j => 6 * ∑ y, ∑ t ∈ J, f j y t)
    (fun _ => (J.card : ℝ) * n) _ per
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at h
  have hd : (D.card : ℝ) ≤ 6 := by
    exact_mod_cast (show D.card ≤ 6 by simpa [C] using Finset.card_le_univ D)
  apply le_trans h
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg J.card)]

theorem L6_degree (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hk : Tiny k) (hs : ∀ x i, i ∉ H x i)
    (hu : ∀ x y, x ≠ y → ∀ i j, k < tab c x y i j → (j ∈ H x i ↔ s x ≠ s y))
    (x : Fin n) (i : C) :
    |6 * (otherSize s x : ℝ) - (H x i).card * (n : ℝ)| ≤ (n : ℝ) / 100 := by
  let J := Finset.univ.filter fun t => c s(x,t) = i
  let u (y : Fin n) := ∑ j ∈ H x i, ∑ t ∈ J, if c s(y,t) = j then (1 : ℝ) else 0
  let v (y : Fin n) : ℝ := if s x ≠ s y then J.card else 0
  have count : ∑ y, v y = (otherSize s x : ℝ) * J.card := by
    unfold v otherSize
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have row := L6_sum Finset.univ u v (k * n) (L6_row (by omega) hk.1 hs hu x i)
  rw [count, Finset.card_univ, Fintype.card_fin] at row
  have col : |6 * (∑ y, u y) - ((H x i).card : ℝ) * (J.card * (n : ℝ))| ≤
      36 * (J.card : ℝ) := L6_cols hr hb J (H x i)
  have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : |6 * (J.card : ℝ) - n| ≤ 6 := L4_count hr hb x i
  have hJ : (n : ℝ) ≤ 7 * J.card := by linarith only [hn', (abs_le.mp hc).1]
  have pos : 0 < (J.card : ℝ) := by linarith only [hn', hJ]
  have scale := mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg n)
  have small := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (n : ℝ))
  have big := mul_le_mul_of_nonneg_right hn' pos.le
  obtain ⟨r₁, r₂⟩ := abs_le.mp row
  obtain ⟨c₁, c₂⟩ := abs_le.mp col
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ pos <;>
    linarith only [r₁, r₂, c₁, c₂, small, big, scale, pos]

theorem L6 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S) (hl : Aligned c S e)
    (hc : Cut c s) : ∃ H, Geometry c s k H := by
  obtain ⟨H, hs, hsym, hu⟩ := L6_graph hn ha hf hl hc
  refine ⟨H, hs, hsym, ?_, hu⟩
  intro x
  have hk : Tiny k := ⟨ha.scales.1, ha.scales.2.trans he.2⟩
  have deg := L6_degree hn hr hb hk hs hu x
  have le (i j : C) : (H x i).card ≤ (H x j).card := by
    by_contra! h
    have hgap : ((H x j).card : ℝ) + 1 ≤ (H x i).card := by
      exact_mod_cast (show (H x j).card + 1 ≤ (H x i).card by omega)
    have hn' : 10000000000 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hn', mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg n),
      (abs_le.mp (deg i)).1, (abs_le.mp (deg j)).2]
  refine ⟨(H x 0).card, ?_, deg 0⟩
  intro i
  have hi := le i 0
  have hj := le 0 i
  omega

def Rigid (c : Paint n) (s : Fin n → Bool) (e k : ℝ) (S : Set PairTable) : Prop :=
  ∀ y z, s y ≠ s z → ∀ P ∈ S, Approx e k (tab c y z) P → Shape P 656

theorem L7a_freq (hn : 10000000000 ≤ n) (hb : Balanced c) (x : Fin n) (i : C) :
    (n : ℝ) / 7 ≤ ∑ t, if c s(x,t) = i then (1 : ℝ) else 0 := by
  have sub : (Finset.univ.filter fun t => t ≠ x ∧ c s(x,t) = i) ⊆
      (Finset.univ.filter fun t => c s(x,t) = i) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have h := Finset.card_le_card sub
  rw [hb x i] at h
  rw [Finset.sum_boole]
  have h' : n ≤ (Finset.univ.filter fun t => c s(x,t) = i).card * 7 := by omega
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr (by exact_mod_cast h')

theorem L7a_cell (hn : 10000000000 ≤ n) (x y : Fin n) (i j : C)
    (h : tab c x y i j ≤ 1 / 1000) :
    (∑ t, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0) ≤ (n : ℝ) / 6000 := by
  rw [Finset.sum_boole]
  unfold tab at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [(div_le_iff₀ hn').mp h]

theorem L7a_mass (hn : 10000000000 ≤ n) (hb : Balanced c) (x : Fin n)
    {i j : C} (hne : i ≠ j) : ∃ y, x ≠ y ∧ 1 / 1000 < tab c x y i j := by
  by_contra! h
  have allsmall (y : Fin n) : tab c x y i j ≤ 1 / 1000 := by
    by_cases heq : x = y
    · subst y
      have hem : (Finset.univ.filter fun t => c s(x,t) = i ∧ c s(x,t) = j) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun h => hne (h.1.symm.trans h.2)
      simp [tab, hem]
    exact h y heq
  have upper := Finset.sum_le_sum (s := Finset.univ)
    fun y _ => L7a_cell hn x y i j (allsmall y)
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at upper
  have lower (t : Fin n) :
      (if c s(x,t) = i then (1 : ℝ) else 0) * ((n : ℝ) / 7) ≤
      ∑ y, if c s(x,t) = i ∧ c s(y,t) = j then (1 : ℝ) else 0 := by
    by_cases ht : c s(x,t) = i
    · have eq (y : Fin n) : s(y,t) = s(t,y) := Sym2.eq_swap
      simp only [ht, true_and, if_true, one_mul]
      simpa only [eq] using L7a_freq hn hb t j
    simp [ht]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun t _ => lower t
  rw [← Finset.sum_mul] at tot
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := mul_le_mul_of_nonneg_right (L7a_freq hn hb x i)
    (by positivity : 0 ≤ (n : ℝ) / 7)
  linarith only [hh, tot, upper, mul_pos hpos hpos]

theorem L7a_degree (hn : 10000000000 ≤ n) (hd : Geometry c s k H)
    {x u : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) (hxu : s x = s u) :
    ∃ d : ℕ, d ≤ 2 ∧ ∀ i, (H u i).card = d := by
  obtain ⟨d, hh, hr⟩ := hd.regular u
  have eq : otherSize s x = otherSize s u := by unfold otherSize; rw [hxu]
  rw [eq] at hx
  refine ⟨d, ?_, hh⟩
  by_contra! h
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have h1 : 5 * (otherSize s u : ℝ) ≤ 2 * n := by exact_mod_cast hx
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [hpos, (abs_le.mp hr).1, h1, mul_le_mul_of_nonneg_right hd3 hpos.le]

theorem L7a_three {D : Finset C} {i j l : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : i ∈ D) (hj : j ∈ D) (hl : l ∈ D) : 3 ≤ D.card := by
  have sub : ({i,j,l} : Finset C) ⊆ D := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hi, hj, hl⟩
  have h := Finset.card_le_card sub
  rwa [Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩] at h

-- Four vertices of a square would leave only two vertices for a second component.
theorem L7a_square {G : C → Finset C} {d : ℕ} (hdeg : ∀ i, (G i).card = d)
    (hle : d ≤ 2) (hir : ∀ i, i ∉ G i) (hsy : ∀ i j, j ∈ G i ↔ i ∈ G j)
    {a b i j : C} (hab : a ≠ b) (hij : i ≠ j)
    (hai : i ∈ G a) (haj : j ∈ G a) (hbi : i ∈ G b) (hbj : j ∈ G b) : False := by
  have diff {u v : C} (h : v ∈ G u) : u ≠ v := by
    rintro rfl
    exact hir _ h
  have fill {u v w : C} (hv : v ∈ G u) (hw : w ∈ G u) (hne : v ≠ w) :
      G u = {v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩
    rwa [hdeg, Finset.card_pair hne]
  have ga := fill hai haj hij
  have gb := fill hbi hbj hij
  have gi := fill ((hsy _ _).mp hai) ((hsy _ _).mp hbi) hab
  have gj := fill ((hsy _ _).mp haj) ((hsy _ _).mp hbj) hab
  have two : d = 2 := by rw [← hdeg a, ga, Finset.card_pair hij]
  let D : Finset C := {a,b,i,j}
  have size : Dᶜ.card = 2 := by
    have e1 : a ∉ ({b,i,j} : Finset C) := by simp [hab, diff hai, diff haj]
    have e2 : b ∉ ({i,j} : Finset C) := by simp [diff hbi, diff hbj]
    rw [Finset.card_compl, Fintype.card_fin]
    unfold D
    rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
      Finset.card_pair hij]
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < Dᶜ.card by omega)
  have hnt := Finset.mem_compl.mp ht
  simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
  have sub : G t ⊆ Dᶜ := by
    intro v hv
    have ht' := (hsy _ _).mp hv
    apply Finset.mem_compl.mpr
    intro hv'
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with h | h | h | h <;> subst v <;>
      simp [ga, gb, gi, gj, hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2] at ht'
  have htG := Finset.eq_of_subset_of_card_le sub (by rw [size, hdeg, two])
  apply hir t
  rwa [htG]

theorem L7a_pos {A P : PairTable} {r : ℝ} (h : Close r A P) {i j : C}
    (ha : r < A i j) : 0 < P i j := by
  linarith only [(abs_le.mp (h i j)).2, ha]

theorem L7a_chord (hn : 10000000000 ≤ n) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) (hd : Geometry c s k H)
    {u v : Fin n} (huv : s u ≠ s v) {a b i j : C} (haj : a ≠ j)
    (h1 : k < tab c u v a b ∨ k < tab c u v b a)
    (h2 : k < tab c u v b i ∨ k < tab c u v i b)
    (h3 : k < tab c u v i j ∨ k < tab c u v j i) : j ∈ H u a := by
  obtain ⟨z, huz, hz⟩ := L7a_mass hn hb u haj
  have hke : k ≤ e := ha.scales.2
  have hlarge : k < tab c u z a j := by linarith only [hz, he.2, hke]
  apply (hd.support u z huz _ _ hlarge).mpr
  intro hsame
  have huv' := ne_of_apply_ne s huv
  have hvz : v ≠ z := ne_of_apply_ne s (fun h => huv (hsame.trans h.symm))
  obtain ⟨T, ht, hp, hq, -⟩ := ha.fine u v z huv' huz hvz
  have weaken {A P : PairTable} (h : Close k A P) : Close e A P :=
    fun i j => (h i j).trans hke
  have pm := (hl u v huv' _ ht.2.1 (weaken hp)).mp ((hc u v).mpr huv)
  have nq : ¬ PM (xz T) := fun h =>
    (hc u z).mp ((hl u z huz _ ht.2.2.1 (weaken hq)).mpr h) hsame
  obtain ⟨D, -, rp, rq, -⟩ := (hf.joint T ht).2.1 (Or.inl pm)
  have diff {l m : C} (h : k < tab c u v l m ∨ k < tab c u v m l) :
      ¬ (l ∈ D ↔ m ∈ D) := by
    intro heq
    rcases h with h | h
    · exact (rp _ _ (L7a_pos hp h)).mp heq pm
    exact (rp _ _ (L7a_pos hp h)).mp heq.symm pm
  have same := (rq _ _ (L7a_pos hq hlarge)).mpr nq
  have d1 := diff h1
  have d2 := diff h2
  have d3 := diff h3
  tauto

theorem L7a_codes :
    ∀ m ∈ ([656,920,1880,1884,2012,4060] : List ℕ),
    m = 656 ∨ (m.testBit (bitIndex 0 4) = true ∧ m.testBit (bitIndex 0 5) = true ∧
      m.testBit (bitIndex 1 5) = true ∧
      (m.testBit (bitIndex 1 4) = true ∨ m.testBit (bitIndex 1 3) = true)) := by
  decide +kernel

theorem L7a (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hf : Law S)
    (hl : Aligned c S e) (hc : Cut c s) (hd : Geometry c s k H)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) : Rigid c s e k S := by
  intro y z hyz P hp hap
  have pm := (hl y z (ne_of_apply_ne s hyz) P hp hap.1).mp ((hc y z).mpr hyz)
  have across : Across P := ((hf.shapes P hp).resolve_right (fun h => h.1 pm)).2
  obtain ⟨m, hm, p, shape⟩ := across
  rcases L7a_codes m hm with rfl | ⟨b04, b05, b15, cases'⟩
  · exact ⟨p, shape⟩
  have orient : ∃ u v, s x = s u ∧ s u ≠ s v ∧
      ∀ i j, 0 < P i j → k < tab c u v i j ∨ k < tab c u v j i := by
    by_cases h : s x = s y
    · exact ⟨y, z, h, hyz, fun i j hh => Or.inl (hap.2 i j hh)⟩
    have hxz : s x = s z := by
      cases ex : s x <;> cases ey : s y <;> cases ez : s z <;> simp_all
    refine ⟨z, y, hxz, hyz.symm, ?_⟩
    intro i j hij
    have rev : tab c z y j i = tab c y z i j := by simp only [tab, and_comm]
    exact Or.inr (rev.symm ▸ hap.2 _ _ hij)
  obtain ⟨u,v,hxu,huv,obs⟩ := orient
  obtain ⟨d,hle,hdeg⟩ := L7a_degree hn hd hx hxu
  have seen {i j : C} (hlt : i < j) (bit : m.testBit (bitIndex i j) = true) :
      k < tab c u v (p i) (p j) ∨ k < tab c u v (p j) (p i) := by
    have pos := ((shape i j hlt).mpr bit).2
    by_cases h : 0 < P (p i) (p j)
    · exact obs _ _ h
    exact (obs (p j) (p i) (by linarith only [pos, h])).symm
  have mem {i j : C} (h : k < tab c u v i j ∨ k < tab c u v j i) : j ∈ H u i := by
    rcases h with h | h
    · exact (hd.support u v (ne_of_apply_ne s huv) _ _ h).mpr huv
    exact (hd.symm u i j).mpr ((hd.support u v (ne_of_apply_ne s huv) _ _ h).mpr huv)
  have h04 := seen (i := 0) (j := 4) (by decide) b04
  have h05 := seen (i := 0) (j := 5) (by decide) b05
  have h15 := seen (i := 1) (j := 5) (by decide) b15
  exfalso
  rcases cases' with b14 | b13
  · have h14 := seen (i := 1) (j := 4) (by decide) b14
    exact L7a_square hdeg hle (hd.simple u) (hd.symm u) (p.injective.ne (by decide))
      (p.injective.ne (by decide)) (mem h04) (mem h05) (mem h14) (mem h15)
  have h13 := seen (i := 1) (j := 3) (by decide) b13
  have h03 := L7a_chord hn hb he ha hf hl hc hd huv
    (p.injective.ne (by decide)) h05 h15.symm h13
  have lo := L7a_three (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) h03 (mem h04) (mem h05)
  rw [hdeg] at lo
  omega

theorem L7b_mark {P : PairTable} {a : ℕ} {p : Perm}
    (hp : ∀ i j : C, i < j → (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true))
    (i j : C) : Edge P (p i) (p j) ↔ marked a i j = true := by
  rcases lt_trichotomy i j with h | h | h
  · simp [marked, h.ne, min_eq_left h.le, max_eq_right h.le, hp _ _ h]
  · subst j
    simp [marked, Edge]
  have rev : Edge P (p i) (p j) ↔ Edge P (p j) (p i) := by
    unfold Edge
    rw [add_comm]
    exact and_congr (not_congr eq_comm) Iff.rfl
  rw [rev, hp _ _ h]
  simp [marked, h.ne', min_eq_right h.le, max_eq_left h.le]

theorem L7b_size {P : PairTable} {a : ℕ} {p : Perm}
    (hp : ∀ i j : C, i < j → (Edge P (p i) (p j) ↔ a.testBit (bitIndex i j) = true))
    (i : C) [DecidablePred (Edge P (p i))] :
    (Finset.univ.filter (Edge P (p i))).card =
    (Finset.univ.filter fun j => marked a i j = true).card := by
  symm
  refine Finset.card_bij (fun j _ => p j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (L7b_mark hp i j).mpr (Finset.mem_filter.mp hj).2⟩
  · intro j _ l _ h
    exact p.injective h
  intro j hj
  obtain ⟨l,rfl⟩ := p.surjective j
  exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (L7b_mark hp i l).mp (Finset.mem_filter.mp hj).2⟩, rfl⟩

theorem L7b_degrees :
    (∀ a ∈ ([0,36,5905] : List ℕ), ∀ i : C,
      (Finset.univ.filter fun j => marked a i j = true).card ≤ 2) ∧
    (∀ i : C, (Finset.univ.filter fun j => marked 5905 i j = true).card = 2) := by
  decide +kernel

theorem L7b_full {P Q : PairTable} (hp : Shape P 5905) (hq : Small Q)
    (h : ∀ i j, Edge P i j → Edge Q i j) :
    Shape Q 5905 ∧ ∀ i j, Edge Q i j → Edge P i j := by
  classical
  obtain ⟨p, shape⟩ := hp
  have sm : ∃ a ∈ ([0,36,5905] : List ℕ), Shape Q a := by
    rcases hq with hq | hq | hq
    · exact ⟨0, by decide, hq⟩
    · exact ⟨36, by decide, hq⟩
    exact ⟨5905, by decide, hq⟩
  obtain ⟨a,ha,q,shape'⟩ := sm
  have rev (i j : C) (hed : Edge Q i j) : Edge P i j := by
    have sub : Finset.univ.filter (Edge P i) ⊆ Finset.univ.filter (Edge Q i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ _ (Finset.mem_filter.mp hl).2⟩
    have lo : (Finset.univ.filter (Edge P i)).card = 2 := by
      obtain ⟨l,rfl⟩ := p.surjective i
      rw [L7b_size shape, L7b_degrees.2]
    have hi : (Finset.univ.filter (Edge Q i)).card ≤ 2 := by
      obtain ⟨l,rfl⟩ := q.surjective i
      rw [L7b_size shape']
      exact L7b_degrees.1 a ha l
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [lo]; exact hi)
    have hj : j ∈ Finset.univ.filter (Edge Q i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed⟩
    rw [← eq] at hj
    exact (Finset.mem_filter.mp hj).2
  exact ⟨⟨p, fun i j hij => (Iff.intro (rev _ _) (h _ _)).trans (shape i j hij)⟩, rev⟩

theorem L7b_four {r : ℝ} (hr : r ≤ e) (hm : Model S) (hf : Law S)
    (h8 : Rigid c s e k S) (h4 : OnFour c S r k) {w x y z : Fin n}
    (hw : s w ≠ s x) (hy : s x = s y) (hz : s x = s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {P : PairTable}
    (hp : Shape P 5905) (obs : ∀ i j, 0 < P i j → r < tab c x y i j) :
    ∀ i j, i ≠ j → (r < tab c x y i j ∨ r < tab c x z i j) → Edge P i j := by
  have hwy : s w ≠ s y := fun h => hw (h.trans hy.symm)
  have hwz : s w ≠ s z := fun h => hw (h.trans hz.symm)
  have wx := ne_of_apply_ne s hw
  have wy := ne_of_apply_ne s hwy
  have wz := ne_of_apply_ne s hwz
  let v : Fin 4 → Fin n := ![w,x,y,z]
  have hinj : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v] <;> grind
  obtain ⟨D, appr, tri⟩ := h4 v hinj
  have joint (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      Joint (D i j) (D i l) (D j l) := by
    obtain ⟨T, ht, h1, h2, h3⟩ := tri i j l hij hil hjl
    rw [← h1, ← h2, ← h3]
    exact hf.joint T ht
  have cross (i : Fin 4) (hi : 0 ≠ i) (hwi : s w ≠ s (v i)) : Shape (D 0 i) 656 := by
    obtain ⟨mem, close, above⟩ := appr 0 i hi
    exact h8 w (v i) hwi _ mem ⟨fun a b => (close a b).trans hr, above⟩
  have a := cross 1 (by decide) hw
  have b := cross 2 (by decide) hwy
  have d := cross 3 (by decide) hwz
  have small (i j : Fin 4) (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j) :=
    (joint 0 i j hi hj hij).2.2.1
  have sm12 := small 1 2 (by decide) (by decide) (by decide) a b
  have sm13 := small 1 3 (by decide) (by decide) (by decide) a d
  have sm23 := small 2 3 (by decide) (by decide) (by decide) b d
  have positive (i j : Fin 4) (hne : i ≠ j) (l m : C) (hlm : l ≠ m)
      (h : r < tab c (v i) (v j) l m) : Edge (D i j) l m :=
    ⟨hlm, add_pos_of_pos_of_nonneg (L7a_pos (appr i j hne).2.1 h)
      ((hm.doubly _ (appr i j hne).1).1 _ _)⟩
  have sub (l m : C) (h : Edge P l m) : Edge (D 1 2) l m := by
    by_cases h1 : 0 < P l m
    · exact positive 1 2 (by decide) l m h.1 (obs _ _ h1)
    have h2 := positive 1 2 (by decide) m l h.1.symm (obs _ _ (by linarith only [h.2,h1]))
    exact ⟨h.1, by rw [add_comm]; exact h2.2⟩
  obtain ⟨sh, back⟩ := L7b_full hp sm12 sub
  intro i j hij seen
  apply back
  rcases seen with seen | seen
  · exact positive 1 2 (by decide) i j hij seen
  exact (joint 1 2 3 (by decide) (by decide) (by decide)).2.2.2 sh sm13 sm23 i j
    (Or.inl (positive 1 3 (by decide) i j hij seen))

theorem L7b_exclude (hn : 10000000000 ≤ n) (hb : Balanced c)
    (he : Tiny e) (hm : Model S) (hf : Law S) (hd : Geometry c s k H)
    {r : ℝ} (hkr : k ≤ r) (hr : r ≤ e) (h8 : Rigid c s e k S) (h4 : OnFour c S r k)
    {w x y : Fin n} (hw : s w ≠ s x) (hy : s x = s y) (hxy : x ≠ y)
    (hx : 5 * otherSize s x ≤ 2 * n) {P : PairTable}
    (obs : ∀ i j, 0 < P i j → r < tab c x y i j) : ¬ Shape P 5905 := by
  intro hp
  have third : ∃ z, x ≠ z ∧ y ≠ z ∧ s x = s z := by
    let U := Finset.univ.filter fun t => s x = s t
    have sum : U.card + otherSize s x = n := by
      unfold U otherSize
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have large : 1 < (U.erase x).card := by
      rw [Finset.card_erase_of_mem (by simp [U])]
      omega
    obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne large y
    obtain ⟨hzx,hU⟩ := Finset.mem_erase.mp hz
    exact ⟨z,hzx.symm,hzy.symm,(Finset.mem_filter.mp hU).2⟩
  have force (i j : C) (hne : i ≠ j) (miss : ¬ Edge P i j) : j ∈ H x i := by
    obtain ⟨z,hxz,heavy⟩ := L7a_mass hn hb x hne
    have above : r < tab c x z i j := by linarith only [hr, he.2, heavy]
    have large := lt_of_le_of_lt hkr above
    apply (hd.support x z hxz i j large).mpr
    intro hz
    apply miss
    by_cases hyz : y = z
    · subst z
      obtain ⟨u,hxu,hyu,hu⟩ := third
      exact L7b_four hr hm hf h8 h4 hw hy hu hxy hxu hyu hp obs i j hne (Or.inl above)
    exact L7b_four hr hm hf h8 h4 hw hy hz hxy hxz hyz hp obs i j hne (Or.inr above)
  obtain ⟨p,shape⟩ := hp
  have edge (j : C) (hlt : 0 < j) (bit : marked 5905 0 j ≠ true) : p j ∈ H x (p 0) :=
    force _ _ (p.injective.ne hlt.ne) (fun h => bit ((L7b_mark shape 0 j).mp h))
  have big := L7a_three (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (edge 2 (by decide) (by decide))
    (edge 3 (by decide) (by decide)) (edge 4 (by decide) (by decide))
  obtain ⟨d,hle,hdeg⟩ := L7a_degree hn hd hx (u := x) rfl
  rw [hdeg] at big
  omega

theorem L7b_diagonal {P : PairTable} (hd : Doubly P) (h : Shape P 0 ∨ Shape P 36)
    {x y : Fin n} (he : Tiny e) (hc : Close e (tab c x y) P) :
    19 / 10 ≤ ∑ i, tab c x y i i := by
  have shapes : ∃ a ∈ ([0,36] : List ℕ), Shape P a := by
    rcases h with h | h
    · exact ⟨0,by decide,h⟩
    exact ⟨36,by decide,h⟩
  obtain ⟨a,ha,p,shape⟩ := shapes
  have iso : ∀ m ∈ ([0,36] : List ℕ), ∀ i ∈ ([4,5] : List C),
      ∀ j : C, marked m i j ≠ true := by decide +kernel
  have big (i : C) (hi : i ∈ ([4,5] : List C)) :
      1 - e ≤ tab c x y (p i) (p i) := by
    have off (j : C) (_ : j ∈ Finset.univ) (hne : j ≠ p i) : P (p i) j = 0 := by
      apply le_antisymm _ (hd.1 _ _)
      by_contra! hpos
      obtain ⟨l,rfl⟩ := p.surjective j
      exact iso a ha i hi l ((L7b_mark shape i l).mp
        ⟨hne.symm, add_pos_of_pos_of_nonneg hpos (hd.1 _ _)⟩)
    have eq := hd.2.1 (p i)
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (p i)) off] at eq
    linarith only [eq, (abs_le.mp (hc (p i) (p i))).1]
  have low : ∑ i ∈ ({p 4,p 5} : Finset C), tab c x y i i ≤ ∑ i, tab c x y i i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by unfold tab; positivity)
  rw [Finset.sum_pair (p.injective.ne (by decide))] at low
  linarith only [he.2, low, big 4 (by decide), big 5 (by decide)]

theorem L7b (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hm : Model S) (hf : Law S)
    (hl : Aligned c S e) (hs : Both s) (hc : Cut c s) (hd : Geometry c s k H)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n) (h8 : Rigid c s e k S) :
    ∀ y, y ≠ x → s x = s y → 19 / 10 ≤ ∑ i, tab c x y i i := by
  intro y hyx hy
  obtain ⟨a,b,hab⟩ := hs
  have opp : ∃ w, s w ≠ s x := by
    by_cases h : s a = s x
    · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
    exact ⟨a,h⟩
  obtain ⟨w,hw⟩ := opp
  have wx := ne_of_apply_ne s hw
  have hwy : s w ≠ s y := fun h => hw (h.trans hy.symm)
  obtain ⟨r,hkr,hre,h3,h4⟩ := ha.nested
  obtain ⟨T,ht,h1,h2,hp⟩ := h3 w x y wx (ne_of_apply_ne s hwy) hyx.symm
  have sh1 := h8 w x hw _ ht.2.1 ⟨h1.1, fun i j h => lt_of_le_of_lt hkr (h1.2 _ _ h)⟩
  have sh2 := h8 w y hwy _ ht.2.2.1 ⟨h2.1, fun i j h => lt_of_le_of_lt hkr (h2.2 _ _ h)⟩
  have small := (hf.joint T ht).2.2.1 sh1 sh2
  apply L7b_diagonal (hm.doubly _ ht.2.2.2.1) _ he hp.1
  rcases small with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exact (L7b_exclude hn hb he hm hf hd hkr hre h8 h4 hw hy hyx.symm hx hp.2 h).elim

theorem diagTab (c : Paint n) (x y : Fin n) :
    ∑ i, tab c x y i i =
      (∑ t, if c s(x,t) = c s(y,t) then (1 : ℝ) else 0) * (6 / n) := by
  have cell (i : C) : tab c x y i i =
      (∑ t, if c s(x,t) = i ∧ c s(y,t) = i then (1 : ℝ) else 0) * (6 / n) := by
    simp [tab]
    ring
  simp_rw [cell]
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t _
  simp [ite_and, eq_comm]

theorem colBound (hb : Balanced c) (t : Fin n) (i : C) :
    (∑ y, if i = c s(y,t) then (1 : ℝ) else 0) ≤ (n : ℝ) / 6 + 1 := by
  let A := Finset.univ.filter fun y => y ≠ t ∧ c s(t,y) = i
  have sub : (Finset.univ.filter fun y => i = c s(y,t)) ⊆ insert t A := by
    intro y hy
    by_cases hyt : y = t
    · exact Finset.mem_insert.mpr (Or.inl hyt)
    have h : i = c s(y,t) := (Finset.mem_filter.mp hy).2
    have e : s(t,y) = s(y,t) := Sym2.eq_swap
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hyt, by rw [e, h]⟩))
  have hA : A.card = n / 6 := hb t i
  have hs := (Finset.card_le_card sub).trans (Finset.card_insert_le t A)
  rw [hA] at hs
  have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    exact_mod_cast Nat.div_mul_le_self n 6
  rw [Finset.sum_boole]
  exact le_trans (by exact_mod_cast hs : _ ≤ ((n / 6 : ℕ) : ℝ) + 1)
    (by linarith)

theorem L7c (hn : 10000000000 ≤ n) (hb : Balanced c)
    {x : Fin n} (hx : 5 * otherSize s x ≤ 2 * n)
    (ht : ∀ y, y ≠ x → s x = s y → 19 / 10 ≤ ∑ i, tab c x y i i) : False := by
  have hn' : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have upper : (∑ y, ∑ i, tab c x y i i) ≤ (n : ℝ) + 6 := by
    simp_rw [diagTab]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => colBound hb t (c s(x,t))
    apply le_trans (mul_le_mul_of_nonneg_right hsum (by positivity))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linarith
  let A := (Finset.univ.filter fun y => ¬ s x ≠ s y).erase x
  have size : n ≤ otherSize s x + (A.card + 1) := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => s x ≠ s y)
    rw [Finset.card_univ, Fintype.card_fin] at hh
    unfold A otherSize
    rw [Finset.card_erase_of_mem (by simp)]
    omega
  have hl : 3 * (n : ℝ) ≤ 5 * ((A.card : ℝ) + 1) := by
    exact_mod_cast (show 3 * n ≤ 5 * (A.card + 1) by omega)
  have lower : (A.card : ℝ) * (19 / 10) ≤ (n : ℝ) + 6 := by
    calc
      _ = ∑ _ ∈ A, (19 / 10 : ℝ) := by simp
      _ ≤ ∑ y ∈ A, ∑ i, tab c x y i i := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hy
        exact ht y hne (not_not.mp (Finset.mem_filter.mp hf).2)
      _ ≤ ∑ y, ∑ i, tab c x y i i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro y _ _
        exact Finset.sum_nonneg fun i _ => by unfold tab; positivity
      _ ≤ _ := upper
  linarith

theorem sideSum {x y : Fin n} (hxy : s x ≠ s y) : otherSize s x + otherSize s y = n := by
  have compl (z : Fin n) : s y ≠ s z ↔ ¬ (s x ≠ s z) := by
    cases hx : s x <;> cases hy : s y <;> cases hz : s z <;> simp_all
  unfold otherSize
  simp_rw [compl]
  rw [Finset.card_filter_add_card_filter_not]
  simp

theorem oppositeExists (hs : Both s) (x : Fin n) : ∃ y, s x ≠ s y := by
  obtain ⟨a, b, hab⟩ := hs
  by_cases h : s x = s a
  · exact ⟨b, h.symm ▸ hab⟩
  exact ⟨a, h⟩

theorem L7 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (he : Tiny e) (ha : Near c e k S) (hm : Model S) (hf : Law S)
    (hl : Aligned c S e) (hs : Both s) (hc : Cut c s)
    (hd : Geometry c s k H) : Cubic H := by
  have lower (x : Fin n) : 2 * n < 5 * otherSize s x := by
    by_contra! hx
    have h8 := L7a hn hr hb he ha hf hl hc hd hx
    exact L7c hn hb hx (L7b hn hr hb he ha hm hf hl hs hc hd hx h8)
  intro x i
  obtain ⟨y, hy⟩ := oppositeExists hs x
  obtain ⟨d, hg, hd'⟩ := hd.regular x
  have h1 : 2 * (n : ℝ) < 5 * (otherSize s x : ℝ) := by exact_mod_cast lower x
  have h2 : 5 * (otherSize s x : ℝ) < 3 * (n : ℝ) := by
    have hh : 5 * otherSize s x < 3 * n := by
      have := lower y
      have := sideSum hy
      omega
    exact_mod_cast hh
  rw [hg]
  obtain ⟨h3, h4⟩ := abs_le.mp hd'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases lt_trichotomy d 3 with h | h | h
  · have hle : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_right hle hn'.le]
  · exact h
  · have hle : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    linarith [mul_le_mul_of_nonneg_right hle hn'.le]

theorem L9_row (hn : 10000000000 ≤ n) (hb : Balanced c) (z x : Fin n) (l : C) :
    ∃ a, 1 / 1000 < tab c z x l a := by
  by_contra! h
  have sum := Finset.sum_le_sum (s := Finset.univ) fun a _ => L7a_cell hn z x l a (h a)
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sum
  have eq (t : Fin n) : (∑ a : C, if c s(z,t) = l ∧ c s(x,t) = a then (1 : ℝ) else 0) =
      if c s(z,t) = l then (1 : ℝ) else 0 := by
    by_cases ht : c s(z,t) = l <;> simp [ht]
  simp_rw [eq] at sum
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  push_cast at sum
  linarith only [sum, L7a_freq hn hb z l, hpos]

theorem L9_triangle (hd : Geometry c s k H) (ht : Cubic H) (x : Fin n)
    {i j l : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (eij : j ∉ H x i) (eil : l ∉ H x i) (ejl : l ∉ H x j) :
    ∃ B, Bip H x B := by
  let D : Finset C := {i,j,l}
  have size : D.card = 3 := Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩
  have cs : Dᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, size]
  have inside (a : C) (ha : a ∈ D) : H x a = Dᶜ := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [cs,ht])
    intro b hb
    apply Finset.mem_compl.mpr
    intro hb'
    have eji := (not_congr (hd.symm x i j)).mp eij
    have eli := (not_congr (hd.symm x i l)).mp eil
    have elj := (not_congr (hd.symm x j l)).mp ejl
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with h | h | h <;> rcases hb' with h' | h' | h' <;>
      subst a <;> subst b <;> first | exact hd.simple _ _ hb | contradiction
  have outside (a : C) (ha : a ∉ D) : H x a = D := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (by rw [size,ht])
    intro b hb
    rw [hd.symm, inside b hb, Finset.mem_compl]
    exact ha
  refine ⟨D,size,?_⟩
  intro a b
  by_cases ha : a ∈ D
  · simp [inside a ha, ha]
  simp [outside a ha, ha]

theorem L9_unique (hd : Geometry c s k H) (ht : Cubic H) (x : Fin n)
    {i j l a : C} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (eij : j ∉ H x i) (eil : l ∉ H x i) (ejl : l ∈ H x j)
    (eaj : j ∉ H x a) (eal : l ∉ H x a) : i = a := by
  let G (b : C) := (H x b)ᶜ.erase b
  have mem (b d : C) : d ∈ G b ↔ d ≠ b ∧ d ∉ H x b := by
    simp only [G, Finset.mem_erase, Finset.mem_compl]
  have ir (b : C) : b ∉ G b := fun h => (mem _ _ |>.mp h).1 rfl
  have sym (b d : C) : d ∈ G b ↔ b ∈ G d := by
    rw [mem, mem, hd.symm x b d]
    exact and_congr (not_congr eq_comm) Iff.rfl
  have deg (b : C) : (G b).card = 2 := by
    unfold G
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (hd.simple x b)),
      Finset.card_compl, Fintype.card_fin, ht]
  have hja : j ≠ a := by
    rintro rfl
    exact eal ejl
  have hla : l ≠ a := by
    rintro rfl
    exact eaj ((hd.symm _ _ _).mp ejl)
  by_contra hia
  exact L7a_square deg le_rfl ir sym hia hjl
    ((mem _ _).mpr ⟨hij.symm,eij⟩) ((mem _ _).mpr ⟨hil.symm,eil⟩)
    ((mem _ _).mpr ⟨hja,eaj⟩) ((mem _ _).mpr ⟨hla,eal⟩)

theorem L9 (hn : 10000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hk : Tiny k) (hs : Both s) (hd : Geometry c s k H) (ht : Cubic H)
    (hnb : Common c s H) : ∃ x B, Bip H x B := by
  obtain ⟨x,_,_⟩ := hs
  let i : C := 0
  have size : ((H x i)ᶜ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (hd.simple x i)),
      Finset.card_compl, Fintype.card_fin, ht]
  obtain ⟨j,l,hjl,eq⟩ := Finset.card_eq_two.mp size
  have aux (b : C) (h : b ∈ ({j,l} : Finset C)) : i ≠ b ∧ b ∉ H x i := by
    rw [← eq, Finset.mem_erase, Finset.mem_compl] at h
    exact ⟨h.1.symm,h.2⟩
  obtain ⟨hij,eij⟩ := aux j (by simp)
  obtain ⟨hil,eil⟩ := aux l (by simp)
  by_cases ejl : l ∈ H x j
  · obtain ⟨z,hxz,heavy⟩ := L7a_mass hn hb x hij
    have same : s x = s z := by
      by_contra h
      exact eij ((hd.support x z hxz i j (by linarith only [heavy,hk.2])).mpr h)
    have hj := hnb x z hxz same i j heavy
    obtain ⟨a,large⟩ := L9_row hn hb z x l
    have hl := hnb z x hxz.symm same.symm l a large
    have zji : i ∉ H z j := by rw [← hj]; exact hd.simple x i
    have zjl : l ∉ H z j := by rwa [← hj]
    have zaj : j ∉ H x a := by rw [← hl, hd.symm]; exact zjl
    have zal : l ∉ H x a := by rw [← hl]; exact hd.simple z l
    have eqia := L9_unique hd ht x hij hil hjl eij eil ejl zaj zal
    have zli : i ∉ H z l := by rw [hl, ← eqia]; exact hd.simple x i
    exact ⟨z, L9_triangle hd ht z hjl hij.symm hil.symm zjl zji zli⟩
  exact ⟨x, L9_triangle hd ht x hij hil hjl eij eil ejl⟩

theorem transitionBound (hn : 0 < n) (hk : 0 ≤ k) {x y : Fin n} {A : Finset (Fin n)}
    (h : ∀ t ∈ A, tab c x y (c s(x,t)) (c s(y,t)) ≤ k) :
    (A.card : ℝ) ≤ 6 * k * n := by
  classical
  let E (p : C × C) := A.filter fun t => c s(x,t) = p.1 ∧ c s(y,t) = p.2
  have bound (p : C × C) : ((E p).card : ℝ) ≤ k * n / 6 := by
    by_cases hem : (E p).Nonempty
    · obtain ⟨t, ht⟩ := hem
      obtain ⟨htA, h1, h2⟩ := Finset.mem_filter.mp ht
      have he := h t htA
      rw [h1, h2] at he
      unfold tab at he
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hle : (E p).card ≤
          (Finset.univ.filter fun t => c s(x,t) = p.1 ∧ c s(y,t) = p.2).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
      linarith [(div_le_iff₀ hn').mp he]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]
      simp
      positivity
  have hs : A ⊆ Finset.univ.biUnion E := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨(c s(x,t), c s(y,t)), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩
  calc
    (A.card : ℝ) ≤ ∑ p, ((E p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _p : C × C, k * n / 6 := Finset.sum_le_sum fun p _ => bound p
    _ = _ := by simp [C]; ring

theorem L8 (hn : 10000000000 ≤ n) (hb : Balanced c)
    (hk : Tiny k) (hd : Geometry c s k H) (ht : Cubic H) : Common c s H := by
  classical
  intro x z _hxz hxz' i j hij
  by_contra hne
  let A := Finset.univ.filter fun t => c s(x,t) = i ∧ c s(z,t) = j
  let U := Finset.univ.filter fun y => s x = s y
  let D := (H x i ∪ H z j)ᶜ
  have dsize : D.card ≤ 2 := by
    have big : 3 < (H x i ∪ H z j).card := by
      by_contra! h
      have hx : H x i = H x i ∪ H z j :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [ht]; exact h)
      have hz : H z j = H x i ∪ H z j :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [ht]; exact h)
      exact hne (hx.trans hz.symm)
    unfold D
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hnr : (10000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have asize : (n : ℝ) / 6000 < A.card := by
    change 1 / 1000 < 6 * (A.card : ℝ) / n at hij
    linarith [(lt_div_iff₀ hpos).mp hij]
  have usize : 49 * (n : ℝ) / 100 ≤ U.card := by
    have he : U.card + otherSize s x = n := by
      unfold U otherSize
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have he' : (U.card : ℝ) + otherSize s x = n := by exact_mod_cast he
    obtain ⟨d, hh, hr⟩ := hd.regular x
    have hd3 : d = 3 := (hh 0).symm.trans (ht _ _)
    rw [hd3] at hr
    push_cast at hr
    linarith [(abs_le.mp hr).2]
  let w (v y t : Fin n) : ℝ := if c s(y,t) ∈ H v (c s(v,t)) then 1 else 0
  have small (v : Fin n) (hv : s x = s v) :
      (∑ t ∈ A, ∑ y ∈ U, w v y t) ≤ (n : ℝ) * (6 * k * n) := by
    rw [Finset.sum_comm]
    have bound (y : Fin n) (hy : y ∈ U) : ∑ t ∈ A, w v y t ≤ 6 * k * n := by
      have hsy := hv.symm.trans (Finset.mem_filter.mp hy).2
      unfold w
      rw [Finset.sum_boole]
      refine transitionBound (x := v) (y := y) (c := c) (by omega) hk.1.le ?_
      intro t ht'
      have hc := (Finset.mem_filter.mp ht').2
      by_cases hvy : v = y
      · subst y
        exact (hd.simple _ _ hc).elim
      by_contra! hlarge
      exact (hd.support v y hvy _ _ hlarge).mp hc hsy
    apply le_trans (Finset.sum_le_sum bound)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu : U.card ≤ n := by simpa using Finset.card_le_univ U
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
      (by have := hk.1; positivity)
  have lower (t : Fin n) (ht' : t ∈ A) :
      (n : ℝ) / 10 ≤ (∑ y ∈ U, w x y t) + ∑ y ∈ U, w z y t := by
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp ht').2
    let q (r : C) (y : Fin n) : ℝ := if r = c s(y,t) then 1 else 0
    have mass : (∑ r ∈ D, ∑ y ∈ U, q r y) ≤ 2 * ((n : ℝ) / 6 + 1) := by
      calc
        _ ≤ ∑ r ∈ D, ∑ y, q r y :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun y _ _ => by unfold q; split <;> norm_num)
        _ ≤ ∑ _ ∈ D, ((n : ℝ) / 6 + 1) := Finset.sum_le_sum fun r _ => colBound hb t r
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast dsize) (by positivity)
    have cover (y : Fin n) : (1 : ℝ) ≤ w x y t + w z y t + ∑ r ∈ D, q r y := by
      unfold w q
      rw [h1, h2]
      simp only [Finset.sum_ite_eq', D, Finset.mem_compl, Finset.mem_union]
      split_ifs <;> first | norm_num; done | tauto
    have tot := Finset.sum_le_sum (s := U) fun y _ => cover y
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := D)] at tot
    linarith
  have big := Finset.sum_le_sum lower
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at big
  have pr := mul_lt_mul_of_pos_right asize hpos
  have pk := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (n : ℝ))
  linarith only [big, small x rfl, small z hxz', pr, pk, sq_nonneg (n : ℝ)]

theorem fewIncoming (hn : 0 < n) (E : Fin n → Finset (Fin n)) (r : ℝ)
    (h : ∀ z, ((E z).card : ℝ) ≤ r) :
    ∃ a, ((Finset.univ.filter fun z => a ∈ E z).card : ℝ) ≤ r := by
  by_contra! ha
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have lt := Finset.sum_lt_sum_of_nonempty hn' fun a _ => ha a
  have eq (a : Fin n) : ((Finset.univ.filter fun z => a ∈ E z).card : ℝ) =
      ∑ z, if a ∈ E z then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
  simp_rw [eq] at lt
  rw [Finset.sum_comm] at lt
  apply (not_le.mpr lt)
  refine Finset.sum_le_sum fun z _ => ?_
  simpa using h z

theorem boolEq (a b d : Bool) : (a = b ↔ a = d) ↔ b = d := by
  cases a <;> cases b <;> cases d <;> decide

theorem complementSize {D : Finset C} (h : D.card = 3) : Dᶜ.card = 3 := by
  simp [Finset.card_compl, h, C]

theorem parityRule {P Q R F G : Prop} (h : (P ↔ Q) ↔ R) (t : (R ↔ F) ↔ G) :
    (Q ↔ G) ↔ (P ↔ F) := by
  tauto

theorem chooseCut {G : Prop} [Decidable G] {D : Finset C} {w : C} {b t : Bool}
    (h : (w ∈ D ↔ b = t) ↔ G) :
    w ∈ (if G then Dᶜ else D) ↔ b ≠ t := by
  by_cases hg : G
  · rw [if_pos hg, Finset.mem_compl, h.mpr hg]
  · rw [if_neg hg]
    tauto

theorem L10 (hn : 10000000000 ≤ n) (hk : Tiny k) (hd : Geometry c s k H)
    (hbi : ∃ x D, Bip H x D) :
    ∃ B : Finset C, B.card = 3 ∧ Few c s B (100 * k) := by
  classical
  obtain ⟨x, D, hD, bip⟩ := hbi
  let good (z t : Fin n) := (c s(x,t) ∈ D ↔ c s(z,t) ∈ D) ↔ s x = s z
  let E (z : Fin n) := Finset.univ.filter fun t => ¬ good z t
  have row (z : Fin n) : ((E z).card : ℝ) ≤ 6 * k * n := by
    refine transitionBound (c := c) (x := x) (y := z) (by omega) hk.1.le ?_
    intro t ht
    have hbad := (Finset.mem_filter.mp ht).2
    by_contra! hlarge
    apply hbad
    by_cases hz : x = z
    · subst z
      simp [good]
    have hs := hd.support x z hz _ _ hlarge
    rw [bip] at hs
    exact not_iff_not.mp hs
  let G (t : Fin n) := c s(x,t) ∈ D ↔ s x = s t
  have rule (z t : Fin n) (ht : t ∉ E z) : (c s(z,t) ∈ D ↔ s z = s t) ↔ G t := by
    have hg : good z t := by simpa [E] using ht
    have hbool := boolEq (s x) (s z) (s t)
    exact parityRule hg hbool
  obtain ⟨a, ha⟩ := fewIncoming (by omega) E _ row
  let A := Finset.univ.filter fun t => a ∈ E t
  let B := if G a then Dᶜ else D
  refine ⟨B, ?_, ?_⟩
  · unfold B
    split
    · exact complementSize hD
    exact hD
  intro z
  have sub : (Finset.univ.filter fun t => Bad c s B z t) ⊆ E z ∪ E a ∪ A := by
    intro t ht
    have hbad := (Finset.mem_filter.mp ht).2.2
    by_contra h
    simp only [Finset.mem_union, A, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
    have ht1 := rule a t h.1.2
    have ht2 := rule t a h.2
    have eq : s(t,a) = s(a,t) := Sym2.eq_swap
    rw [eq, show s t = s a ↔ s a = s t from eq_comm] at ht2
    have htt := ht1.symm.trans ht2
    have hzt := (rule z t h.1.1).trans htt
    apply hbad
    exact chooseCut hzt
  have cn := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have cr : ((Finset.univ.filter fun t => Bad c s B z t).card : ℝ) ≤
      ((E z).card : ℝ) + (E a).card + (A.card : ℝ) := by exact_mod_cast cn
  change (A.card : ℝ) ≤ _ at ha
  linarith only [cr, ha, row z, row a, mul_nonneg hk.1.le (Nat.cast_nonneg (α := ℝ) n)]

theorem L11 (hr : n % 6 = 1) (hb : Balanced c) (hs : Both s) (hB : B.card = 3) :
    ∃ x y, Bad c s B x y := by
  classical
  by_contra h
  have count (x : Fin n) : otherSize s x = 3 * (n / 6) := by
    have good (y : Fin n) : s x ≠ s y ↔ y ≠ x ∧ c s(x,y) ∈ B := by
      by_cases hy : y = x
      · simp [hy]
      have hx : c s(x,y) ∈ B ↔ s x ≠ s y :=
        Classical.byContradiction fun hh => h ⟨x, y, Ne.symm hy, hh⟩
      simp [hy, hx]
    have single (y : Fin n) :
        (if s x ≠ s y then 1 else 0 : ℕ) =
        ∑ j ∈ B, if y ≠ x ∧ c s(x,y) = j then 1 else 0 := by
      by_cases hy : y = x
      · simp [hy]
      simp [good y, hy]
    calc
      otherSize s x = ∑ y : Fin n, if s x ≠ s y then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [otherSize]
      _ = ∑ j ∈ B, ∑ y : Fin n, if y ≠ x ∧ c s(x,y) = j then 1 else 0 := by
        simp_rw [single]
        rw [Finset.sum_comm]
      _ = 3 * (n / 6) := by simp [hb x, hB]
  obtain ⟨x, y, hxy⟩ := hs
  have part := sideSum hxy
  rw [count, count] at part
  omega

abbrev Pos := Fin 3
abbrev Counts := Pos → Pos → Pos → ℝ

def word (u : Pos → C) (b d r : C) (i j l : Pos) : C → C :=
  ![u i, u j, u l, b, d, r]

def Labels (c : Paint n) (s : Fin n → Bool) (B : Finset C) (x y : Fin n)
    (u : Pos → C) (b d : C) : Prop :=
  (∀ i, u i ∈ B ↔ s x ≠ s y) ∧ (b ∈ B ↔ s x = s y) ∧ (d ∈ B ↔ s x = s y) ∧
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Function.Injective (word u b d (c s(x,y)) i j l)

def Walk (c : Paint n) (s : Fin n → Bool) (x y : Fin n) (w : C → C) (f : C → Fin n) : Prop :=
  f 0 = x ∧ f 5 = y ∧ s (f 1) = s y ∧ s (f 2) = s x ∧ s (f 3) = s y ∧ s (f 4) ≠ s x ∧
    ∀ t, f t ≠ f (t+1) ∧ c s(f t, f (t+1)) = w t

open scoped Classical in
noncomputable def walks (c : Paint n) (s : Fin n → Bool) (x y : Fin n) (w : C → C) :=
  Finset.univ.filter (Walk c s x y w)

noncomputable def densities (c : Paint n) (s : Fin n → Bool) (x y : Fin n)
    (u : Pos → C) (b d : C) : Counts := fun i j l =>
  ((walks c s x y (word u b d (c s(x,y)) i j l)).card : ℝ) / (n : ℝ)^4

def Free (W : Counts) : Prop := ∀ i j,
    |W 0 i j + W 1 i j + W 2 i j - 1 / 1296| ≤ 1 / 100000000000 ∧
    |W i 0 j + W i 1 j + W i 2 j - 1 / 1296| ≤ 1 / 100000000000 ∧
    |W i j 0 + W i j 1 + W i j 2 - 1 / 1296| ≤ 1 / 100000000000

def Repeats (W : Counts) : Prop := 1 / 100000000 ≤ W 0 0 0 + W 1 1 1 + W 2 2 2

theorem L12a {x y : Fin n} (hB : B.card = 3) (hxy : Bad c s B x y) :
    ∃ u b d, Labels c s B x y u b d := by
  classical
  let A : Finset C := if s x ≠ s y then B else Bᶜ
  have hA : A.card = 3 := by
    unfold A
    split
    · exact hB
    exact complementSize hB
  have mem (i : C) : i ∈ A ↔ (i ∈ B ↔ s x ≠ s y) := by
    by_cases h : s x = s y <;> simp [A, h]
  let r := c s(x,y)
  have hr : r ∉ A := fun h => hxy.2 ((mem r).mp h)
  have size : (Aᶜ.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hr), complementSize hA]
  obtain ⟨b, d, hbd, hset⟩ := Finset.card_eq_two.mp size
  have hb : b ≠ r ∧ b ∉ A := by
    have h : b ∈ Aᶜ.erase r := by simp [hset]
    simpa using h
  have hd : d ≠ r ∧ d ∉ A := by
    have h : d ∈ Aᶜ.erase r := by simp [hset]
    simpa using h
  let v : Pos ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let u : Pos → C := fun i => (v i).val
  have hu (i : Pos) : u i ∈ A := (v i).property
  have inj : Function.Injective u := fun _ _ h => v.injective (Subtype.ext h)
  have avoid (i : Pos) {j : C} (h : j ∉ A) : u i ≠ j := by
    intro hij
    exact h (hij ▸ hu i)
  have out (i : C) (h : i ∉ A) : i ∈ B ↔ s x = s y := by
    rw [mem] at h
    tauto
  refine ⟨u, b, d, fun i => (mem _).mp (hu i), out _ hb.2, out _ hd.2, ?_⟩
  intro i j l hij hil hjl
  exact inj6 (inj.ne hij) (inj.ne hil) (avoid i hb.2) (avoid i hd.2) (avoid i hr)
    (inj.ne hjl) (avoid j hb.2) (avoid j hd.2) (avoid j hr)
    (avoid l hb.2) (avoid l hd.2) (avoid l hr) hbd hb.1 hd.1

-- Sides, the indicator of a coloured edge, and one summation step.
def L12b_aux1 (s : Fin n → Bool) (X : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => s v = X

noncomputable def L12b_aux2 (c : Paint n) (a : C) (v w : Fin n) : ℝ :=
  if v ≠ w ∧ c s(v,w) = a then 1 else 0

noncomputable def L12b_aux3 (c : Paint n) (D : Finset (Fin n)) (a : C)
    (f : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ w ∈ D, L12b_aux2 c a v w * f w

theorem L12b_aux4 (c : Paint n) (a : C) (v w : Fin n) :
    L12b_aux2 c a v w = L12b_aux2 c a w v := by
  unfold L12b_aux2
  simp only [show s(v,w) = s(w,v) from Sym2.eq_swap, ne_comm]

theorem L12b_aux5 (c : Paint n) (a : C) (v w : Fin n) :
    0 ≤ L12b_aux2 c a v w ∧ L12b_aux2 c a v w ≤ 1 := by
  unfold L12b_aux2
  split <;> norm_num

-- Use the internal vertices as coordinates. The last edge is oriented towards y.
set_option maxHeartbeats 1200000 in
theorem L12b_aux6 (c : Paint n) (s : Fin n → Bool) {x y : Fin n} (hne : x ≠ y)
    (u : Pos → C) (b d : C) (i j l : Pos) :
    densities c s x y u b d i j l =
      L12b_aux3 c (L12b_aux1 s (s y)) (u i)
        (L12b_aux3 c (L12b_aux1 s (s x)) (u j)
          (L12b_aux3 c (L12b_aux1 s (s y)) (u l)
            (L12b_aux3 c (L12b_aux1 s (!(s x))) b (L12b_aux2 c d y)))) x /
              (n : ℝ)^4 := by
  classical
  let X := L12b_aux1 s (s x)
  let Y := L12b_aux1 s (s y)
  let Z := L12b_aux1 s (!(s x))
  let D := Y ×ˢ X ×ˢ Y ×ˢ Z
  let P (p : Fin n × Fin n × Fin n × Fin n) :=
    (x ≠ p.1 ∧ c s(x,p.1) = u i) ∧
    (p.1 ≠ p.2.1 ∧ c s(p.1,p.2.1) = u j) ∧
    (p.2.1 ≠ p.2.2.1 ∧ c s(p.2.1,p.2.2.1) = u l) ∧
    (p.2.2.1 ≠ p.2.2.2 ∧ c s(p.2.2.1,p.2.2.2) = b) ∧
    (p.2.2.2 ≠ y ∧ c s(p.2.2.2,y) = d)
  have zmem (v : Fin n) : v ∈ Z ↔ s v ≠ s x := by
    simp only [Z, L12b_aux1, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s v <;> cases s x <;> decide
  have mem (p q r t : Fin n) :
      (p,q,r,t) ∈ D ↔ s p = s y ∧ s q = s x ∧ s r = s y ∧ s t ≠ s x := by
    simp only [D, Finset.mem_product, zmem]
    simp [X, Y, L12b_aux1]
  have eq :
      (walks c s x y (word u b d (c s(x,y)) i j l)).card = (D.filter P).card := by
    refine Finset.card_bij (fun f _ => (f 1,f 2,f 3,f 4)) ?_ ?_ ?_
    · intro f hf
      obtain ⟨h0, h5, h1, h2, h3, h4, he⟩ := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨(mem _ _ _ _).mpr ⟨h1,h2,h3,h4⟩, ?_⟩
      have e0 : f 0 ≠ f 1 ∧ c s(f 0,f 1) = u i := he 0
      have e4 : f 4 ≠ f 5 ∧ c s(f 4,f 5) = d := he 4
      rw [h0] at e0
      rw [h5] at e4
      exact ⟨e0, he 1, he 2, he 3, e4⟩
    · intro f hf g hg h
      obtain ⟨f0, f5, -⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨g0, g5, -⟩ := (Finset.mem_filter.mp hg).2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1,h2,h3,h4⟩ := h
      funext t
      fin_cases t
      · exact f0.trans g0.symm
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact f5.trans g5.symm
    · rintro ⟨p,q,r,t⟩ h
      obtain ⟨hm, e0, e1, e2, e3, e4⟩ := Finset.mem_filter.mp h
      obtain ⟨h1,h2,h3,h4⟩ := (mem _ _ _ _).mp hm
      refine ⟨![x,p,q,r,t,y], Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl,rfl,h1,h2,h3,h4,?_⟩, rfl⟩
      intro a
      fin_cases a
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact ⟨hne.symm, congrArg c (show s(y,x) = s(x,y) from Sym2.eq_swap)⟩
  unfold densities
  rw [eq]
  congr 1
  have repr : ((D.filter P).card : ℝ) = ∑ p ∈ D, if P p then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [repr]
  simp only [D, Finset.sum_product, L12b_aux3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  rw [L12b_aux4 c d y t]
  simp only [P, L12b_aux2, ite_mul, one_mul, zero_mul, ← ite_and]

-- Simultaneous degree bounds for all starting vertices on one side.
def L12b_aux7 (c : Paint n) (V W : Finset (Fin n)) (a : C) (L U : ℝ) : Prop :=
  ∀ v ∈ V, L ≤ ∑ w ∈ W, L12b_aux2 c a v w ∧ (∑ w ∈ W, L12b_aux2 c a v w) ≤ U

theorem L12b_aux8 (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1)
    (hb : Balanced c) (herr : Few c s B (1 / 1000000000000000))
    {a : C} {X Y : Bool} (ha : a ∈ B ↔ X ≠ Y) :
    L12b_aux7 c (L12b_aux1 s X) (L12b_aux1 s Y) a
      ((n : ℝ) / 6 - 2 * (1 / 1000000000000000) * n) (n / 6) := by
  classical
  intro v hv
  have hv' : s v = X := (Finset.mem_filter.mp hv).2
  let A := Finset.univ.filter fun w => w ≠ v ∧ c s(v,w) = a
  let F := (L12b_aux1 s Y).filter fun w => v ≠ w ∧ c s(v,w) = a
  let E := Finset.univ.filter fun w => Bad c s B v w
  have fe : (∑ w ∈ L12b_aux1 s Y, L12b_aux2 c a v w) = (F.card : ℝ) := by
    simp only [F, L12b_aux2, Finset.sum_boole]
  have fa : F ⊆ A := by
    intro w hw
    obtain ⟨-, hne, he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, he⟩
  have af : A ⊆ F ∪ E := by
    intro w hw
    obtain ⟨hu, hne, he⟩ := Finset.mem_filter.mp hw
    by_cases h : s w = Y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hu,h⟩, hne.symm, he⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hne.symm,?_⟩)
    rw [he, ha, hv']
    exact fun eq => h ((boolEq X (s w) Y).mp (not_iff_not.mp eq.symm))
  have h1 : (F.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card fa
  have h2 : (A.card : ℝ) ≤ F.card + (E.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card af).trans (Finset.card_union_le _ _)
  have he : (E.card : ℝ) ≤ 1 / 1000000000000000 * n := herr v
  have h3 : (n : ℝ) = 6 * (A.card : ℝ) + 1 := by
    have : A.card = n / 6 := hb v a
    exact_mod_cast (show n = 6 * A.card + 1 by omega)
  have h4 : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fe]
  constructor <;> linarith only [h1,h2,h3,h4,he]

-- On the two sides, the three indicators add to one except at errors or loops.
open scoped Classical in
set_option maxHeartbeats 800000 in
theorem L12b_aux9 (hB : B.card = 3) {u : Pos → C} {X Y : Bool}
    (hu : ∀ i, u i ∈ B ↔ X ≠ Y)
    (h01 : u 0 ≠ u 1) (h02 : u 0 ≠ u 2) (h12 : u 1 ≠ u 2)
    (v w : Fin n) (hv : s v = X) (hw : s w = Y) :
    L12b_aux2 c (u 0) v w + L12b_aux2 c (u 1) v w + L12b_aux2 c (u 2) v w =
    if w = v ∨ Bad c s B v w then (0 : ℝ) else 1 := by
  classical
  let A : Finset C := if X ≠ Y then B else Bᶜ
  have mem (r : C) : r ∈ A ↔ (r ∈ B ↔ X ≠ Y) := by
    by_cases h : X = Y <;> simp [A, h]
  have hA : A.card = 3 := by
    unfold A
    split
    · exact hB
    exact complementSize hB
  have un : A = {u 0, u 1, u 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> exact (mem _).mpr (hu _)
    rw [hA]
    simp [h01, h02, h12]
  by_cases he : w = v
  · subst w
    simp [L12b_aux2]
  have good : (c s(v,w) = u 0 ∨ c s(v,w) = u 1 ∨ c s(v,w) = u 2) ↔
      (c s(v,w) ∈ B ↔ X ≠ Y) := by
    rw [← mem, un]
    simp
  simp only [L12b_aux2, he, false_or, Bad, hv, hw, ← good]
  by_cases h0 : c s(v,w) = u 0
  · simp [h0,h01,h02, Ne.symm he]
  by_cases h1 : c s(v,w) = u 1
  · simp [h1,h01.symm,h12, Ne.symm he]
  by_cases h2 : c s(v,w) = u 2 <;> simp [h0,h1,h2,h02.symm,h12.symm, Ne.symm he]

def L12b_aux10 (c : Paint n) (V W : Finset (Fin n)) (u : Pos → C) (e : ℝ) : Prop :=
  ∀ (f : Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ w ∈ W, 0 ≤ f w ∧ f w ≤ M) →
    ∀ v ∈ V,
      (∑ w ∈ W, f w) - e * M ≤
        L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ∧
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ≤
        ∑ w ∈ W, f w

set_option maxHeartbeats 600000 in
theorem L12b_aux11 (hn : 1000000000000000 ≤ n) (hB : B.card = 3)
    (herr : Few c s B (1 / 1000000000000000))
    {u : Pos → C} {X Y : Bool} (hu : ∀ i, u i ∈ B ↔ X ≠ Y)
    (h01 : u 0 ≠ u 1) (h02 : u 0 ≠ u 2) (h12 : u 1 ≠ u 2) :
    L12b_aux10 c (L12b_aux1 s X) (L12b_aux1 s Y) u (2 * (1 / 1000000000000000) * n) := by
  classical
  intro f M hM hf v hv
  let D := L12b_aux1 s Y
  let E := Finset.univ.filter fun w => Bad c s B v w
  let F := D.filter fun w => w = v ∨ Bad c s B v w
  have sub : F ⊆ insert v E := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | he
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have size : (F.card : ℝ) ≤ 2 * (1 / 1000000000000000) * n := by
    have h1 : (F.card : ℝ) ≤ (E.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have h2 : (E.card : ℝ) ≤ 1 / 1000000000000000 * n := herr v
    have h3 : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h1,h2,h3]
  have loss : (∑ w ∈ F, f w) ≤ 2 * (1 / 1000000000000000) * n * M := by
    calc
      _ ≤ ∑ _w ∈ F, M := Finset.sum_le_sum fun w hw => (hf w (Finset.mem_filter.mp hw).1).2
      _ = (F.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right size hM
  have pos : 0 ≤ ∑ w ∈ F, f w :=
    Finset.sum_nonneg fun w hw => (hf w (Finset.mem_filter.mp hw).1).1
  have eq : L12b_aux3 c D (u 0) f v + L12b_aux3 c D (u 1) f v + L12b_aux3 c D (u 2) f v =
      (∑ w ∈ D, f w) - ∑ w ∈ F, f w := by
    unfold L12b_aux3 F
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← add_mul, ← add_mul, L12b_aux9 (c := c) hB hu h01 h02 h12 v w
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2]
    split <;> simp
  rw [eq]
  exact ⟨sub_le_sub_left loss _, sub_le_self _ pos⟩

-- Row estimates apply to every function in a constant interval.
theorem L12b_aux12 {V W : Finset (Fin n)} {a : C} {L U l r : ℝ}
    (h : L12b_aux7 c V W a L U) {f : Fin n → ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hf : ∀ w ∈ W, l ≤ f w ∧ f w ≤ r) :
    ∀ v ∈ V, L * l ≤ L12b_aux3 c W a f v ∧ L12b_aux3 c W a f v ≤ U * r := by
  intro v hv
  constructor
  · refine (mul_le_mul_of_nonneg_right (h v hv).1 hl).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (hf w hw).1 (L12b_aux5 c a v w).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (h v hv).2 hr)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (hf w hw).2 (L12b_aux5 c a v w).1

-- Transpose one step. This also applies to a weighted sum in the repeat estimate.
theorem L12b_aux13 (c : Paint n) (V W : Finset (Fin n)) (a : C)
    (f g : Fin n → ℝ) :
    (∑ v ∈ V, g v * L12b_aux3 c W a f v) =
      ∑ w ∈ W, f w * L12b_aux3 c V a g w := by
  simp only [L12b_aux3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [L12b_aux4 c a v w]
  ring

-- Column estimates control the total after extending a suffix.
theorem L12b_aux14 {V W : Finset (Fin n)} {a : C} {L U : ℝ}
    (h : L12b_aux7 c W V a L U) {f : Fin n → ℝ} (hf : ∀ w ∈ W, 0 ≤ f w) :
    L * (∑ w ∈ W, f w) ≤ ∑ v ∈ V, L12b_aux3 c W a f v ∧
      (∑ v ∈ V, L12b_aux3 c W a f v) ≤ U * (∑ w ∈ W, f w) := by
  have eq := L12b_aux13 c V W a f (fun _ => 1)
  simp only [one_mul, L12b_aux3, mul_one] at eq
  unfold L12b_aux3
  rw [eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun w hw => ?_
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (h w hw).1 (hf w hw)
  · refine Finset.sum_le_sum fun w hw => ?_
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left (h w hw).2 (hf w hw)

-- A suffix has k more internal vertices after its current start.
def L12b_aux15 (V : Finset (Fin n)) (f : Fin n → ℝ) (N L U : ℝ) (k : ℕ) : Prop :=
  (∀ v ∈ V, 0 ≤ f v ∧ f v ≤ N^k) ∧
  L^(k+1) ≤ ∑ v ∈ V, f v ∧ (∑ v ∈ V, f v) ≤ U^(k+1)

theorem L12b_aux16 {V W : Finset (Fin n)} {a : C} {N L U : ℝ} {k : ℕ}
    (hl : 0 ≤ L) (hu : 0 ≤ U) (hN : U ≤ N)
    (h : L12b_aux7 c V W a L U) (ht : L12b_aux7 c W V a L U)
    {f : Fin n → ℝ} (hf : L12b_aux15 W f N L U k) :
    L12b_aux15 V (L12b_aux3 c W a f) N L U (k+1) := by
  have hn := hu.trans hN
  have hm := L12b_aux14 (f := f) ht fun w hw => (hf.1 w hw).1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv' := L12b_aux12 (f := f) h le_rfl (pow_nonneg hn k) hf.1 v hv
    rw [mul_zero] at hv'
    rw [pow_succ' N k]
    exact ⟨hv'.1,
      hv'.2.trans (mul_le_mul_of_nonneg_right hN (pow_nonneg hn k))⟩
  · rw [pow_succ' L (k+1)]
    exact (mul_le_mul_of_nonneg_left hf.2.1 hl).trans hm.1
  · rw [pow_succ' U (k+1)]
    exact hm.2.trans (mul_le_mul_of_nonneg_left hf.2.2 hu)

theorem L12b_aux17 {V W : Finset (Fin n)} {u : Pos → C} {N L U e : ℝ} {k : ℕ}
    (hn : 0 ≤ N) (h : L12b_aux10 c V W u e)
    {f : Fin n → ℝ} (hf : L12b_aux15 W f N L U k) :
    ∀ v ∈ V, L^(k+1) - e * N^k ≤
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ∧
      L12b_aux3 c W (u 0) f v + L12b_aux3 c W (u 1) f v + L12b_aux3 c W (u 2) f v ≤
        U^(k+1) := by
  intro v hv
  have z := h f _ (pow_nonneg hn k) hf.1 v hv
  exact ⟨(sub_le_sub_right hf.2.1 _).trans z.1, z.2.trans hf.2.2⟩

-- Data used in both the free and the repeated sums. The function h counts
-- the two-edge tails starting on Y.
def L12b_aux18 (c : Paint n) (X Y : Finset (Fin n)) (u : Pos → C)
    (h : Fin n → ℝ) (N : ℝ) : Prop :=
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let U := N / 6
  (∀ i, L12b_aux7 c X Y (u i) L U) ∧ (∀ i, L12b_aux7 c Y X (u i) L U) ∧
  L12b_aux10 c X Y u e ∧ L12b_aux10 c Y X u e ∧ L12b_aux15 Y h N L U 1

set_option maxHeartbeats 600000 in
theorem L12b_aux19 (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} {u : Pos → C} {b d : C} (hw : Labels c s B x y u b d) :
    L12b_aux18 c (L12b_aux1 s (s x)) (L12b_aux1 s (s y)) u
      (L12b_aux3 c (L12b_aux1 s (!(s x))) b (L12b_aux2 c d y)) n := by
  have hin := hw.2.2.2 0 1 2 (by decide) (by decide) (by decide)
  have h01 : u 0 ≠ u 1 := hin.ne (show (0 : C) ≠ 1 by decide)
  have h02 : u 0 ≠ u 2 := hin.ne (show (0 : C) ≠ 2 by decide)
  have h12 : u 1 ≠ u 2 := hin.ne (show (1 : C) ≠ 2 by decide)
  have hrev (i : Pos) : u i ∈ B ↔ s y ≠ s x := (hw.1 i).trans ne_comm
  refine ⟨fun i => L12b_aux8 hn hr hb herr (hw.1 i),
    fun i => L12b_aux8 hn hr hb herr (hrev i),
    L12b_aux11 hn hB herr hw.1 h01 h02 h12, L12b_aux11 hn hB herr hrev h01 h02 h12, ?_⟩
  have flip : s x = s y ↔ s y ≠ !(s x) := by
    cases s x <;> cases s y <;> decide
  have hb' := hw.2.1.trans flip
  have hd' := hw.2.2.1.trans flip
  have hb'' := hb'.trans ne_comm
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine L12b_aux16 (k := 0) (by linarith only [hn']) (by positivity)
    (by linarith only [hn']) (L12b_aux8 hn hr hb herr hb') (L12b_aux8 hn hr hb herr hb'') ?_
  have hy : y ∈ L12b_aux1 s (s y) := by simp [L12b_aux1]
  refine ⟨fun z _ => ?_, ?_⟩
  · rw [pow_zero]
    exact L12b_aux5 c d y z
  · simpa using L12b_aux8 hn hr hb herr hd' y hy

theorem L12b_aux20 (c : Paint n) (W : Finset (Fin n)) (a : C)
    (f g h : Fin n → ℝ) (v : Fin n) :
    L12b_aux3 c W a (fun w => f w + g w + h w) v =
      L12b_aux3 c W a f v + L12b_aux3 c W a g v + L12b_aux3 c W a h v := by
  simp only [L12b_aux3, mul_add, Finset.sum_add_distrib]

-- The three alternatives correspond to zero, one or two fixed initial steps.
set_option maxHeartbeats 1200000 in
theorem L12b_aux21 {N : ℝ} (hn : 0 < N) :
    let e := 2 * (1 / 1000000000000000) * N
    let L := N / 6 - e
    let U := N / 6
    0 ≤ L^3 - e * N^2 ∧ 0 ≤ L^2 - e * N^1 ∧
    ∀ r : ℝ, (L^4 - e * N^3 ≤ r ∨ L * (L^3 - e * N^2) ≤ r ∨
      L * (L * (L^2 - e * N^1)) ≤ r) → r ≤ U^4 →
      |r / N^4 - 1 / 1296| ≤ 1 / 100000000000 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linarith only [pow_nonneg hn.le 3]
  · linarith only [pow_nonneg hn.le 2]
  intro r hr hu
  have lower : 1/1296 - 1/100000000000 ≤ r / N^4 := by
    rw [le_div_iff₀ (pow_pos hn 4)]
    rcases hr with h | h | h <;> linarith only [h, pow_nonneg hn.le 4]
  have upper : r / N^4 ≤ 1/1296 := by
    rw [div_le_iff₀ (pow_pos hn 4)]
    linarith only [hu]
  rw [abs_le]
  constructor <;> linarith only [lower,upper]

set_option maxHeartbeats 1500000 in
theorem L12b_aux22 {X Y : Finset (Fin n)} {x : Fin n} {u : Pos → C}
    {h : Fin n → ℝ} {N : ℝ} (hn : 0 < N) (hx : x ∈ X)
    (hd : L12b_aux18 c X Y u h N) :
    Free (fun i j l => L12b_aux3 c Y (u i)
      (L12b_aux3 c X (u j) (L12b_aux3 c Y (u l) h)) x / N^4) := by
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let U := N / 6
  have hl : 0 ≤ L := by unfold L e; linarith
  have hu : 0 ≤ U := by unfold U; positivity
  have hu' : U ≤ N := by unfold U; linarith
  obtain ⟨hxy,hyx,fxy,fyx,hs⟩ := hd
  obtain ⟨p3,p2,finish⟩ := L12b_aux21 hn
  intro i j
  have ht := L12b_aux16 hl hu hu' (hxy j) (hyx j) hs
  have hq := L12b_aux16 hl hu hu' (hyx i) (hxy i) ht
  simp only [← add_div]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := L12b_aux17 hn.le fxy hq x hx
    exact finish _ (.inl h1.1) h1.2
  · have h2 := L12b_aux12 (hxy i) p3 (pow_nonneg hu 3)
      (L12b_aux17 hn.le fyx ht) x hx
    rw [L12b_aux20] at h2
    refine finish _ (.inr (.inl h2.1)) ?_
    rw [pow_succ' U 3]
    exact h2.2
  · have h3 := L12b_aux12 (hyx j) p2 (pow_nonneg hu 2)
      (L12b_aux17 hn.le fxy hs)
    have h4 := L12b_aux12 (hxy i) (mul_nonneg hl p2) (mul_nonneg hu (pow_nonneg hu 2))
      h3 x hx
    have hadd := funext (L12b_aux20 c X (u j) (L12b_aux3 c Y (u 0) h)
      (L12b_aux3 c Y (u 1) h) (L12b_aux3 c Y (u 2) h))
    rw [hadd, L12b_aux20] at h4
    refine finish _ (.inr (.inr h4.1)) ?_
    rw [pow_succ' U 3, pow_succ' U 2]
    exact h4.2

theorem L12b (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} (hxy : Bad c s B x y) {u : Pos → C} {b d : C}
    (hw : Labels c s B x y u b d) : Free (densities c s x y u b d) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : x ∈ L12b_aux1 s (s x) := by simp [L12b_aux1]
  have h := L12b_aux22 hpos hx (L12b_aux19 hn hr hb hB herr hw)
  intro i j
  simp only [L12b_aux6 c s hxy.1]
  exact h i j

-- Weight the vertices available for both positions 1 and 3 by their tail count.
-- For each middle vertex, the squared weighted sum is at most N times
-- the number of repeated-colour walks through that vertex.
theorem L12c_aux1 (c : Paint n) (Y : Finset (Fin n)) (a : C) (x v : Fin n)
    {h : Fin n → ℝ} {N : ℝ} (hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N) :
    (L12b_aux3 c Y a (fun w => L12b_aux2 c a x w * h w) v)^2 ≤
      N * (L12b_aux3 c Y a h v * L12b_aux3 c Y a (L12b_aux2 c a x) v) := by
  let g := fun w => L12b_aux2 c a x w * h w
  have hg : 0 ≤ L12b_aux3 c Y a g v := by
    exact Finset.sum_nonneg fun w hw => mul_nonneg (L12b_aux5 c a v w).1
      (mul_nonneg (L12b_aux5 c a x w).1 (hh w hw).1)
  have hp : 0 ≤ L12b_aux3 c Y a h v :=
    Finset.sum_nonneg fun w hw => mul_nonneg (L12b_aux5 c a v w).1 (hh w hw).1
  have h1 : L12b_aux3 c Y a g v ≤ L12b_aux3 c Y a h v := by
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (L12b_aux5 c a v w).1
    exact mul_le_of_le_one_left (hh w hw).1 (L12b_aux5 c a x w).2
  have h2 : L12b_aux3 c Y a g v ≤ N * L12b_aux3 c Y a (L12b_aux2 c a x) v := by
    unfold L12b_aux3
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    unfold g
    rw [← mul_assoc, mul_comm N]
    exact mul_le_mul_of_nonneg_left (hh w hw).2
      (mul_nonneg (L12b_aux5 c a v w).1 (L12b_aux5 c a x w).1)
  rw [sq, mul_left_comm N]
  exact mul_le_mul h1 h2 hg hp

-- Sum a tangent lower bound on the squares, with an arbitrary slope 2t.
set_option maxHeartbeats 600000 in
theorem L12c_aux2 {X Y : Finset (Fin n)} {a : C} (x : Fin n)
    {h : Fin n → ℝ} {N L U t : ℝ} (hX : (X.card : ℝ) ≤ N)
    (ht : 0 ≤ t) (hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N)
    (hd : L12b_aux7 c Y X a L U) :
    2 * t * (L * L12b_aux3 c Y a h x) ≤
      N * L12b_aux3 c Y a (L12b_aux3 c X a (L12b_aux3 c Y a h)) x + N * t^2 := by
  let g := fun w => L12b_aux2 c a x w * h w
  let A := L12b_aux3 c Y a g
  let P := L12b_aux3 c Y a h
  let Q := L12b_aux3 c Y a (L12b_aux2 c a x)
  have hg (w) (hw : w ∈ Y) : 0 ≤ g w :=
    mul_nonneg (L12b_aux5 c a x w).1 (hh w hw).1
  have low : L * L12b_aux3 c Y a h x ≤ ∑ v ∈ X, A v :=
    (L12b_aux14 hd hg).1
  have bound (v) : 2 * t * A v ≤ N * (P v * Q v) + t^2 := by
    have ha : (A v)^2 ≤ N * (P v * Q v) := L12c_aux1 c Y a x v hh
    linarith only [ha, sq_nonneg (A v - t)]
  have eq : L12b_aux3 c Y a (L12b_aux3 c X a P) x = ∑ v ∈ X, P v * Q v :=
    L12b_aux13 c Y X a P (L12b_aux2 c a x)
  rw [eq]
  calc
    _ ≤ 2 * t * ∑ v ∈ X, A v := mul_le_mul_of_nonneg_left low (by positivity)
    _ ≤ ∑ v ∈ X, (N * (P v * Q v) + t^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => bound v
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hX (sq_nonneg t))

set_option maxHeartbeats 1200000 in
theorem L12c_aux3 {X Y : Finset (Fin n)} {x : Fin n} {u : Pos → C}
    {h : Fin n → ℝ} {N : ℝ} (hn : 0 < N) (hx : x ∈ X) (hX : (X.card : ℝ) ≤ N)
    (hd : L12b_aux18 c X Y u h N) :
    Repeats (fun i j l => L12b_aux3 c Y (u i)
      (L12b_aux3 c X (u j) (L12b_aux3 c Y (u l) h)) x / N^4) := by
  let e := 2 * (1 / 1000000000000000) * N
  let L := N / 6 - e
  let t := N^2 / 1000
  have hl : 0 ≤ L := by unfold L e; linarith
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨-,hyx,fxy,-,hs⟩ := hd
  have hh : ∀ w ∈ Y, 0 ≤ h w ∧ h w ≤ N := by simpa using hs.1
  have bound (i : Pos) := L12c_aux2 x hX ht hh (hyx i)
  have total : L^2 - e * N ≤ L12b_aux3 c Y (u 0) h x +
      L12b_aux3 c Y (u 1) h x + L12b_aux3 c Y (u 2) h x := by
    simpa only [pow_one] using (L12b_aux17 hn.le fxy hs x hx).1
  have low := mul_le_mul_of_nonneg_left total (show 0 ≤ 2 * t * L by positivity)
  unfold Repeats
  simp only [← add_div]
  rw [le_div_iff₀ (pow_pos hn 4)]
  apply le_of_mul_le_mul_left _ hn
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  dsimp only [t,L,e] at h0 h1 h2 low
  linarith only [low,h0,h1,h2,pow_pos hn 5]

theorem L12c (hn : 1000000000000000 ≤ n) (hr : n % 6 = 1) (hb : Balanced c)
    (hB : B.card = 3) (herr : Few c s B (1 / 1000000000000000))
    {x y : Fin n} (hxy : Bad c s B x y) {u : Pos → C} {b d : C}
    (hw : Labels c s B x y u b d) : Repeats (densities c s x y u b d) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : x ∈ L12b_aux1 s (s x) := by simp [L12b_aux1]
  have hX : ((L12b_aux1 s (s x)).card : ℝ) ≤ n := by
    have h : (L12b_aux1 s (s x)).card ≤ n := by
      simpa using Finset.card_le_univ (L12b_aux1 s (s x))
    exact_mod_cast h
  have h := L12c_aux3 hpos hx hX (L12b_aux19 hn hr hb hB herr hw)
  unfold Repeats
  simp only [L12b_aux6 c s hxy.1]
  exact h

-- The unrestricted sum minus the three pair equalities, after cancellation.
theorem L12d {W : Counts} (hf : Free W) (hr : Repeats W) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ 1 / 10000000000 < W i j l := by
  by_contra! h
  unfold Repeats at hr
  have low (i j) := (abs_le.mp (hf i j).1).1
  have mid (i) := (abs_le.mp (hf i i).2.1).2
  have last (i) := (abs_le.mp (hf i i).2.2).2
  linarith only [hr, low 0 1, low 1 0, low 0 2, low 2 0, low 1 2, low 2 1,
    mid 0, mid 1, mid 2, last 0, last 1, last 2,
    h 0 1 2 (by decide) (by decide) (by decide), h 0 2 1 (by decide) (by decide) (by decide),
    h 1 0 2 (by decide) (by decide) (by decide), h 1 2 0 (by decide) (by decide) (by decide),
    h 2 0 1 (by decide) (by decide) (by decide), h 2 1 0 (by decide) (by decide) (by decide)]

def freeSlots (r : C) := ((Finset.univ.erase (0 : C)).erase 5).erase r

def clashes (x y : Fin n) (p : C × C) : Finset (C → Fin n) :=
  Finset.univ.filter fun f => f 0 = x ∧ f 5 = y ∧ p.1 ≠ 0 ∧ p.1 ≠ 5 ∧
    p.1 ≠ p.2 ∧ f p.1 = f p.2

theorem clashBound (x y : Fin n) (p : C × C) : (clashes x y p).card ≤ n^3 := by
  classical
  by_cases h : (clashes x y p).Nonempty
  · obtain ⟨f, hf⟩ := h
    obtain ⟨-, -, h0, h5, hne, -⟩ := (Finset.mem_filter.mp hf).2
    have size : ∀ r : C, r ≠ 0 → r ≠ 5 → (freeSlots r).card = 3 := by decide +kernel
    let R := ↥(freeSlots p.1)
    let drop : (C → Fin n) → R → Fin n := fun g t => g t.val
    calc
      _ ≤ (Finset.univ : Finset (R → Fin n)).card := by
        refine Finset.card_le_card_of_injOn drop (fun _ _ => Finset.mem_univ _) ?_
        intro u hu v hv eq
        obtain ⟨u0, u5, -, -, -, up⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨v0, v5, -, -, -, vp⟩ := (Finset.mem_filter.mp hv).2
        have rest (i : C) (hi : i ≠ p.1) : u i = v i := by
          by_cases hi0 : i = 0
          · subst i
            exact u0.trans v0.symm
          by_cases hi5 : i = 5
          · subst i
            exact u5.trans v5.symm
          exact congrFun eq (⟨i, by simp [freeSlots, hi, hi0, hi5]⟩ : R)
        funext i
        by_cases hi : i = p.1
        · subst i
          exact up.trans ((rest _ hne.symm).trans vp.symm)
        exact rest _ hi
      _ = n^3 := by simp [R, size _ h0 h5]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem L12e (hn : 1000000000000000 ≤ n) {x y : Fin n} (hxy : x ≠ y)
    {w : C → C} (hw : Function.Injective w)
    (hbig : 1 / 10000000000 < ((walks c s x y w).card : ℝ) / (n : ℝ)^4) :
    ∃ f, RainbowC6 c f := by
  classical
  by_contra hno
  have sub : walks c s x y w ⊆ Finset.univ.biUnion (clashes x y) := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    obtain ⟨h0, h5, -, -, -, -, hed⟩ := h
    have hni : ¬ Function.Injective f := by
      intro hin
      apply hno
      refine ⟨f, hin, ?_⟩
      have he : (fun i : C => c s(f i, f (i+1))) = w := funext fun i => (hed i).2
      rw [he]
      exact hw
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨r, t, he, hne⟩ := hni
    have add (i j : C) (hi : i ≠ 0 ∧ i ≠ 5) (hd : i ≠ j) (heq : f i = f j) :
        f ∈ Finset.univ.biUnion (clashes x y) :=
      Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h5, hi.1, hi.2, hd, heq⟩⟩
    by_cases hr : r ≠ 0 ∧ r ≠ 5
    · exact add r t hr hne he
    by_cases ht : t ≠ 0 ∧ t ≠ 5
    · exact add t r ht hne.symm he.symm
    have ends (i : C) (hh : ¬ (i ≠ 0 ∧ i ≠ 5)) : i = 0 ∨ i = 5 := by tauto
    rcases ends r hr with rfl | rfl <;> rcases ends t ht with rfl | rfl <;> grind
  have bound : (walks c s x y w).card ≤ 36 * n^3 := by
    calc
      _ ≤ (Finset.univ.biUnion (clashes x y)).card := Finset.card_le_card sub
      _ ≤ ∑ p, (clashes x y p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : C × C, n^3 := Finset.sum_le_sum fun p _ => clashBound x y p
      _ = _ := by simp [C]
  have hn' : (1000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have b : ((walks c s x y w).card : ℝ) ≤ 36 * (n : ℝ)^3 := by exact_mod_cast bound
  have hpos : 0 < (n : ℝ) := by linarith
  have hlarge := (lt_div_iff₀ (pow_pos hpos 4)).mp hbig
  have hmul := mul_le_mul_of_nonneg_right hn' (pow_nonneg hpos.le 3)
  linarith only [hlarge, b, hmul, pow_nonneg hpos.le 3]

theorem L12 :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 → ∀ c : Paint n,
      Balanced c → ∀ s B, Finset.card B = 3 → Few c s B a →
      ∀ x y, Bad c s B x y → ∃ f, RainbowC6 c f := by
  refine ⟨1 / 1000000000000000, by norm_num, 1000000000000000, ?_⟩
  intro n hn hr c hb s B hB herr x y hxy
  obtain ⟨u, b, d, hw⟩ := L12a hB hxy
  have hf := L12b hn hr hb hB herr hxy hw
  have hrp := L12c hn hr hb hB herr hxy hw
  obtain ⟨i, j, l, hij, hil, hjl, hbig⟩ := L12d hf hrp
  exact L12e (c := c) (s := s) hn hxy.1 (hw.2.2.2 i j l hij hil hjl) hbig

end Decomp

open Decomp in
theorem main_proof : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → ∃ f : Fin 6 → Fin n, RainbowC6 c f := by
  obtain ⟨a, ha, M, hM⟩ := L12
  let e : ℝ := min (a / 100) (1 / 10000000000)
  have he : Tiny e := ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩
  obtain ⟨N, hN⟩ := L1 e he.1
  refine ⟨max (max N M) 10000000000, ?_⟩
  intro n hn hr c hb
  obtain ⟨hnm, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hnm
  by_contra hno
  obtain ⟨S, k, hm, hx⟩ := hN n hnN hr c hb hno
  have hf := L2 hm
  obtain ⟨hg, hl⟩ := L3 (c := c) he hm hf
  have ho := L4 hn' hr hb he hx hf hg
  obtain ⟨s, hs, hc⟩ := L5 hx hf hl ho
  obtain ⟨H, hd⟩ := L6 hn' hr hb he hx hf hl hc
  have ht := L7 hn' hr hb he hx hm hf hl hs hc hd
  have hk : Tiny k := ⟨hx.scales.1, hx.scales.2.trans he.2⟩
  have hnb := L8 hn' hb hk hd ht
  obtain ⟨B, hB, hfew⟩ := L10 hn' hk hd (L9 hn' hr hb hk hs hd ht hnb)
  obtain ⟨x, y, hxy⟩ := L11 hr hb hs hB
  have hka : 100 * k ≤ a := by
    have hke := hx.scales.2.trans (show e ≤ a / 100 from min_le_left _ _)
    linarith
  have hsmall : Few c s B a :=
    fun z => (hfew z).trans (mul_le_mul_of_nonneg_right hka (Nat.cast_nonneg n))
  exact hno (hM n hnM hr c hb s B hB hsmall x y hxy)

end OMA.S_erdos_811
theorem OMA.solution : type_of% @OMA.S_erdos_811.main := OMA.S_erdos_811.main_proof
