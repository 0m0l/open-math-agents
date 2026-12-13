import OMAReductions.R_mo_319175_R1

-- Step mo-319175.R1.H2: hypothesis H2 of reduction mo-319175.R1
-- Credit: @alinamuliak
-- H2 := ∀ G : Set (ℤ × ℤ),     (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,       Set.InjOn b (Set.Iio l) →       (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →       (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →       ∃ j : ℕ, j < l ∧ b j ∈ G) →     ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧       ∀ n : ℕ, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1

-- Method: planar duality on the square grid by a row-parity (Sperner type) count.
-- Koenig's lemma for self-avoiding king paths; if there is none of some length, the king
-- cluster of the origin is finite, and a parity count around 2x2 blocks gives a
-- nearest-neighbour chain of cells outside the set that crosses from top to bottom.
namespace MoatDual

/-- A nearest-neighbour path of `l` distinct cells inside the square of its own length. -/
def IsChain (l : ℕ) (b : ℕ → ℤ × ℤ) : Prop :=
  Set.InjOn b (Set.Iio l) ∧
  (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) ∧
  (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ))

def KingStep (p q : ℤ × ℤ) : Prop := |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1

/-- The step in bundled form: a set of cells meeting every long chain contains an infinite
injective king path. -/
def H2 : Prop :=
  ∀ G : Set (ℤ × ℤ),
    (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ, IsChain l b → ∃ j : ℕ, j < l ∧ b j ∈ G) →
    ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧
      ∀ n : ℕ, KingStep (c n) (c (n + 1))

/-- A self-avoiding king path of `n` steps from the origin inside `S`. -/
def SAW (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) : Prop :=
  c 0 = (0, 0) ∧ Set.InjOn c (Set.Iic n) ∧ (∀ j : ℕ, j < n → KingStep (c j) (c (j + 1))) ∧
    ∀ j : ℕ, j ≤ n → c j ∈ S

lemma SAW.mono {S : Set (ℤ × ℤ)} {n n' : ℕ} {c : ℕ → ℤ × ℤ} (h : SAW S n c) (hn : n' ≤ n) :
    SAW S n' c :=
  ⟨h.1, h.2.1.mono (Set.Iic_subset_Iic.mpr hn), fun j hj => h.2.2.1 j (lt_of_lt_of_le hj hn),
    fun j hj => h.2.2.2 j (le_trans hj hn)⟩

/-- The initial segment `c 0 .. c n` extends to self-avoiding king paths of every length. -/
def Ext (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) : Prop :=
  ∀ N : ℕ, n ≤ N → ∃ c' : ℕ → ℤ × ℤ, SAW S N c' ∧ ∀ j : ℕ, j ≤ n → c' j = c j

noncomputable def kingNbrs (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).image (fun d => (p.1 + d.1, p.2 + d.2))

lemma mem_kingNbrs {p q : ℤ × ℤ} (h : KingStep p q) : q ∈ kingNbrs p := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  simp only [kingNbrs, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨q.1 - p.1, q.2 - p.2, ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩, by ext <;> simp⟩

lemma ext_step (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) (h : Ext S n c) :
    ∃ c2 : ℕ → ℤ × ℤ, Ext S (n + 1) c2 ∧ ∀ j : ℕ, j ≤ n → c2 j = c j := by
  by_contra hcon
  have h1 : ∀ v : ℤ × ℤ, ∃ N : ℕ, n + 1 ≤ N ∧
      ∀ c' : ℕ → ℤ × ℤ, SAW S N c' → ¬ ∀ j : ℕ, j ≤ n + 1 → c' j = Function.update c (n + 1) v j := by
    intro v
    by_contra h2
    apply hcon
    refine ⟨Function.update c (n + 1) v, ?_, ?_⟩
    · intro N hN
      by_contra h3
      apply h2
      exact ⟨N, hN, fun c' hc' hag => h3 ⟨c', hc', hag⟩⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
  choose Nf hNf using h1
  obtain ⟨c', hc', hag⟩ := h ((kingNbrs (c n)).sup Nf + (n + 1)) (by omega)
  have hv : c' (n + 1) ∈ kingNbrs (c n) := by
    rw [← hag n le_rfl]
    exact mem_kingNbrs (hc'.2.2.1 n (by omega))
  have hle : Nf (c' (n + 1)) ≤ (kingNbrs (c n)).sup Nf + (n + 1) :=
    le_trans (Finset.le_sup hv) (Nat.le_add_right _ _)
  apply (hNf (c' (n + 1))).2 c' (hc'.mono hle)
  intro j hj
  by_cases hjn : j = n + 1
  · subst hjn
    simp
  · rw [Function.update_of_ne hjn]
    exact hag j (by omega)

/-- Koenig's lemma for self-avoiding king paths from the origin. -/
theorem konig (S : Set (ℤ × ℤ)) (h : ∀ n : ℕ, ∃ c : ℕ → ℤ × ℤ, SAW S n c) :
    ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, KingStep (c n) (c (n + 1))) ∧
      ∀ n : ℕ, c n ∈ S := by
  have h0 : Ext S 0 (fun _ => (0, 0)) := by
    intro N _
    obtain ⟨c', hc'⟩ := h N
    refine ⟨c', hc', fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hc'.1
  choose nxt hnxt using ext_step S
  let F : (n : ℕ) → {c : ℕ → ℤ × ℤ // Ext S n c} := fun n =>
    Nat.rec (motive := fun n => {c : ℕ → ℤ × ℤ // Ext S n c}) ⟨fun _ => (0, 0), h0⟩
      (fun n p => ⟨nxt n p.1 p.2, (hnxt n p.1 p.2).1⟩) n
  have hF : ∀ n j : ℕ, j ≤ n → (F (n + 1)).1 j = (F n).1 j :=
    fun n j hj => (hnxt n (F n).1 (F n).2).2 j hj
  have hagree : ∀ n m j : ℕ, j ≤ n → n ≤ m → (F m).1 j = (F n).1 j := by
    intro n m j hj hnm
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hF m j (by omega), ih]
  have key : ∀ i j : ℕ, i < j → (F i).1 i ≠ (F j).1 j := by
    intro i j hij heq
    obtain ⟨c', hc', hag⟩ := (F j).2 j le_rfl
    have e1 : c' i = (F i).1 i := by rw [hag i hij.le, hagree i j i le_rfl hij.le]
    have e2 : c' j = (F j).1 j := hag j le_rfl
    have := hc'.2.1 (Set.mem_Iic.mpr hij.le) (Set.mem_Iic.mpr le_rfl) (by rw [e1, e2, heq])
    omega
  refine ⟨fun n => (F n).1 n, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  · intro n
    obtain ⟨c', hc', hag⟩ := (F (n + 1)).2 (n + 1) le_rfl
    have e1 : c' n = (F n).1 n := by rw [hag n (by omega), hF n n le_rfl]
    have e2 : c' (n + 1) = (F (n + 1)).1 (n + 1) := hag (n + 1) le_rfl
    have := hc'.2.2.1 n (by omega)
    rw [e1, e2] at this
    exact this
  · intro n
    obtain ⟨c', hc', hag⟩ := (F n).2 n le_rfl
    have := hc'.2.2.2 n le_rfl
    rw [hag n le_rfl] at this
    exact this

/-- The square of cells of sup-norm at most `m`. -/
def Sq (m : ℕ) : Set (ℤ × ℤ) := {p | |p.1| ≤ (m : ℤ) ∧ |p.2| ≤ (m : ℤ)}

lemma Sq_finite (m : ℕ) : (Sq m).Finite :=
  Set.Finite.subset ((Set.finite_Icc (-(m : ℤ)) m).prod (Set.finite_Icc (-(m : ℤ)) m))
    (fun _ hp => ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩)

/-- Planar duality on the square grid (shown below as `boundaryCircuit`): if `S` contains the
square `Sq m` and the king cluster of the origin in `S` is finite (no self-avoiding king path of
some length `n`), then the complement of `S` contains a chain of at least `m` cells. -/
def BoundaryCircuit : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (m : ℕ), Sq m ⊆ S → (∃ n : ℕ, ¬ ∃ c : ℕ → ℤ × ℤ, SAW S n c) →
    ∃ (l : ℕ) (b : ℕ → ℤ × ℤ), m ≤ l ∧ IsChain l b ∧ ∀ j : ℕ, j < l → b j ∉ S

theorem H2_of_boundaryCircuit (hB : BoundaryCircuit) : H2 := by
  intro G hG
  obtain ⟨l₀, hG⟩ := hG
  have hall : ∀ n : ℕ, ∃ c : ℕ → ℤ × ℤ, SAW (G ∪ Sq l₀) n c := by
    by_contra hcon
    rw [not_forall] at hcon
    obtain ⟨l, b, hl, hb, hout⟩ := hB (G ∪ Sq l₀) l₀ Set.subset_union_right hcon
    obtain ⟨j, hj, hjG⟩ := hG l hl b hb
    exact hout j hj (Or.inl hjG)
  obtain ⟨c, hinj, hstep, hmem⟩ := konig _ hall
  have hpre : (c ⁻¹' Sq l₀).Finite := (Sq_finite l₀).preimage hinj.injOn
  obtain ⟨N, hN⟩ := hpre.bddAbove
  refine ⟨fun n => c (n + N + 1), ?_, ?_, ?_⟩
  · intro a b hab
    have := hinj hab
    omega
  · intro n
    rcases hmem (n + N + 1) with h | h
    · exact h
    · exfalso
      have := hN h
      omega
  · intro n
    have := hstep (n + N + 1)
    show KingStep (c (n + N + 1)) (c (n + 1 + N + 1))
    rw [show n + 1 + N + 1 = n + N + 1 + 1 by omega]
    exact this

namespace PlanarDual

/-- Nearest-neighbour step. -/
def NN (p q : ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2 - p.2| = 1

lemma NN.symm {p q : ℤ × ℤ} (h : NN p q) : NN q p := by
  unfold NN at *
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
  exact h

lemma nn_right (x y : ℤ) : NN (x, y) (x + 1, y) := by simp [NN]

lemma nn_up (x y : ℤ) : NN (x, y) (x, y + 1) := by simp [NN]

lemma king_symm {p q : ℤ × ℤ} (h : KingStep p q) : KingStep q p := by
  unfold KingStep at *
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
  exact h

lemma exists_walk {α : Type*} {R : α → α → Prop} {s e : α} (h : Relation.ReflTransGen R s e) :
    ∃ (l : ℕ) (b : ℕ → α), b 0 = s ∧ b l = e ∧ ∀ j : ℕ, j < l → R (b j) (b (j + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => s, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @tail u v _ hr ih =>
    obtain ⟨l, b, h0, hl, hs⟩ := ih
    refine ⟨l + 1, fun k => if k ≤ l then b k else v, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro j hj
      by_cases hjl : j + 1 ≤ l
      · have h1 : j ≤ l := by omega
        simp only [h1, hjl, if_true]
        exact hs j (by omega)
      · have hj' : j = l := by omega
        subst hj'
        simp only [le_refl, if_true, hjl, if_false]
        rw [hl]
        exact hr

/-- A shortest walk is injective. -/
lemma exists_path {α : Type*} {R : α → α → Prop} {s e : α} (h : Relation.ReflTransGen R s e) :
    ∃ (l : ℕ) (b : ℕ → α), b 0 = s ∧ b l = e ∧ (∀ j : ℕ, j < l → R (b j) (b (j + 1))) ∧
      Set.InjOn b (Set.Iic l) := by
  classical
  have hex : ∃ l : ℕ, ∃ b : ℕ → α, b 0 = s ∧ b l = e ∧ ∀ j : ℕ, j < l → R (b j) (b (j + 1)) :=
    exists_walk h
  have hmin : ∀ l' : ℕ, l' < Nat.find hex →
      ¬ ∃ b : ℕ → α, b 0 = s ∧ b l' = e ∧ ∀ j : ℕ, j < l' → R (b j) (b (j + 1)) :=
    fun l' hl' => Nat.find_min hex hl'
  obtain ⟨b, h0, hl, hs⟩ := Nat.find_spec hex
  generalize Nat.find hex = l at hmin hl hs
  have key : ∀ i j : ℕ, i < j → j ≤ l → b i ≠ b j := by
    intro i j hij hjl heq
    apply hmin (l - (j - i)) (by omega)
    refine ⟨fun k => if k ≤ i then b k else b (k + (j - i)), ?_, ?_, ?_⟩
    · simp [h0]
    · by_cases hc : l - (j - i) ≤ i
      · have h1 : j = l := by omega
        have h2 : l - (j - i) = i := by omega
        simp only [hc, if_true]
        rw [h2, heq, h1, hl]
      · simp only [hc, if_false]
        rw [show l - (j - i) + (j - i) = l by omega, hl]
    · intro k hk
      by_cases hk1 : k + 1 ≤ i
      · have h1 : k ≤ i := by omega
        simp only [h1, hk1, if_true]
        exact hs k (by omega)
      · by_cases hk2 : k ≤ i
        · have hki : k = i := by omega
          subst hki
          simp only [le_refl, if_true, hk1, if_false]
          rw [heq, show k + 1 + (j - k) = j + 1 by omega]
          exact hs j (by omega)
        · simp only [hk2, hk1, if_false]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  refine ⟨l, b, h0, hl, hs, ?_⟩
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 hj hij
  · exact key j i h1 hi hij.symm

lemma tele (g : ℕ → ZMod 2) (a : ℕ) :
    ∑ x ∈ Finset.range a, (g x + g (x + 1)) = g 0 + g a := by
  induction a with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have h := CharTwo.add_self_eq_zero (g a)
    linear_combination h

open Classical in
/-- Indicator (mod 2) that the side between `p` and `q` separates `A` from `Zs`. -/
noncomputable def act (A Zs : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : ZMod 2 :=
  if (p ∈ A ∧ q ∈ Zs) ∨ (p ∈ Zs ∧ q ∈ A) then 1 else 0

open Classical in
lemma act_comm (A Zs : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : act A Zs p q = act A Zs q p := by
  unfold act
  exact if_congr ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
    fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩ rfl rfl

open Classical in
lemma corner_prop (a0 a1 a2 a3 z0 z1 z2 z3 : Prop)
    (h0 : z0 → ¬ a0) (h1 : z1 → ¬ a1) (h2 : z2 → ¬ a2) (h3 : z3 → ¬ a3)
    (s01 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a0 → ¬ a1 → (z0 ↔ z1))
    (s12 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a1 → ¬ a2 → (z1 ↔ z2))
    (s23 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a2 → ¬ a3 → (z2 ↔ z3))
    (s30 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a3 → ¬ a0 → (z3 ↔ z0)) :
    (if (a0 ∧ z1) ∨ (z0 ∧ a1) then (1 : ZMod 2) else 0) +
      (if (a1 ∧ z2) ∨ (z1 ∧ a2) then (1 : ZMod 2) else 0) +
      (if (a2 ∧ z3) ∨ (z2 ∧ a3) then (1 : ZMod 2) else 0) +
      (if (a3 ∧ z0) ∨ (z3 ∧ a0) then (1 : ZMod 2) else 0) = 0 := by
  by_cases c0 : a0 <;> by_cases c1 : a1 <;> by_cases c2 : a2 <;> by_cases c3 : a3 <;>
    by_cases d0 : z0 <;> by_cases d1 : z1 <;> by_cases d2 : z2 <;> by_cases d3 : z3 <;>
    simp_all <;> decide

/-- Cells of the box `[1,a] x [lo,hi]` outside `A` that are king-adjacent to `A`. -/
def D (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ (a : ℤ) ∧ lo ≤ p.2 ∧ p.2 ≤ hi ∧ p ∉ A ∧ ∃ q ∈ A, KingStep p q}

/-- Cells of `D` joined to the top row by nearest-neighbour paths inside `D`. -/
def Z (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {p | p ∈ D A a lo hi ∧ ∃ t ∈ D A a lo hi, t.2 = hi ∧
    Relation.ReflTransGen (fun u v => NN u v ∧ v ∈ D A a lo hi) t p}

lemma Z_step {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} {p q : ℤ × ℤ} (hp : p ∈ Z A a lo hi)
    (hq : q ∈ D A a lo hi) (h : NN p q) : q ∈ Z A a lo hi := by
  obtain ⟨_, t, ht, ht2, hr⟩ := hp
  exact ⟨hq, t, ht, ht2, hr.tail ⟨h, hq⟩⟩

def InBlock (x y : ℤ) (p : ℤ × ℤ) : Prop := (p.1 = x ∨ p.1 = x + 1) ∧ (p.2 = y ∨ p.2 = y + 1)

lemma king_block {x y : ℤ} {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) :
    KingStep p q := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  constructor <;> rw [abs_le] <;> constructor <;> omega

lemma inD_block {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    {x y : ℤ} (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi)
    {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) (hqA : q ∈ A) (hpA : p ∉ A) :
    p ∈ D A a lo hi := by
  have h1 : p.1 ≠ 0 := by
    intro h0
    apply hpA
    have e : p = (0, p.2) := Prod.ext h0 rfl
    rw [e]
    exact hwall _
  have hk := king_block hp hq
  obtain ⟨h3, h4⟩ := hp
  exact ⟨by omega, by omega, by omega, by omega, hpA, q, hqA, hk⟩

lemma side {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    {x y : ℤ} (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi)
    {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) (hnn : NN p q)
    (hany : ∃ r : ℤ × ℤ, InBlock x y r ∧ r ∈ A) (hpA : p ∉ A) (hqA : q ∉ A) :
    (p ∈ Z A a lo hi ↔ q ∈ Z A a lo hi) := by
  obtain ⟨r, hr, hrA⟩ := hany
  have dp := inD_block hwall hx0 hxa hy hy' hp hr hrA hpA
  have dq := inD_block hwall hx0 hxa hy hy' hq hr hrA hqA
  exact ⟨fun h => Z_step h dq hnn, fun h => Z_step h dp hnn.symm⟩

lemma corner {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (x y : ℤ) (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi) :
    act A (Z A a lo hi) (x, y) (x + 1, y) + act A (Z A a lo hi) (x + 1, y) (x + 1, y + 1) +
      act A (Z A a lo hi) (x + 1, y + 1) (x, y + 1) + act A (Z A a lo hi) (x, y + 1) (x, y) = 0 := by
  have b0 : InBlock x y (x, y) := ⟨Or.inl rfl, Or.inl rfl⟩
  have b1 : InBlock x y (x + 1, y) := ⟨Or.inr rfl, Or.inl rfl⟩
  have b2 : InBlock x y (x + 1, y + 1) := ⟨Or.inr rfl, Or.inr rfl⟩
  have b3 : InBlock x y (x, y + 1) := ⟨Or.inl rfl, Or.inr rfl⟩
  have n01 : NN (x, y) (x + 1, y) := nn_right x y
  have n12 : NN (x + 1, y) (x + 1, y + 1) := nn_up (x + 1) y
  have n23 : NN (x + 1, y + 1) (x, y + 1) := (nn_right x (y + 1)).symm
  have n30 : NN (x, y + 1) (x, y) := (nn_up x y).symm
  have hany : ((x, y) ∈ A ∨ (x + 1, y) ∈ A ∨ (x + 1, y + 1) ∈ A ∨ (x, y + 1) ∈ A) →
      ∃ r : ℤ × ℤ, InBlock x y r ∧ r ∈ A := by
    rintro (h | h | h | h)
    exacts [⟨_, b0, h⟩, ⟨_, b1, h⟩, ⟨_, b2, h⟩, ⟨_, b3, h⟩]
  unfold act
  apply corner_prop
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => side hwall hx0 hxa hy hy' b0 b1 n01 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b1 b2 n12 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b2 b3 n23 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b3 b0 n30 (hany h)

/-- Number (mod 2) of active vertical sides in row `y`. -/
noncomputable def V (A Zs : Set (ℤ × ℤ)) (a : ℕ) (y : ℤ) : ZMod 2 :=
  ∑ x ∈ Finset.range a, act A Zs ((x : ℤ), y) ((x : ℤ) + 1, y)

lemma act_zero {A Zs : Set (ℤ × ℤ)} {p q : ℤ × ℤ}
    (h : ¬ ((p ∈ A ∧ q ∈ Zs) ∨ (p ∈ Zs ∧ q ∈ A))) : act A Zs p q = 0 := by
  unfold act
  exact if_neg h

lemma V_step {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (y : ℤ) (hy : lo ≤ y) (hy' : y + 1 ≤ hi) :
    V A (Z A a lo hi) a y = V A (Z A a lo hi) a (y + 1) := by
  have hZA : ∀ p : ℤ × ℤ, p ∈ Z A a lo hi → p ∉ A := fun p h => h.1.2.2.2.2.1
  have hsum : ∑ x ∈ Finset.range a,
      (act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ) + 1, y) +
        act A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1) +
        ((fun x : ℕ => act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)) x +
          (fun x : ℕ => act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)) (x + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have c := corner (lo := lo) (hi := hi) hwall (x : ℤ) y (by positivity)
      (by exact_mod_cast hx) hy hy'
    dsimp only
    rw [act_comm A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1),
      act_comm A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)]
    push_cast
    linear_combination c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, tele] at hsum
  have e0 : act A (Z A a lo hi) (((0 : ℕ) : ℤ), y) (((0 : ℕ) : ℤ), y + 1) = 0 := by
    apply act_zero
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hZA _ h (by simpa using hwall (y + 1))
    · exact hZA _ h (by simpa using hwall y)
  have ea : act A (Z A a lo hi) ((a : ℤ), y) ((a : ℤ), y + 1) = 0 := by
    apply act_zero
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hright _ h
    · exact hright _ h
  simp only [e0, ea] at hsum
  unfold V
  linear_combination hsum - CharTwo.add_self_eq_zero
    (∑ x ∈ Finset.range a, act A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1))

lemma V_top {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (hlh : lo ≤ hi) :
    V A (Z A a lo hi) a hi = 1 := by
  classical
  have hterm : ∀ x ∈ Finset.range a,
      act A (Z A a lo hi) ((x : ℤ), hi) ((x : ℤ) + 1, hi) =
        (fun x : ℕ => if ((x : ℤ), hi) ∈ A then (1 : ZMod 2) else 0) x +
          (fun x : ℕ => if ((x : ℤ), hi) ∈ A then (1 : ZMod 2) else 0) (x + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hxa : (x : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast hx
    have bp : InBlock (x : ℤ) hi ((x : ℤ), hi) := ⟨Or.inl rfl, Or.inl rfl⟩
    have bq : InBlock (x : ℤ) hi ((x : ℤ) + 1, hi) := ⟨Or.inr rfl, Or.inl rfl⟩
    have e1 : (((x : ℤ), hi) ∈ A ∧ ((x : ℤ) + 1, hi) ∈ Z A a lo hi) ↔
        (((x : ℤ), hi) ∈ A ∧ ((x : ℤ) + 1, hi) ∉ A) := by
      constructor
      · exact fun h => ⟨h.1, h.2.1.2.2.2.2.1⟩
      · intro h
        have hD : ((x : ℤ) + 1, hi) ∈ D A a lo hi :=
          ⟨by omega, hxa, hlh, le_rfl, h.2, _, h.1, king_block bq bp⟩
        exact ⟨h.1, hD, _, hD, rfl, Relation.ReflTransGen.refl⟩
    have e2 : (((x : ℤ), hi) ∈ Z A a lo hi ∧ ((x : ℤ) + 1, hi) ∈ A) ↔
        (((x : ℤ), hi) ∉ A ∧ ((x : ℤ) + 1, hi) ∈ A) := by
      constructor
      · exact fun h => ⟨h.1.1.2.2.2.2.1, h.2⟩
      · intro h
        have hx0 : (x : ℤ) ≠ 0 := by
          intro h0
          apply h.1
          rw [h0]
          exact hwall hi
        have hx1 : (1 : ℤ) ≤ (x : ℤ) := by
          have : (0 : ℤ) ≤ (x : ℤ) := by positivity
          omega
        have hD : ((x : ℤ), hi) ∈ D A a lo hi :=
          ⟨hx1, by omega, hlh, le_rfl, h.1, _, h.2, king_block bp bq⟩
        exact ⟨⟨hD, _, hD, rfl, Relation.ReflTransGen.refl⟩, h.2⟩
    unfold act
    rw [if_congr (or_congr e1 e2) rfl rfl]
    push_cast
    by_cases hp : ((x : ℤ), hi) ∈ A <;> by_cases hq : ((x : ℤ) + 1, hi) ∈ A <;>
      simp [hp, hq]
    decide
  unfold V
  rw [Finset.sum_congr rfl hterm, tele]
  simp [hwall hi, hright hi]

lemma crossing {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (hlh : lo ≤ hi) :
    ∃ p ∈ Z A a lo hi, p.2 = lo := by
  have hk : ∀ k : ℕ, lo ≤ hi - (k : ℤ) → V A (Z A a lo hi) a (hi - (k : ℤ)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using V_top hwall hright hlh
    | succ k ih =>
      intro h
      have h1 := V_step (lo := lo) (hi := hi) hwall hright (hi - ((k + 1 : ℕ) : ℤ)) h (by push_cast; omega)
      have e : hi - ((k + 1 : ℕ) : ℤ) + 1 = hi - (k : ℤ) := by push_cast; ring
      rw [h1, e]
      exact ih (by push_cast at h; omega)
  have hlo : V A (Z A a lo hi) a lo = 1 := by
    have h1 := hk (hi - lo).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h1
    exact h1
  have hne : V A (Z A a lo hi) a lo ≠ 0 := by
    rw [hlo]
    decide
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : ((((x : ℤ), lo) ∈ A ∧ ((x : ℤ) + 1, lo) ∈ Z A a lo hi) ∨
      (((x : ℤ), lo) ∈ Z A a lo hi ∧ ((x : ℤ) + 1, lo) ∈ A))
  · rcases hc with ⟨_, hz⟩ | ⟨hz, _⟩
    · exact ⟨_, hz, rfl⟩
    · exact ⟨_, hz, rfl⟩
  · exact absurd (act_zero hc) hx


lemma nn_cases {p q : ℤ × ℤ} (h : NN p q) :
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
  unfold NN at h
  rcases abs_cases (q.1 - p.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (q.2 - p.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

lemma nn_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hs : ∀ j : ℕ, j < l → NN (b j) (b (j + 1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ l →
      |(b j).1 - (b i).1| ≤ ((j - i : ℕ) : ℤ) ∧ |(b j).2 - (b i).2| ≤ ((j - i : ℕ) : ℤ) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    simp
  | succ j hij ih =>
    intro hj
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hn := nn_cases (hs j (by omega))
    have e : ((j + 1 - i : ℕ) : ℤ) = ((j - i : ℕ) : ℤ) + 1 := by omega
    rw [e]
    simp only [abs_le] at i1 i2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma mem_Sq {m : ℕ} {x y : ℤ} (hx : -(m : ℤ) ≤ x ∧ x ≤ m) (hy : -(m : ℤ) ≤ y ∧ y ≤ m) :
    (x, y) ∈ Sq m := ⟨abs_le.mpr hx, abs_le.mpr hy⟩

lemma king_of {p q : ℤ × ℤ} (h1 : -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1)
    (h2 : -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1) : KingStep p q := ⟨abs_le.mpr h1, abs_le.mpr h2⟩

/-- King cluster of the origin in `S`. -/
def Clu (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | Relation.ReflTransGen (fun u v => KingStep u v ∧ v ∈ S) (0, 0) p}

lemma clu_step {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ Clu S) (hk : KingStep p q)
    (hq : q ∈ S) : q ∈ Clu S :=
  Relation.ReflTransGen.tail hp ⟨hk, hq⟩

lemma clu_bound {S : Set (ℤ × ℤ)} {n : ℕ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S)
    (hn : ¬ ∃ c : ℕ → ℤ × ℤ, SAW S n c) {p : ℤ × ℤ} (hp : p ∈ Clu S) :
    |p.1| ≤ (n : ℤ) ∧ |p.2| ≤ (n : ℤ) := by
  obtain ⟨l, b, hb0, hbl, hs, hinj⟩ := exists_path hp
  have hln : l < n := by
    by_contra hcon
    apply hn
    refine ⟨b, hb0, hinj.mono (Set.Iic_subset_Iic.mpr (by omega)),
      fun j hj => (hs j (by omega)).1, ?_⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [hb0]
      exact h0
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (hs j' (by omega)).2
  have hb : ∀ j : ℕ, j ≤ l → |(b j).1| ≤ (j : ℤ) ∧ |(b j).2| ≤ (j : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hb0]
      simp
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨k1, k2⟩ := (hs j (by omega)).1
      simp only [abs_le] at i1 i2 k1 k2 ⊢
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have h1 := hb l le_rfl
  rw [hbl] at h1
  obtain ⟨i1, i2⟩ := h1
  simp only [abs_le] at i1 i2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma col2 {S : Set (ℤ × ℤ)} {m : ℕ} (hSq : Sq m ⊆ S) (hm : 2 ≤ m) :
    ∀ y : ℤ, |y| ≤ (m : ℤ) → ((2 : ℤ), y) ∈ Clu S := by
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step Relation.ReflTransGen.refl (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have h2 : ((2 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step h1 (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have key : ∀ k : ℕ, k ≤ m → ((2 : ℤ), (k : ℤ)) ∈ Clu S ∧ ((2 : ℤ), -(k : ℤ)) ∈ Clu S := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using h2
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      constructor
      · exact clu_step i1 (king_of (by dsimp only; omega) (by dsimp only; omega))
          (hSq (mem_Sq (by omega) (by omega)))
      · exact clu_step i2 (king_of (by dsimp only; omega) (by dsimp only; omega))
          (hSq (mem_Sq (by omega) (by omega)))
  intro y hy
  rw [abs_le] at hy
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · exact (key k (by omega)).1
  · exact (key k (by omega)).2

/-- The part of `D` with `x ≥ 2`. -/
def T (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) := {q | q ∈ D A a lo hi ∧ 2 ≤ q.1}

/-- Cells of `T` joined inside `T` to a cell `(2, y)` with `y > 0`. -/
def U (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {v | ∃ s ∈ T A a lo hi, s.1 = 2 ∧ 0 < s.2 ∧
    Relation.ReflTransGen (fun u w => NN u w ∧ w ∈ T A a lo hi) s v}

lemma U_sub_T {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} {v : ℤ × ℤ} (hv : v ∈ U A a lo hi) :
    v ∈ T A a lo hi := by
  obtain ⟨s, hsT, _, _, hr⟩ := hv
  cases hr with
  | refl => exact hsT
  | tail _ h => exact h.2

lemma cut {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ}
    (col1 : ∀ v : ℤ × ℤ, v ∈ D A a lo hi → v.1 = 1 → v.2 ≠ 0)
    {t : ℤ × ℤ} (ht1 : t.1 = 1) (ht2 : 0 < t.2) {v : ℤ × ℤ}
    (hv : Relation.ReflTransGen (fun u w => NN u w ∧ w ∈ D A a lo hi) t v) :
    (∃ w ∈ U A a lo hi, w.1 = 2 ∧ w.2 < 0) ∨ (v.1 = 1 ∧ 0 < v.2) ∨ v ∈ U A a lo hi := by
  induction hv with
  | refl => exact Or.inr (Or.inl ⟨ht1, ht2⟩)
  | @tail u v _ huv ih =>
    obtain ⟨hnn, hvD⟩ := huv
    have hv1 := hvD.1
    have hc := nn_cases hnn
    rcases ih with h | ⟨hu1, hu2⟩ | huU
    · exact Or.inl h
    · by_cases hv2 : 2 ≤ v.1
      · refine Or.inr (Or.inr ⟨v, ⟨hvD, hv2⟩, by omega, by omega, Relation.ReflTransGen.refl⟩)
      · have hv1' : v.1 = 1 := by omega
        have hne := col1 v hvD hv1'
        exact Or.inr (Or.inl ⟨hv1', by omega⟩)
    · have huT := (U_sub_T huU).2
      by_cases hv2 : 2 ≤ v.1
      · obtain ⟨s, hsT, hs1, hs2, hr⟩ := huU
        exact Or.inr (Or.inr ⟨s, hsT, hs1, hs2, hr.tail ⟨hnn, hvD, hv2⟩⟩)
      · have hv1' : v.1 = 1 := by omega
        have hne := col1 v hvD hv1'
        rcases lt_trichotomy u.2 0 with h | h | h
        · exact Or.inl ⟨u, huU, by omega, h⟩
        · omega
        · exact Or.inr (Or.inl ⟨hv1', by omega⟩)

/-- The wall `x = 0` together with the king cluster of the origin. -/
def WallClu (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {p | p.1 = 0 ∨ p ∈ Clu S}

end PlanarDual

open PlanarDual in
theorem boundaryCircuit : BoundaryCircuit := by
  intro S m hSq hfin
  obtain ⟨n, hn⟩ := hfin
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun _ => (0, 0), le_rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp at hi
    · intro j hj
      omega
    · intro j hj
      omega
    · intro j hj
      omega
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := hSq (mem_Sq (by omega) (by omega))
  have hC10 : ((1 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step Relation.ReflTransGen.refl (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have hCS : ∀ p ∈ Clu S, |p.1| ≤ (n : ℤ) ∧ |p.2| ≤ (n : ℤ) := fun p hp => clu_bound h00 hn hp
  have hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ WallClu S := fun y => Or.inl rfl
  have hright : ∀ y : ℤ, (((n + 2 : ℕ) : ℤ), y) ∉ WallClu S := by
    rintro y (h | h)
    · have h' : ((n + 2 : ℕ) : ℤ) = 0 := h
      omega
    · have h1 := (hCS _ h).1
      simp only [abs_le] at h1
      omega
  obtain ⟨p, hpZ, hp2⟩ := crossing (a := n + 2) (lo := -((n : ℤ) + 2)) (hi := (n : ℤ) + 2)
    hwall hright (by omega)
  have F1 : ∀ q ∈ D (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2), 2 ≤ q.1 →
      q ∉ S ∧ |q.2| ≤ (n : ℤ) + 1 := by
    intro q hq hq2
    obtain ⟨_, _, _, _, hqA, r, hrA, hk⟩ := hq
    have hk1 := hk.1
    have hk2 := hk.2
    rw [abs_le] at hk1 hk2
    have hrC : r ∈ Clu S := by
      rcases hrA with h | h
      · omega
      · exact h
    constructor
    · intro hqS
      exact hqA (Or.inr (clu_step hrC (king_symm hk) hqS))
    · have h1 := (hCS r hrC).2
      rw [abs_le] at h1 ⊢
      constructor <;> omega
  have col1 : ∀ v : ℤ × ℤ, v ∈ D (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2) →
      v.1 = 1 → v.2 ≠ 0 := by
    intro v hv h1 h2
    apply hv.2.2.2.2.1
    have e : v = (1, 0) := Prod.ext h1 h2
    rw [e]
    exact Or.inr hC10
  obtain ⟨hpD, t, htD, ht2, hrt⟩ := hpZ
  have ht1 : t.1 = 1 := by
    by_contra hne
    have h1 := htD.1
    have h2 := (F1 t htD (by omega)).2
    rw [abs_le] at h2
    omega
  rcases cut col1 ht1 (by omega) hrt with ⟨w, hwU, hw1, hw2⟩ | ⟨_, hpos⟩ | hpU
  swap
  · omega
  swap
  · have h1 := U_sub_T hpU
    have h2 := (F1 p h1.1 h1.2).2
    rw [abs_le] at h2
    omega
  have hwT := U_sub_T hwU
  obtain ⟨s, hsT, hs1, hs2, hr⟩ := hwU
  obtain ⟨l, b, hb0, hbl, hstep, hinj⟩ := exists_path hr
  have hbT : ∀ j : ℕ, j ≤ l → b j ∈ T (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [hb0]
      exact hsT
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (hstep j' (by omega)).2
  have dist := nn_dist (fun j hj => (hstep j hj).1)
  have d0l := (dist 0 l (Nat.zero_le l) le_rfl).2
  rw [hb0, hbl, abs_le] at d0l
  have hl2 : 2 ≤ l := by omega
  have hml : m ≤ l + 1 := by
    by_cases hm2 : 2 ≤ m
    · have hsA := hsT.1.2.2.2.2.1
      have hwA := hwT.1.2.2.2.2.1
      have c2 := col2 hSq hm2
      have e1 : m < s.2 := by
        by_contra hcon
        apply hsA
        have e : s = (2, s.2) := Prod.ext hs1 rfl
        rw [e]
        exact Or.inr (c2 s.2 (abs_le.mpr ⟨by omega, by omega⟩))
      have e2 : w.2 < -(m : ℤ) := by
        by_contra hcon
        apply hwA
        have e : w = (2, w.2) := Prod.ext hw1 rfl
        rw [e]
        exact Or.inr (c2 w.2 (abs_le.mpr ⟨by omega, by omega⟩))
      omega
    · omega
  refine ⟨l + 1, b, hml, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi j hj h
    exact hinj (Set.mem_Iic.mpr (by have := Set.mem_Iio.mp hi; omega))
      (Set.mem_Iic.mpr (by have := Set.mem_Iio.mp hj; omega)) h
  · intro j hj
    exact (hstep j (by omega)).1
  · intro j hj
    have hx := (hbT j (by omega)).2
    obtain ⟨a1, a2⟩ := dist 0 j (Nat.zero_le j) (by omega)
    obtain ⟨c1, c2⟩ := dist j l (by omega) le_rfl
    rw [hb0] at a1 a2
    rw [hbl] at c1 c2
    simp only [abs_le] at a1 a2 c1 c2 ⊢
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · intro j hj
    exact (F1 (b j) (hbT j (by omega)).1 (hbT j (by omega)).2).1

/-- The step in bundled form. -/
theorem H2_proved : H2 := H2_of_boundaryCircuit boundaryCircuit

/-- The step in its literal (curried) form. -/
theorem H2_R1_literal :
    ∀ G : Set (ℤ × ℤ),
      (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
        Set.InjOn b (Set.Iio l) →
        (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
        (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
        ∃ j : ℕ, j < l ∧ b j ∈ G) →
      ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧
        ∀ n : ℕ, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1 := by
  intro G hG
  obtain ⟨l₀, hl₀⟩ := hG
  exact H2_proved G ⟨l₀, fun l hl b hb => hl₀ l hl b hb.1 hb.2.1 hb.2.2⟩

end MoatDual

theorem OMA.solution : OMA.R_mo_319175_R1.H2 := by
  exact MoatDual.H2_R1_literal
