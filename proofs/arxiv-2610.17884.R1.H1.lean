import OMAReductions.R_arxiv_2610_17884_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187120 by pmaster.

/-!
Schrijver's theorem: the stable Kneser graph `SG(n, k)` is not `(n - 2k + 1)`-colourable.

Proof outline (finite, no topology).

* Part I (parity).  A maximal chain of sign vectors on `Fin N` is a pair `(ρ, s)` of a rank
  permutation and a sign assignment; its level `k` vertex is `(vA k, vB k)`.  For every
  level-dependent antipodal predicate `q` the number of chains all of whose vertices satisfy `q`
  is odd (`exists_good_chain`).  This is the hemisphere / boundary argument for the octahedral
  Tucker lemma, with the cochain chosen along the chain order.
* Part II (chain argument).  For a monotone `col` with distinct positive values on disjoint
  sets, such a chain forces `col` to reach `N - K + 2` (`chain_bound`).
* Part III.  `col A` is the largest colour (plus one) of a stable `k`-set inside `A`.
-/

namespace OMA.P_arxiv_2610_17884_R1_H1

/-! ### Indicators in `ZMod 2` -/

open Classical in
/-- Indicator of a proposition, valued in `ZMod 2`. -/
noncomputable def ind (P : Prop) : ZMod 2 := if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact if_pos h

lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind
  exact if_neg h

lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

lemma ind_add_self (P : Prop) : ind P + ind P = 0 := CharTwo.add_self_eq_zero _

lemma ind_split (C T : Prop) (b : Bool) :
    ind ((C ∧ b = true) ∧ T) + ind ((C ∧ b = false) ∧ T) = ind (C ∧ T) := by
  cases b
  · have h1 : ¬ ((C ∧ false = true) ∧ T) := fun h => absurd h.1.2 (by decide)
    rw [ind_neg h1, zero_add]
    exact ind_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
  · have h1 : ¬ ((C ∧ true = false) ∧ T) := fun h => absurd h.1.2 (by decide)
    rw [ind_neg h1, add_zero]
    exact ind_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, rfl⟩, h.2⟩⟩

lemma bnot_true {b : Bool} : (!b) = true ↔ b = false := by
  cases b <;> decide

lemma bnot_false {b : Bool} : (!b) = false ↔ b = true := by
  cases b <;> decide

lemma sum_ind_involution {T : Type*} [Fintype T] (g : T → T)
    (hgg : ∀ a, g (g a) = a) (hne : ∀ a, g a ≠ a) (P : T → Prop)
    (hP : ∀ a, P a → P (g a)) :
    (∑ a : T, ind (P a)) = 0 := by
  refine Finset.sum_ninvolution g ?_ (fun a _ => hne a) (fun a => Finset.mem_univ _) hgg
  intro a
  have h : P (g a) ↔ P a := ⟨fun h => by
    have h' := hP _ h
    rw [hgg] at h'
    exact h', hP a⟩
  show ind (P a) + ind (P (g a)) = 0
  rw [ind_congr h]
  exact ind_add_self _

/-- Local parity: the number of cut positions `i` with `e` true before `i` and false after `i`
is congruent mod 2 to `[e all true] + [e all false]`. -/
lemma local_parity (e : ℕ → Prop) : ∀ m : ℕ, 1 ≤ m →
    (∑ i ∈ Finset.range m,
        ind ((∀ k, k < i → e k) ∧ (∀ k, i < k → k < m → ¬ e k)))
      = ind (∀ k, k < m → e k) + ind (∀ k, k < m → ¬ e k) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    have hv : (∀ k, k < 0 → e k) ∧ (∀ k, 0 < k → k < 1 → ¬ e k) :=
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k h1 h2 => absurd h2 (by omega)⟩
    rw [ind_pos hv]
    by_cases h0 : e 0
    · have hT : ∀ k, k < 1 → e k := fun k hk => by
        have hk0 : k = 0 := by omega
        rw [hk0]
        exact h0
      have hF : ¬ (∀ k, k < 1 → ¬ e k) := fun h => h 0 (by omega) h0
      rw [ind_pos hT, ind_neg hF, add_zero]
    · have hT : ¬ (∀ k, k < 1 → e k) := fun h => h0 (h 0 (by omega))
      have hF : ∀ k, k < 1 → ¬ e k := fun k hk => by
        have hk0 : k = 0 := by omega
        rw [hk0]
        exact h0
      rw [ind_neg hT, ind_pos hF, zero_add]
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hlast : ind ((∀ k, k < m → e k) ∧ (∀ k, m < k → k < m + 1 → ¬ e k))
        = ind (∀ k, k < m → e k) :=
      ind_congr ⟨fun h => h.1, fun h => ⟨h, fun k h1 h2 => absurd h2 (by omega)⟩⟩
    rw [hlast]
    by_cases hem : e m
    · have hz : ∀ i ∈ Finset.range m,
          ind ((∀ k, k < i → e k) ∧ (∀ k, i < k → k < m + 1 → ¬ e k)) = 0 := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact ind_neg (fun h => h.2 m hi' (by omega) hem)
      have hF : ¬ (∀ k, k < m + 1 → ¬ e k) := fun h => h m (by omega) hem
      rw [Finset.sum_eq_zero hz, zero_add, ind_neg hF, add_zero]
      refine ind_congr ⟨fun h k hk => ?_, fun h k hk => h k (by omega)⟩
      by_cases h1 : k < m
      · exact h k h1
      · have h2 : k = m := by omega
        rw [h2]
        exact hem
    · have hs : ∀ i ∈ Finset.range m,
          ind ((∀ k, k < i → e k) ∧ (∀ k, i < k → k < m + 1 → ¬ e k))
            = ind ((∀ k, k < i → e k) ∧ (∀ k, i < k → k < m → ¬ e k)) := by
        intro i _
        refine ind_congr ⟨fun h => ⟨h.1, fun k h1 h2 => h.2 k h1 (by omega)⟩,
          fun h => ⟨h.1, fun k h1 h2 => ?_⟩⟩
        by_cases h3 : k < m
        · exact h.2 k h1 h3
        · have h4 : k = m := by omega
          rw [h4]
          exact hem
      have hT : ¬ (∀ k, k < m + 1 → e k) := fun h => hem (h m (by omega))
      have hF : ind (∀ k, k < m + 1 → ¬ e k) = ind (∀ k, k < m → ¬ e k) := by
        refine ind_congr ⟨fun h k hk => h k (by omega), fun h k hk => ?_⟩
        by_cases h1 : k < m
        · exact h k h1
        · have h2 : k = m := by omega
          rw [h2]
          exact hem
      rw [Finset.sum_congr rfl hs, ih, ind_neg hT, zero_add, hF,
        add_comm (ind (∀ k, k < m → e k)), add_assoc, ind_add_self, add_zero]

/-! ### Maximal chains of sign vectors -/

/-- A maximal chain: a rank permutation and a sign for every coordinate. -/
abbrev Ch (N : ℕ) := Equiv.Perm (Fin N) × (Fin N → Bool)

/-- Positive part of the level `k` vertex. -/
def vA {N : ℕ} (τ : Ch N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun c => (τ.1 c).val ≤ k ∧ τ.2 c = true)

/-- Negative part of the level `k` vertex. -/
def vB {N : ℕ} (τ : Ch N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun c => (τ.1 c).val ≤ k ∧ τ.2 c = false)

lemma mem_vA {N : ℕ} {τ : Ch N} {k : ℕ} {c : Fin N} :
    c ∈ vA τ k ↔ (τ.1 c).val ≤ k ∧ τ.2 c = true := by
  unfold vA
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_vB {N : ℕ} {τ : Ch N} {k : ℕ} {c : Fin N} :
    c ∈ vB τ k ↔ (τ.1 c).val ≤ k ∧ τ.2 c = false := by
  unfold vB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma disj_vA_vB {N : ℕ} (τ : Ch N) (j k : ℕ) : Disjoint (vA τ j) (vB τ k) := by
  rw [Finset.disjoint_left]
  intro c hA hB
  have h1 := (mem_vA.mp hA).2
  have h2 := (mem_vB.mp hB).2
  rw [h1] at h2
  exact absurd h2 (by decide)

lemma nonempty_v {N : ℕ} (τ : Ch N) (k : ℕ) (hN : 0 < N) : (vA τ k ∪ vB τ k).Nonempty := by
  refine ⟨τ.1.symm ⟨0, hN⟩, ?_⟩
  rw [Finset.mem_union, mem_vA, mem_vB, Equiv.apply_symm_apply]
  cases τ.2 (τ.1.symm ⟨0, hN⟩)
  · right
    exact ⟨Nat.zero_le k, rfl⟩
  · left
    exact ⟨Nat.zero_le k, rfl⟩

/-- Chains of level `d`: the coordinates `≥ d` are added last, in order, with sign `+`. -/
def inC {N : ℕ} (d : ℕ) (τ : Ch N) : Prop := ∀ c : Fin N, d ≤ c.val → τ.1 c = c ∧ τ.2 c = true

/-- The hemisphere of level `d + 1`: the coordinate `e` (of value `d`) has sign `+`. -/
abbrev inA {N : ℕ} (d : ℕ) (e : Fin N) (τ : Ch N) : Prop := inC (d + 1) τ ∧ τ.2 e = true

abbrev allT {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop) (d : ℕ) (τ : Ch N) : Prop :=
  ∀ k, k < d → q k (vA τ k) (vB τ k)

abbrev allF {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop) (d : ℕ) (τ : Ch N) : Prop :=
  ∀ k, k < d → ¬ q k (vA τ k) (vB τ k)

abbrev validAt {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop) (d : ℕ) (τ : Ch N)
    (i : ℕ) : Prop :=
  (∀ k, k < i → q k (vA τ k) (vB τ k)) ∧ (∀ k, i < k → k < d + 1 → ¬ q k (vA τ k) (vB τ k))

/-- Parity of the number of level `d` chains whose first `d` vertices satisfy `q`. -/
noncomputable def Mcount {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop) (d : ℕ) :
    ZMod 2 :=
  ∑ τ : Ch N, ind (inC d τ ∧ allT q d τ)

/-- Swap two consecutive ranks. -/
def swp {N : ℕ} (i j : Fin N) (τ : Ch N) : Ch N := (Equiv.swap i j * τ.1, τ.2)

/-- Flip the sign of the coordinate of rank `e`. -/
def flp {N : ℕ} (e : Fin N) (τ : Ch N) : Ch N :=
  (τ.1, fun c => if τ.1 c = e then !τ.2 c else τ.2 c)

/-- Flip the signs of all coordinates `≤ d`. -/
def ngt {N : ℕ} (d : ℕ) (τ : Ch N) : Ch N :=
  (τ.1, fun c => if c.val ≤ d then !τ.2 c else τ.2 c)

lemma swp_fst {N : ℕ} (i j : Fin N) (τ : Ch N) : (swp i j τ).1 = Equiv.swap i j * τ.1 := rfl

lemma swp_snd {N : ℕ} (i j : Fin N) (τ : Ch N) : (swp i j τ).2 = τ.2 := rfl

lemma flp_fst {N : ℕ} (e : Fin N) (τ : Ch N) : (flp e τ).1 = τ.1 := rfl

lemma flp_snd {N : ℕ} (e : Fin N) (τ : Ch N) (c : Fin N) :
    (flp e τ).2 c = if τ.1 c = e then !τ.2 c else τ.2 c := rfl

lemma ngt_fst {N : ℕ} (d : ℕ) (τ : Ch N) : (ngt d τ).1 = τ.1 := rfl

lemma ngt_snd {N : ℕ} (d : ℕ) (τ : Ch N) (c : Fin N) :
    (ngt d τ).2 c = if c.val ≤ d then !τ.2 c else τ.2 c := rfl

lemma swp_swp {N : ℕ} (i j : Fin N) (τ : Ch N) : swp i j (swp i j τ) = τ :=
  Prod.ext (Equiv.swap_mul_self_mul i j τ.1) rfl

lemma swp_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (τ : Ch N) : swp i j τ ≠ τ := by
  intro h
  have h1 : Equiv.swap i j * τ.1 = τ.1 := congrArg Prod.fst h
  have h2 := DFunLike.congr_fun h1 (τ.1.symm i)
  rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h2
  exact hij h2.symm

lemma swap_val_le {N : ℕ} {i j : Fin N} {k : ℕ} (hj : j.val = i.val + 1) (hk : k ≠ i.val)
    (x : Fin N) : (Equiv.swap i j x).val ≤ k ↔ x.val ≤ k := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    constructor <;> intro h <;> omega
  · rw [h2]
    constructor <;> intro h <;> omega
  · exact Iff.rfl

lemma vA_swp {N : ℕ} {i j : Fin N} {k : ℕ} (hj : j.val = i.val + 1) (hk : k ≠ i.val)
    (τ : Ch N) : vA (swp i j τ) k = vA τ k := by
  unfold vA
  refine Finset.filter_congr (fun c _ => ?_)
  rw [swp_fst, swp_snd, Equiv.Perm.mul_apply, swap_val_le hj hk]

lemma vB_swp {N : ℕ} {i j : Fin N} {k : ℕ} (hj : j.val = i.val + 1) (hk : k ≠ i.val)
    (τ : Ch N) : vB (swp i j τ) k = vB τ k := by
  unfold vB
  refine Finset.filter_congr (fun c _ => ?_)
  rw [swp_fst, swp_snd, Equiv.Perm.mul_apply, swap_val_le hj hk]

lemma flp_flp {N : ℕ} (e : Fin N) (τ : Ch N) : flp e (flp e τ) = τ := by
  refine Prod.ext rfl (funext fun c => ?_)
  rw [flp_snd, flp_fst, flp_snd]
  by_cases h : τ.1 c = e
  · simp only [if_pos h, Bool.not_not]
  · simp only [if_neg h]

lemma flp_ne {N : ℕ} (e : Fin N) (τ : Ch N) : flp e τ ≠ τ := by
  intro h
  have h1 := congrFun (congrArg Prod.snd h) (τ.1.symm e)
  rw [flp_snd, if_pos (Equiv.apply_symm_apply τ.1 e)] at h1
  have h2 : ¬ ((!τ.2 (τ.1.symm e)) = τ.2 (τ.1.symm e)) := by
    cases τ.2 (τ.1.symm e) <;> decide
  exact h2 h1

lemma vA_flp {N : ℕ} {e : Fin N} {k : ℕ} (hk : k < e.val) (τ : Ch N) :
    vA (flp e τ) k = vA τ k := by
  unfold vA
  refine Finset.filter_congr (fun c _ => ?_)
  rw [flp_fst, flp_snd]
  refine and_congr_right (fun h => ?_)
  have hne : ¬ (τ.1 c = e) := fun he => by
    rw [he] at h
    omega
  rw [if_neg hne]

lemma vB_flp {N : ℕ} {e : Fin N} {k : ℕ} (hk : k < e.val) (τ : Ch N) :
    vB (flp e τ) k = vB τ k := by
  unfold vB
  refine Finset.filter_congr (fun c _ => ?_)
  rw [flp_fst, flp_snd]
  refine and_congr_right (fun h => ?_)
  have hne : ¬ (τ.1 c = e) := fun he => by
    rw [he] at h
    omega
  rw [if_neg hne]

lemma ngt_ngt {N : ℕ} (d : ℕ) (τ : Ch N) : ngt d (ngt d τ) = τ := by
  refine Prod.ext rfl (funext fun c => ?_)
  rw [ngt_snd, ngt_snd]
  by_cases h : c.val ≤ d
  · simp only [if_pos h, Bool.not_not]
  · simp only [if_neg h]

lemma vA_ngt {N : ℕ} {d k : ℕ} (hk : k ≤ d) {τ : Ch N} (hτ : inC (d + 1) τ) :
    vA (ngt d τ) k = vB τ k := by
  unfold vA vB
  refine Finset.filter_congr (fun c _ => ?_)
  rw [ngt_fst, ngt_snd]
  refine and_congr_right (fun h => ?_)
  have hc : c.val ≤ d := by
    by_contra hcon
    have h1 := (hτ c (by omega)).1
    rw [h1] at h
    omega
  rw [if_pos hc]
  exact bnot_true

lemma vB_ngt {N : ℕ} {d k : ℕ} (hk : k ≤ d) {τ : Ch N} (hτ : inC (d + 1) τ) :
    vB (ngt d τ) k = vA τ k := by
  unfold vA vB
  refine Finset.filter_congr (fun c _ => ?_)
  rw [ngt_fst, ngt_snd]
  refine and_congr_right (fun h => ?_)
  have hc : c.val ≤ d := by
    by_contra hcon
    have h1 := (hτ c (by omega)).1
    rw [h1] at h
    omega
  rw [if_pos hc]
  exact bnot_false

lemma inC_ngt {N : ℕ} {d : ℕ} {τ : Ch N} (hτ : inC (d + 1) τ) : inC (d + 1) (ngt d τ) := by
  intro c hc
  refine ⟨(hτ c hc).1, ?_⟩
  have hne : ¬ (c.val ≤ d) := by omega
  rw [ngt_snd, if_neg hne]
  exact (hτ c hc).2

/-! ### The parity count -/

lemma sum_pairs_eq_succ {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop)
    (hq : ∀ k A B, Disjoint A B → (A ∪ B).Nonempty → (q k B A ↔ ¬ q k A B))
    (d : ℕ) (e : Fin N) (he : e.val = d) :
    ∑ τ : Ch N, ∑ i ∈ Finset.range (d + 1), ind (inA d e τ ∧ validAt q d τ i)
      = Mcount q (d + 1) := by
  have hN : 0 < N := by
    have := e.isLt
    omega
  have h1 : ∀ τ : Ch N, ∑ i ∈ Finset.range (d + 1), ind (inA d e τ ∧ validAt q d τ i)
      = ind (inA d e τ ∧ allT q (d + 1) τ) + ind (inA d e τ ∧ allF q (d + 1) τ) := by
    intro τ
    by_cases hA : inA d e τ
    · have h2 : ∀ i ∈ Finset.range (d + 1),
          ind (inA d e τ ∧ validAt q d τ i) = ind (validAt q d τ i) :=
        fun i _ => ind_congr ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
      have h3 : ind (inA d e τ ∧ allT q (d + 1) τ) = ind (allT q (d + 1) τ) :=
        ind_congr ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
      have h4 : ind (inA d e τ ∧ allF q (d + 1) τ) = ind (allF q (d + 1) τ) :=
        ind_congr ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
      rw [Finset.sum_congr rfl h2, h3, h4]
      exact local_parity (fun k => q k (vA τ k) (vB τ k)) (d + 1) (by omega)
    · have hz : ∀ i ∈ Finset.range (d + 1), ind (inA d e τ ∧ validAt q d τ i) = 0 :=
        fun i _ => ind_neg (fun h => hA h.1)
      rw [Finset.sum_eq_zero hz,
        ind_neg (fun h : inA d e τ ∧ allT q (d + 1) τ => hA h.1),
        ind_neg (fun h : inA d e τ ∧ allF q (d + 1) τ => hA h.1), add_zero]
  have h5 : ∑ τ : Ch N, ind (inA d e τ ∧ allF q (d + 1) τ)
      = ∑ τ : Ch N, ind ((inC (d + 1) τ ∧ τ.2 e = false) ∧ allT q (d + 1) τ) := by
    have hinv : Function.Involutive (ngt (N := N) d) := ngt_ngt d
    refine (hinv.bijective.sum_comp
      (fun τ : Ch N => ind (inA d e τ ∧ allF q (d + 1) τ))).symm.trans ?_
    refine Finset.sum_congr rfl (fun τ _ => ind_congr ?_)
    show (inA d e (ngt d τ) ∧ allF q (d + 1) (ngt d τ)) ↔
      ((inC (d + 1) τ ∧ τ.2 e = false) ∧ allT q (d + 1) τ)
    constructor
    · rintro ⟨⟨hC', hs'⟩, hF⟩
      have hC : inC (d + 1) τ := by
        have h6 := inC_ngt hC'
        rw [ngt_ngt] at h6
        exact h6
      refine ⟨⟨hC, ?_⟩, ?_⟩
      · rw [ngt_snd, if_pos (le_of_eq he)] at hs'
        exact bnot_true.mp hs'
      · intro k hk
        have hk' : k ≤ d := by omega
        have h7 := hF k hk
        rw [vA_ngt hk' hC, vB_ngt hk' hC] at h7
        by_contra h8
        exact h7 ((hq k _ _ (disj_vA_vB τ k k) (nonempty_v τ k hN)).mpr h8)
    · rintro ⟨⟨hC, hs⟩, hT⟩
      refine ⟨⟨inC_ngt hC, ?_⟩, ?_⟩
      · rw [ngt_snd, if_pos (le_of_eq he)]
        exact bnot_true.mpr hs
      · intro k hk
        have hk' : k ≤ d := by omega
        rw [vA_ngt hk' hC, vB_ngt hk' hC]
        intro h8
        exact (hq k _ _ (disj_vA_vB τ k k) (nonempty_v τ k hN)).mp h8 (hT k hk)
  have h1' : ∑ τ : Ch N, ∑ i ∈ Finset.range (d + 1), ind (inA d e τ ∧ validAt q d τ i)
      = ∑ τ : Ch N, (ind (inA d e τ ∧ allT q (d + 1) τ) + ind (inA d e τ ∧ allF q (d + 1) τ)) :=
    Finset.sum_congr rfl (fun τ _ => h1 τ)
  rw [h1', Finset.sum_add_distrib, h5, ← Finset.sum_add_distrib]
  unfold Mcount
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  exact ind_split (inC (d + 1) τ) (allT q (d + 1) τ) (τ.2 e)

lemma sum_pairs_eq {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop)
    (d : ℕ) (e : Fin N) (he : e.val = d) :
    ∑ τ : Ch N, ∑ i ∈ Finset.range (d + 1), ind (inA d e τ ∧ validAt q d τ i)
      = Mcount q d := by
  rw [Finset.sum_comm, Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range d, ∑ τ : Ch N, ind (inA d e τ ∧ validAt q d τ i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hi' : i < d := Finset.mem_range.mp hi
    have hdN : d < N := by
      have := e.isLt
      omega
    obtain ⟨a, ha⟩ : ∃ a : Fin N, a.val = i := ⟨⟨i, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin N, b.val = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
    have hab : a ≠ b := fun h => by
      have h3 : a.val = b.val := congrArg Fin.val h
      omega
    have hba : b.val = a.val + 1 := by omega
    refine sum_ind_involution (swp a b) (swp_swp a b) (swp_ne hab)
      (fun τ => inA d e τ ∧ validAt q d τ i) ?_
    rintro τ ⟨⟨hC, hs⟩, hv1, hv2⟩
    refine ⟨⟨?_, hs⟩, ?_, ?_⟩
    · intro c hc
      have h1 : c ≠ a := fun h => by
        have h3 : c.val = a.val := congrArg Fin.val h
        omega
      have h2 : c ≠ b := fun h => by
        have h3 : c.val = b.val := congrArg Fin.val h
        omega
      refine ⟨?_, (hC c hc).2⟩
      rw [swp_fst, Equiv.Perm.mul_apply, (hC c hc).1]
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · intro k hk
      have hka : k ≠ a.val := by omega
      rw [vA_swp hba hka τ, vB_swp hba hka τ]
      exact hv1 k hk
    · intro k hk1 hk2
      have hka : k ≠ a.val := by omega
      rw [vA_swp hba hka τ, vB_swp hba hka τ]
      exact hv2 k hk1 hk2
  have hsplit : ∀ τ : Ch N, ind (inA d e τ ∧ validAt q d τ d)
      = ind ((inA d e τ ∧ τ.1 e ≠ e) ∧ allT q d τ) + ind (inC d τ ∧ allT q d τ) := by
    intro τ
    by_cases hfix : τ.1 e = e
    · rw [ind_neg (fun h : (inA d e τ ∧ τ.1 e ≠ e) ∧ allT q d τ => h.1.2 hfix), zero_add]
      refine ind_congr ⟨fun h => ⟨?_, h.2.1⟩,
        fun h => ⟨⟨fun c hc => h.1 c (by omega), (h.1 e (le_of_eq he.symm)).2⟩, h.2,
          fun k h1 h2 => absurd h2 (by omega)⟩⟩
      intro c hc
      by_cases hcd : c.val = d
      · have hce : c = e := Fin.ext (by omega)
        rw [hce]
        exact ⟨hfix, h.1.2⟩
      · exact h.1.1 c (by omega)
    · rw [ind_neg (fun h : inC d τ ∧ allT q d τ => hfix (h.1 e (le_of_eq he.symm)).1), add_zero]
      exact ind_congr ⟨fun h => ⟨⟨h.1, hfix⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, fun k h1 h2 => absurd h2 (by omega)⟩⟩
  have hsplit' : ∑ τ : Ch N, ind (inA d e τ ∧ validAt q d τ d)
      = ∑ τ : Ch N, (ind ((inA d e τ ∧ τ.1 e ≠ e) ∧ allT q d τ) + ind (inC d τ ∧ allT q d τ)) :=
    Finset.sum_congr rfl (fun τ _ => hsplit τ)
  have hz2 : ∑ τ : Ch N, ind ((inA d e τ ∧ τ.1 e ≠ e) ∧ allT q d τ) = 0 := by
    refine sum_ind_involution (flp e) (flp_flp e) (flp_ne e)
      (fun τ => (inA d e τ ∧ τ.1 e ≠ e) ∧ allT q d τ) ?_
    rintro τ ⟨⟨⟨hC, hs⟩, hne⟩, hT⟩
    refine ⟨⟨⟨?_, ?_⟩, hne⟩, ?_⟩
    · intro c hc
      have hce : ¬ (τ.1 c = e) := fun h => by
        rw [(hC c hc).1] at h
        have h3 : c.val = e.val := congrArg Fin.val h
        omega
      refine ⟨(hC c hc).1, ?_⟩
      rw [flp_snd, if_neg hce]
      exact (hC c hc).2
    · rw [flp_snd, if_neg hne]
      exact hs
    · intro k hk
      have hke : k < e.val := by omega
      rw [vA_flp hke τ, vB_flp hke τ]
      exact hT k hk
  rw [hz, zero_add, hsplit', Finset.sum_add_distrib, hz2, zero_add]
  rfl

lemma step {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop)
    (hq : ∀ k A B, Disjoint A B → (A ∪ B).Nonempty → (q k B A ↔ ¬ q k A B))
    (d : ℕ) (hd : d < N) : Mcount q (d + 1) = Mcount q d := by
  obtain ⟨e, he⟩ : ∃ e : Fin N, e.val = d := ⟨⟨d, hd⟩, rfl⟩
  rw [← sum_pairs_eq_succ q hq d e he, sum_pairs_eq q d e he]

/-- Part I: every antipodal level-dependent predicate holds along some maximal chain. -/
theorem exists_good_chain {N : ℕ} (q : ℕ → Finset (Fin N) → Finset (Fin N) → Prop)
    (hq : ∀ k A B, Disjoint A B → (A ∪ B).Nonempty → (q k B A ↔ ¬ q k A B)) :
    ∃ τ : Ch N, ∀ k, k < N → q k (vA τ k) (vB τ k) := by
  have h0 : Mcount q 0 = 1 := by
    unfold Mcount
    rw [Finset.sum_eq_single_of_mem ((1 : Equiv.Perm (Fin N)), fun _ => true) (Finset.mem_univ _)]
    · exact ind_pos ⟨fun c _ => ⟨rfl, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · intro τ _ hne
      refine ind_neg (fun h => hne ?_)
      exact Prod.ext (Equiv.ext fun c => (h.1 c (Nat.zero_le _)).1)
        (funext fun c => (h.1 c (Nat.zero_le _)).2)
  have hall : ∀ d, d ≤ N → Mcount q d = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      exact h0
    | succ d ih =>
      intro hd
      rw [step q hq d (by omega)]
      exact ih (by omega)
  by_contra hne
  have hzero : Mcount q N = 0 := by
    unfold Mcount
    exact Finset.sum_eq_zero (fun τ _ => ind_neg (fun h => hne ⟨τ, h.2⟩))
  rw [hall N le_rfl] at hzero
  exact absurd hzero (by decide)

/-! ### Part II: the chain argument -/

/-- The smallest element of `A ∪ B` lies in `A`. -/
def firstPos {N : ℕ} (A B : Finset (Fin N)) : Prop := ∃ a ∈ A, ∀ b ∈ B, a < b

lemma firstPos_iff_of_min {N : ℕ} {A B : Finset (Fin N)} (hd : Disjoint A B) {m : Fin N}
    (hm : m ∈ A ∪ B) (hmin : ∀ x ∈ A ∪ B, m ≤ x) : firstPos A B ↔ m ∈ A := by
  constructor
  · rintro ⟨a, ha, hab⟩
    rcases Finset.mem_union.mp hm with h | h
    · exact h
    · exact absurd (hab m h) (not_lt.mpr (hmin a (Finset.mem_union_left _ ha)))
  · intro h
    show ∃ a ∈ A, ∀ b ∈ B, a < b
    refine ⟨m, h, fun b hb => lt_of_le_of_ne (hmin b (Finset.mem_union_right _ hb)) ?_⟩
    intro hmb
    rw [hmb] at h
    exact Finset.disjoint_left.mp hd h hb

lemma firstPos_swap {N : ℕ} {A B : Finset (Fin N)} (hd : Disjoint A B)
    (hne : (A ∪ B).Nonempty) : firstPos B A ↔ ¬ firstPos A B := by
  have hm : (A ∪ B).min' hne ∈ A ∪ B := Finset.min'_mem _ hne
  have hmin : ∀ x ∈ A ∪ B, (A ∪ B).min' hne ≤ x := fun x hx => Finset.min'_le _ x hx
  have h1 := firstPos_iff_of_min hd hm hmin
  have hm' : (A ∪ B).min' hne ∈ B ∪ A := Finset.mem_union.mpr (Finset.mem_union.mp hm).symm
  have hmin' : ∀ x ∈ B ∪ A, (A ∪ B).min' hne ≤ x :=
    fun x hx => hmin x (Finset.mem_union.mpr (Finset.mem_union.mp hx).symm)
  have h2 := firstPos_iff_of_min hd.symm hm' hmin'
  rw [h1, h2]
  constructor
  · intro hB hA
    exact Finset.disjoint_left.mp hd hA hB
  · intro hA
    rcases Finset.mem_union.mp hm with h | h
    · exact absurd h hA
    · exact h

lemma firstPos_vertex {N : ℕ} (τ : Ch N) (k : ℕ) (w : Fin N) (hw : (τ.1 w).val ≤ k)
    (hmin : ∀ x : Fin N, (τ.1 x).val ≤ k → w ≤ x) :
    firstPos (vA τ k) (vB τ k) ↔ τ.2 w = true := by
  have hd : Disjoint (vA τ k) (vB τ k) := disj_vA_vB τ k k
  have hmem : w ∈ vA τ k ∪ vB τ k := by
    rw [Finset.mem_union, mem_vA, mem_vB]
    cases τ.2 w
    · right
      exact ⟨hw, rfl⟩
    · left
      exact ⟨hw, rfl⟩
  have hmin' : ∀ x ∈ vA τ k ∪ vB τ k, w ≤ x := by
    intro x hx
    apply hmin
    rcases Finset.mem_union.mp hx with h | h
    · exact (mem_vA.mp h).1
    · exact (mem_vB.mp h).1
  rw [firstPos_iff_of_min hd hmem hmin', mem_vA]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- The sign attached to a vertex: by `col` when both sides are positive, else by first sign. -/
def pp {N : ℕ} (col : Finset (Fin N) → ℕ) (A B : Finset (Fin N)) : Prop :=
  (0 < col A ∧ 0 < col B ∧ col B < col A) ∨ (¬ (0 < col A ∧ 0 < col B) ∧ firstPos A B)

lemma pp_large {N : ℕ} {col : Finset (Fin N) → ℕ} {A B : Finset (Fin N)}
    (h : 0 < col A ∧ 0 < col B) : pp col A B ↔ col B < col A := by
  unfold pp
  constructor
  · rintro (h1 | h1)
    · exact h1.2.2
    · exact absurd h h1.1
  · intro h1
    exact Or.inl ⟨h.1, h.2, h1⟩

lemma pp_small {N : ℕ} {col : Finset (Fin N) → ℕ} {A B : Finset (Fin N)}
    (h : ¬ (0 < col A ∧ 0 < col B)) : pp col A B ↔ firstPos A B := by
  unfold pp
  constructor
  · rintro (h1 | h1)
    · exact absurd ⟨h1.1, h1.2.1⟩ h
    · exact h1.2
  · intro h1
    exact Or.inr ⟨h, h1⟩

lemma pp_swap {N : ℕ} {col : Finset (Fin N) → ℕ}
    (hdisj : ∀ A B : Finset (Fin N), Disjoint A B → 0 < col A → 0 < col B → col A ≠ col B)
    {A B : Finset (Fin N)} (hd : Disjoint A B) (hne : (A ∪ B).Nonempty) :
    pp col B A ↔ ¬ pp col A B := by
  by_cases h : 0 < col A ∧ 0 < col B
  · have h' : 0 < col B ∧ 0 < col A := ⟨h.2, h.1⟩
    rw [pp_large h, pp_large h']
    have hneq := hdisj A B hd h.1 h.2
    constructor
    · intro h1 h2
      omega
    · intro h1
      omega
  · have h' : ¬ (0 < col B ∧ 0 < col A) := fun hh => h ⟨hh.2, hh.1⟩
    rw [pp_small h, pp_small h']
    exact firstPos_swap hd hne

/-- Part II: a monotone `col` with distinct positive values on disjoint sets, positive on both
sides of every decreasing alternating start of length `K`, reaches `N - K + 2`. -/
theorem chain_bound {N : ℕ} (K : ℕ) (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (col : Finset (Fin N) → ℕ)
    (hmono : ∀ A A' : Finset (Fin N), A ⊆ A' → col A ≤ col A')
    (hdisj : ∀ A B : Finset (Fin N), Disjoint A B → 0 < col A → 0 < col B → col A ≠ col B)
    (hexit : ∀ τ : Ch N,
        (∀ u v : Fin N, (τ.1 u).val < (τ.1 v).val → (τ.1 v).val ≤ K - 1 → v < u) →
        (∀ u : Fin N, (τ.1 u).val ≤ K - 1 → (τ.2 u = true ↔ (τ.1 u).val % 2 = 0)) →
        0 < col (vA τ (K - 1)) ∧ 0 < col (vB τ (K - 1))) :
    ∃ A : Finset (Fin N), N - K + 2 ≤ col A := by
  have hqa : ∀ (k : ℕ) (A B : Finset (Fin N)), Disjoint A B → (A ∪ B).Nonempty →
      ((pp col B A ↔ k % 2 = 0) ↔ ¬ (pp col A B ↔ k % 2 = 0)) := by
    intro k A B hd hne
    have hs := pp_swap hdisj hd hne
    by_cases hP : pp col A B <;> by_cases hE : k % 2 = 0
    · have hB : ¬ pp col B A := fun h => hs.mp h hP
      exact ⟨fun h => absurd (h.mpr hE) hB, fun h => absurd ⟨fun _ => hE, fun _ => hP⟩ h⟩
    · have hB : ¬ pp col B A := fun h => hs.mp h hP
      exact ⟨fun _ h => hE (h.mp hP), fun _ => ⟨fun h => absurd h hB, fun h => absurd h hE⟩⟩
    · have hB : pp col B A := hs.mpr hP
      exact ⟨fun _ h => hP (h.mpr hE), fun _ => ⟨fun _ => hE, fun _ => hB⟩⟩
    · have hB : pp col B A := hs.mpr hP
      exact ⟨fun h => absurd (h.mp hB) hE,
        fun h => absurd ⟨fun h1 => absurd h1 hP, fun h1 => absurd h1 hE⟩ h⟩
  obtain ⟨τ, hτ0⟩ := exists_good_chain (fun k A B => (pp col A B ↔ k % 2 = 0)) hqa
  have hτ : ∀ k, k < N → (pp col (vA τ k) (vB τ k) ↔ k % 2 = 0) := hτ0
  have hAmono : ∀ j k : ℕ, j ≤ k → vA τ j ⊆ vA τ k := by
    intro j k hjk c hc
    rw [mem_vA] at hc ⊢
    exact ⟨le_trans hc.1 hjk, hc.2⟩
  have hBmono : ∀ j k : ℕ, j ≤ k → vB τ j ⊆ vB τ k := by
    intro j k hjk c hc
    rw [mem_vB] at hc ⊢
    exact ⟨le_trans hc.1 hjk, hc.2⟩
  -- small regime: ranks are added in decreasing order with alternating signs
  have small : ∀ k, k < N → ¬ (0 < col (vA τ k) ∧ 0 < col (vB τ k)) →
      (∀ u v : Fin N, (τ.1 u).val < (τ.1 v).val → (τ.1 v).val ≤ k → v < u) ∧
      (∀ u : Fin N, (τ.1 u).val ≤ k → (τ.2 u = true ↔ (τ.1 u).val % 2 = 0)) := by
    intro k
    induction k with
    | zero =>
      intro h0 hns
      refine ⟨fun u v h1 h2 => absurd h1 (by omega), fun u hu => ?_⟩
      have hfp : firstPos (vA τ 0) (vB τ 0) := (pp_small hns).mp ((hτ 0 h0).mpr rfl)
      have hmin : ∀ x : Fin N, (τ.1 x).val ≤ 0 → u ≤ x := by
        intro x hx
        have hxu : x = u := τ.1.injective (Fin.ext (by omega))
        exact le_of_eq hxu.symm
      have hsu : τ.2 u = true := (firstPos_vertex τ 0 u hu hmin).mp hfp
      exact ⟨fun _ => by omega, fun _ => hsu⟩
    | succ k ih =>
      intro hk hns
      have hk' : k < N := by omega
      have hnsk : ¬ (0 < col (vA τ k) ∧ 0 < col (vB τ k)) := fun h =>
        hns ⟨lt_of_lt_of_le h.1 (hmono _ _ (hAmono k (k + 1) (by omega))),
          lt_of_lt_of_le h.2 (hmono _ _ (hBmono k (k + 1) (by omega)))⟩
      obtain ⟨ih1, ih2⟩ := ih hk' hnsk
      obtain ⟨w0, hw0⟩ : ∃ w0 : Fin N, (τ.1 w0).val = k :=
        ⟨τ.1.symm ⟨k, hk'⟩, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨w, hw⟩ : ∃ w : Fin N, (τ.1 w).val = k + 1 :=
        ⟨τ.1.symm ⟨k + 1, hk⟩, by rw [Equiv.apply_symm_apply]⟩
      have hmin0 : ∀ x : Fin N, (τ.1 x).val ≤ k → w0 ≤ x := by
        intro x hx
        by_cases hxk : (τ.1 x).val < k
        · exact le_of_lt (ih1 x w0 (by omega) (by omega))
        · have hxw : x = w0 := τ.1.injective (Fin.ext (by omega))
          exact le_of_eq hxw.symm
      have fp0 : firstPos (vA τ k) (vB τ k) ↔ τ.2 w0 = true :=
        firstPos_vertex τ k w0 (by omega) hmin0
      have e0 : firstPos (vA τ k) (vB τ k) ↔ k % 2 = 0 :=
        (pp_small hnsk).symm.trans (hτ k hk')
      have e1 : firstPos (vA τ (k + 1)) (vB τ (k + 1)) ↔ (k + 1) % 2 = 0 :=
        (pp_small hns).symm.trans (hτ (k + 1) hk)
      have hlt : w < w0 := by
        by_contra hnot
        have hmin1 : ∀ x : Fin N, (τ.1 x).val ≤ k + 1 → w0 ≤ x := by
          intro x hx
          by_cases hxk : (τ.1 x).val ≤ k
          · exact hmin0 x hxk
          · have hxw : x = w := τ.1.injective (Fin.ext (by omega))
            rw [hxw]
            exact not_lt.mp hnot
        have fp1 : firstPos (vA τ (k + 1)) (vB τ (k + 1)) ↔ τ.2 w0 = true :=
          firstPos_vertex τ (k + 1) w0 (by omega) hmin1
        have hiff : k % 2 = 0 ↔ (k + 1) % 2 = 0 :=
          e0.symm.trans (fp0.trans (fp1.symm.trans e1))
        by_cases hk2 : k % 2 = 0
        · have h3 := hiff.mp hk2
          omega
        · have h3 : ¬ ((k + 1) % 2 = 0) := fun h => hk2 (hiff.mpr h)
          omega
      have hminw : ∀ x : Fin N, (τ.1 x).val ≤ k + 1 → w ≤ x := by
        intro x hx
        by_cases hxk : (τ.1 x).val ≤ k
        · exact le_of_lt (lt_of_lt_of_le hlt (hmin0 x hxk))
        · have hxw : x = w := τ.1.injective (Fin.ext (by omega))
          exact le_of_eq hxw.symm
      have fpw : firstPos (vA τ (k + 1)) (vB τ (k + 1)) ↔ τ.2 w = true :=
        firstPos_vertex τ (k + 1) w (by omega) hminw
      refine ⟨fun u v huv hv => ?_, fun u hu => ?_⟩
      · by_cases hvk : (τ.1 v).val ≤ k
        · exact ih1 u v huv hvk
        · have hvw : v = w := τ.1.injective (Fin.ext (by omega))
          rw [hvw]
          exact lt_of_lt_of_le hlt (hmin0 u (by omega))
      · by_cases huk : (τ.1 u).val ≤ k
        · exact ih2 u huk
        · have huw : u = w := τ.1.injective (Fin.ext (by omega))
          rw [huw, ← fpw, e1, hw]
  -- the chain leaves the small regime by level K - 1
  have hL : 0 < col (vA τ (K - 1)) ∧ 0 < col (vB τ (K - 1)) := by
    by_contra hns
    obtain ⟨h1, h2⟩ := small (K - 1) (by omega) hns
    exact hns (hexit τ h1 h2)
  -- large regime: the larger value of col grows by one at each level
  have large : ∀ j, K - 1 ≤ j → j < N →
      (0 < col (vA τ j) ∧ 0 < col (vB τ j)) ∧
      ((j - (K - 1)) + 2 ≤ col (vA τ j) ∨ (j - (K - 1)) + 2 ≤ col (vB τ j)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨hL, ?_⟩
      have hneq := hdisj _ _ (disj_vA_vB τ (K - 1) (K - 1)) hL.1 hL.2
      omega
    | succ j hj ih =>
      intro hjN
      obtain ⟨hLj, hbj⟩ := ih (by omega)
      have hA := hmono _ _ (hAmono j (j + 1) (by omega))
      have hB := hmono _ _ (hBmono j (j + 1) (by omega))
      have hLj1 : 0 < col (vA τ (j + 1)) ∧ 0 < col (vB τ (j + 1)) :=
        ⟨lt_of_lt_of_le hLj.1 hA, lt_of_lt_of_le hLj.2 hB⟩
      have ej : col (vB τ j) < col (vA τ j) ↔ j % 2 = 0 :=
        (pp_large hLj).symm.trans (hτ j (by omega))
      have ej1 : col (vB τ (j + 1)) < col (vA τ (j + 1)) ↔ (j + 1) % 2 = 0 :=
        (pp_large hLj1).symm.trans (hτ (j + 1) hjN)
      have hx := hdisj _ _ (disj_vA_vB τ j (j + 1)) hLj.1 hLj1.2
      refine ⟨hLj1, ?_⟩
      by_cases hj2 : j % 2 = 0
      · have a1 := ej.mpr hj2
        have a2 : ¬ (col (vB τ (j + 1)) < col (vA τ (j + 1))) := fun h => by
          have h3 := ej1.mp h
          omega
        omega
      · have a1 : ¬ (col (vB τ j) < col (vA τ j)) := fun h => hj2 (ej.mp h)
        have a2 := ej1.mpr (by omega)
        omega
  obtain ⟨_, h | h⟩ := large (N - 1) (by omega) (by omega)
  · exact ⟨vA τ (N - 1), by omega⟩
  · exact ⟨vB τ (N - 1), by omega⟩

/-! ### Part III: stable sets of the cycle and the colouring -/

lemma cyc_adj_val {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = m - 1) ∨ (u.val = m - 1 ∧ v.val = 0) := by
  match m, hm with
  | d + 3, _ =>
    rw [SimpleGraph.cycleGraph_adj]
    have hsub : ∀ a b : Fin (d + 3), a - b = 1 ↔
        a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = d + 2) := by
      intro a b
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add]
      have h1 : (1 : Fin (d + 3)).val = 1 := rfl
      rw [h1, Nat.add_comm 1 b.val]
      have ha := a.isLt
      have hb := b.isLt
      by_cases hlt : b.val + 1 < d + 3
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hbe : b.val = d + 2 := by omega
        have hmod : (b.val + 1) % (d + 3) = 0 := by
          rw [hbe]
          exact Nat.mod_self (d + 3)
        rw [hmod]
        omega
    rw [hsub u v, hsub v u]
    have hu := u.isLt
    have hv := v.isLt
    omega

/-- A decreasing alternating start of length `2k` gives a stable `k`-set on each side. -/
lemma exit_stable {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (τ : Ch n)
    (h1 : ∀ u v : Fin n, (τ.1 u).val < (τ.1 v).val → (τ.1 v).val ≤ 2 * k - 1 → v < u)
    (h2 : ∀ u : Fin n, (τ.1 u).val ≤ 2 * k - 1 → (τ.2 u = true ↔ (τ.1 u).val % 2 = 0)) :
    (∃ S : Finset (Fin n), S ⊆ vA τ (2 * k - 1) ∧ S.card = k ∧
        (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))) ∧
    (∃ S : Finset (Fin n), S ⊆ vB τ (2 * k - 1) ∧ S.card = k ∧
        (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hex : ∀ i : ℕ, ∃ c : Fin n, i < n → (τ.1 c).val = i := by
    intro i
    by_cases hi : i < n
    · exact ⟨τ.1.symm ⟨i, hi⟩, fun _ => by rw [Equiv.apply_symm_apply]⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hi⟩
  choose c hc using hex
  have hdec : ∀ i j : ℕ, i < j → j ≤ 2 * k - 1 → (c j).val < (c i).val := by
    intro i j hij hj
    refine h1 (c i) (c j) ?_ ?_
    · rw [hc i (by omega), hc j (by omega)]
      exact hij
    · rw [hc j (by omega)]
      exact hj
  have hinj : ∀ i j : ℕ, i < n → j < n → c i = c j → i = j := by
    intro i j hi hj h
    have e1 := hc i hi
    have e2 := hc j hj
    rw [h] at e1
    omega
  have hnadj : ∀ i j : ℕ, i + 2 ≤ j → j ≤ 2 * k - 1 → i % 2 = j % 2 →
      ¬ (SimpleGraph.cycleGraph n).Adj (c i) (c j) := by
    intro i j hij hj hpar hadj
    rw [cyc_adj_val hn3] at hadj
    have z1 : (c (i + 1)).val < (c i).val := hdec i (i + 1) (by omega) (by omega)
    have z2 : (c j).val < (c (i + 1)).val := hdec (i + 1) j (by omega) hj
    rcases hadj with h | h | h | h
    · omega
    · omega
    · omega
    · by_cases hi0 : i = 0
      · have z4 : (c (j + 1)).val < (c j).val := hdec j (j + 1) (by omega) (by omega)
        omega
      · have z3 : (c i).val < (c (i - 1)).val := hdec (i - 1) i (by omega) (by omega)
        have z5 := (c (i - 1)).isLt
        omega
  refine ⟨⟨(Finset.range k).image (fun i => c (2 * i)), ?_, ?_, ?_⟩,
    ⟨(Finset.range k).image (fun i => c (2 * i + 1)), ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have hr := hc (2 * i) (by omega)
    show c (2 * i) ∈ vA τ (2 * k - 1)
    rw [mem_vA]
    exact ⟨by omega, (h2 (c (2 * i)) (by omega)).mpr (by omega)⟩
  · have hinjOn : Set.InjOn (fun i => c (2 * i)) (↑(Finset.range k) : Set ℕ) := by
      intro i hi j hj h
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have h3 := hinj (2 * i) (2 * j) (by omega) (by omega) h
      omega
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
  · intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hij : i ≠ j := fun h => hxy (by rw [h])
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hnadj (2 * i) (2 * j) (by omega) (by omega) (by omega) hadj
    · exact hnadj (2 * j) (2 * i) (by omega) (by omega) (by omega) hadj.symm
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have hr := hc (2 * i + 1) (by omega)
    show c (2 * i + 1) ∈ vB τ (2 * k - 1)
    rw [mem_vB]
    have hne : ¬ (τ.2 (c (2 * i + 1)) = true) := fun h => by
      have h3 := (h2 (c (2 * i + 1)) (by omega)).mp h
      omega
    refine ⟨by omega, ?_⟩
    cases hb : τ.2 (c (2 * i + 1))
    · rfl
    · exact absurd hb hne
  · have hinjOn : Set.InjOn (fun i => c (2 * i + 1)) (↑(Finset.range k) : Set ℕ) := by
      intro i hi j hj h
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have h3 := hinj (2 * i + 1) (2 * j + 1) (by omega) (by omega) h
      omega
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
  · intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hij : i ≠ j := fun h => hxy (by rw [h])
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hnadj (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega) hadj
    · exact hnadj (2 * j + 1) (2 * i + 1) (by omega) (by omega) (by omega) hadj.symm

open Classical in
/-- Colour (plus one) of a stable `k`-set, and `0` for every other set. -/
noncomputable def cf {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    (S : Finset (Fin n)) : ℕ :=
  if h : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n)) then
    (C ⟨S, h⟩).val + 1
  else 0

/-- Largest colour (plus one) of a stable `k`-set inside `A`, and `0` if there is none. -/
noncomputable def colOf {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    (A : Finset (Fin n)) : ℕ :=
  A.powerset.sup (cf C)

lemma cf_pos {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {S : Finset (Fin n)}
    (h : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))) :
    cf C S = (C ⟨S, h⟩).val + 1 := by
  unfold cf
  exact dif_pos h

lemma cf_neg {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {S : Finset (Fin n)}
    (h : ¬ (S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n)))) :
    cf C S = 0 := by
  unfold cf
  exact dif_neg h

lemma cf_le {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    (S : Finset (Fin n)) : cf C S ≤ t := by
  by_cases h : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))
  · rw [cf_pos C h]
    have := (C ⟨S, h⟩).isLt
    omega
  · rw [cf_neg C h]
    exact Nat.zero_le t

lemma colOf_mono {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {A A' : Finset (Fin n)} (h : A ⊆ A') : colOf C A ≤ colOf C A' := by
  unfold colOf
  exact Finset.sup_mono (Finset.powerset_mono.mpr h)

lemma colOf_le {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    (A : Finset (Fin n)) : colOf C A ≤ t := by
  unfold colOf
  exact Finset.sup_le (fun S _ => cf_le C S)

lemma colOf_witness {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {A : Finset (Fin n)} (h : 0 < colOf C A) :
    ∃ S : Finset (Fin n),
      ∃ hS : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n)),
        S ⊆ A ∧ colOf C A = (C ⟨S, hS⟩).val + 1 := by
  obtain ⟨S, hS, hsup⟩ :=
    Finset.exists_mem_eq_sup A.powerset ⟨∅, Finset.empty_mem_powerset A⟩ (cf C)
  have hSA := Finset.mem_powerset.mp hS
  have hsup' : colOf C A = cf C S := hsup
  by_cases hc : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))
  · refine ⟨S, hc, hSA, ?_⟩
    rw [hsup', cf_pos C hc]
  · exfalso
    rw [hsup', cf_neg C hc] at h
    exact lt_irrefl 0 h

lemma colOf_disj {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {A B : Finset (Fin n)} (hd : Disjoint A B) (hA : 0 < colOf C A) (hB : 0 < colOf C B) :
    colOf C A ≠ colOf C B := by
  obtain ⟨S, hS, hSA, hcA⟩ := colOf_witness C hA
  obtain ⟨T, hT, hTB, hcB⟩ := colOf_witness C hB
  intro heq
  have hST : Disjoint S T := hd.mono hSA hTB
  have hadj : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Adj
      ⟨S, hS⟩ ⟨T, hT⟩ := hST
  have hne := C.valid hadj
  apply hne
  apply Fin.ext
  omega

lemma colOf_pos_of {n k t : ℕ} {hk : 0 < k}
    (C : (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k hk).Coloring (Fin t))
    {A S : Finset (Fin n)} (hSA : S ⊆ A)
    (hS : S.card = k ∧ (SimpleGraph.cycleGraph n).IsIndepSet (S : Set (Fin n))) :
    0 < colOf C A := by
  have h1 : cf C S ≤ colOf C A := by
    unfold colOf
    exact Finset.le_sup (Finset.mem_powerset.mpr hSA)
  rw [cf_pos C hS] at h1
  omega

end OMA.P_arxiv_2610_17884_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_17884_R1.H1 := by
  intro k n hk hn hcol
  obtain ⟨C⟩ := hcol
  obtain ⟨A, hA⟩ := OMA.P_arxiv_2610_17884_R1_H1.chain_bound (2 * k) (by omega) (by omega)
    (OMA.P_arxiv_2610_17884_R1_H1.colOf C)
    (fun A A' h => OMA.P_arxiv_2610_17884_R1_H1.colOf_mono C h)
    (fun A B hd hA hB => OMA.P_arxiv_2610_17884_R1_H1.colOf_disj C hd hA hB)
    (fun τ h1 h2 => by
      obtain ⟨⟨S, hSA, hSc, hSi⟩, ⟨T, hTB, hTc, hTi⟩⟩ :=
        OMA.P_arxiv_2610_17884_R1_H1.exit_stable hk hn τ h1 h2
      exact ⟨OMA.P_arxiv_2610_17884_R1_H1.colOf_pos_of C hSA ⟨hSc, hSi⟩,
        OMA.P_arxiv_2610_17884_R1_H1.colOf_pos_of C hTB ⟨hTc, hTi⟩⟩)
  have hle := OMA.P_arxiv_2610_17884_R1_H1.colOf_le C A
  omega
