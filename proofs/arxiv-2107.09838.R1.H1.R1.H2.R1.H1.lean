import OMAReductions.R_arxiv_2107_09838_R1_H1_R1_H2_R1
import Mathlib

/-!
Three-bit cube case of the Sahi inequality for incomparable lower events: for three or four
pairwise incomparable lower sets of the cube with eight points, the alternating cycle sum is
nonnegative.  The permutation sum is unfolded through `Equiv.Perm.decomposeFin`, the orbit
relation of each permutation is read off by iterating at most `n!` steps, and every such
product sum is then evaluated exactly over the twenty lower sets by a kernel computation.
-/

namespace SahiCube

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

def sumFinN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinN n (fun i => f i.succ)

def prodFinN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => f 0 * prodFinN n (fun i => f i.succ)

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f 0 && allFin n (fun i => f i.succ)

theorem allFin_iff : ∀ (n : Nat) (f : Fin n → Bool), allFin n f = true ↔ ∀ i, f i = true
  | 0, f => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, f => by
    simp only [allFin, Bool.and_eq_true, allFin_iff n]
    constructor
    · intro h i
      exact Fin.cases h.1 h.2 i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

/-- `reach f K i j`: some iterate `f^[t] i` with `t < K` equals `j`. -/
def reach {n : Nat} (f : Fin n → Fin n) : Nat → Fin n → Fin n → Bool
  | 0, _, _ => false
  | K + 1, i, j => decide (i = j) || reach f K (f i) j

theorem reach_iff {n : Nat} (f : Fin n → Fin n) :
    ∀ (K : Nat) (i j : Fin n), reach f K i j = true ↔ ∃ t, t < K ∧ Nat.iterate f t i = j
  | 0, i, j => by simp [reach]
  | K + 1, i, j => by
    simp only [reach, Bool.or_eq_true, decide_eq_true_eq, reach_iff f K (f i) j]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.succ_pos _, h⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, h⟩
    · rintro ⟨t, ht, h⟩
      cases t with
      | zero => exact Or.inl h
      | succ t => exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ ht, h⟩

def sw {m : Nat} (p x : Fin (m + 1)) : Fin (m + 1) :=
  if x = 0 then p else if x = p then 0 else x

def dfin {m : Nat} (p : Fin (m + 1)) (g : Fin m → Fin m) : Fin (m + 1) → Fin (m + 1) :=
  fun i => Fin.cases p (fun k => sw p (g k).succ) i

def repB (n : Nat) (R : Fin n → Fin n → Bool) (i : Fin n) : Bool :=
  allFin n (fun j => !R i j || decide (i ≤ j))

theorem repB_iff (n : Nat) (R : Fin n → Fin n → Bool) (i : Fin n) :
    repB n R i = true ↔ ∀ j, R i j = true → i ≤ j := by
  unfold repB
  rw [allFin_iff]
  apply forall_congr'
  intro j
  cases R i j <;> simp

def cnt (n : Nat) (R : Fin n → Fin n → Bool) (L : Fin n → Fin 8 → Bool) (i : Fin n) : Nat :=
  sumFinN 8 (fun x => prodFinN n (fun j => if R i j then (if L j x then 1 else 0) else 1))

/-- Integer weight of one permutation, given its orbit relation `R`
and the membership table `L` of the events. -/
def Tz (n : Nat) (R : Fin n → Fin n → Bool) (L : Fin n → Fin 8 → Bool) : Int :=
  (-1) ^ (sumFinN n (fun i => if repB n R i then 1 else 0) - 1) *
    ((prodFinN n (fun i => if repB n R i then cnt n R L i else 8) : Nat) : Int)

def masks : List Nat := [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51, 55, 63, 85, 87, 95, 119, 127, 255]

def lk (k : Fin 20) (x : Fin 8) : Bool := (masks.getD k.val 0).testBit x.val

def vec8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 8) : Bool :=
  [b0, b1, b2, b3, b4, b5, b6, b7].getD x.val false

def sub8 (x y : Fin 8) : Bool := (x.val &&& y.val) == x.val

theorem enum : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (∀ x y : Fin 8, sub8 x y = true → vec8 b0 b1 b2 b3 b4 b5 b6 b7 y = true →
      vec8 b0 b1 b2 b3 b4 b5 b6 b7 x = true) →
    ∃ k : Fin 20, ∀ x : Fin 8, lk k x = vec8 b0 b1 b2 b3 b4 b5 b6 b7 x := by
  decide +kernel

def pt (x : Fin 8) : Fin 3 → Bool := fun j => x.val.testBit j.val

theorem pt_inj_key : ∀ x y : Fin 8, (∀ j : Fin 3, pt x j = pt y j) → x = y := by decide

theorem hlow : ∀ x y : Fin 8, sub8 x y = true → ∀ j : Fin 3, pt x j ≤ pt y j := by decide

def tbl4 : List Nat := [33825, 52257, 34401, 61153, 42145, 61153, 33843, 52275, 34679, 65535,
  46267, 65535, 34085, 56621, 34679, 65535, 42405, 65535, 37929, 56621, 38505, 65535, 46267, 65535]

def tbl3 : List Nat := [273, 433, 283, 511, 341, 511]

def T4 (p : Fin 4) (q : Fin 3) (r : Fin 2) (i j : Fin 4) : Bool :=
  (tbl4.getD (p.val * 6 + q.val * 2 + r.val) 0).testBit (i.val * 4 + j.val)

def T3 (q : Fin 3) (r : Fin 2) (i j : Fin 3) : Bool :=
  (tbl3.getD (q.val * 2 + r.val) 0).testBit (i.val * 3 + j.val)

theorem table4 : ∀ (p : Fin 4) (q : Fin 3) (r : Fin 2) (i j : Fin 4),
    reach (dfin p (dfin q (dfin r (fun k => k)))) 24 i j = T4 p q r i j := by
  decide +kernel

theorem table3 : ∀ (q : Fin 3) (r : Fin 2) (i j : Fin 3),
    reach (dfin q (dfin r (fun k => k))) 6 i j = T3 q r i j := by
  decide +kernel

def SUB (a b : Fin 20) : Prop := ∀ x : Fin 8, lk a x = true → lk b x = true

def cv4 (c0 c1 c2 c3 : Fin 20) (j : Fin 4) : Fin 20 :=
  Fin.cases c0 (Fin.cases c1 (Fin.cases c2 (fun _ => c3))) j

def cv3 (c0 c1 c2 : Fin 20) (j : Fin 3) : Fin 20 :=
  Fin.cases c0 (Fin.cases c1 (fun _ => c2)) j

def S4 (c0 c1 c2 c3 : Fin 20) : Int :=
  sumFin 4 fun p => sumFin 3 fun q => sumFin 2 fun r =>
    Tz 4 (T4 p q r) (fun j x => lk (cv4 c0 c1 c2 c3 j) x)

def S3 (c0 c1 c2 : Fin 20) : Int :=
  sumFin 3 fun q => sumFin 2 fun r =>
    Tz 3 (T3 q r) (fun j x => lk (cv3 c0 c1 c2 j) x)

def sb (a b : Fin 20) : Bool := allFin 8 fun x => !lk a x || lk b x

theorem sb_false {a b : Fin 20} (h : ¬ SUB a b) : sb a b = false := by
  cases e : sb a b
  · rfl
  · refine absurd ?_ h
    intro x hx
    have := (allFin_iff 8 _).mp e x
    rw [hx] at this
    simpa using this

def chk3 : Bool :=
  allFin 20 fun c0 => allFin 20 fun c1 => sb c0 c1 || sb c1 c0 || allFin 20 fun c2 =>
    sb c0 c2 || sb c2 c0 || sb c1 c2 || sb c2 c1 || decide (0 ≤ S3 c0 c1 c2)

def chk4 (c0 : Fin 20) : Bool :=
  allFin 20 fun c1 => sb c0 c1 || sb c1 c0 || allFin 20 fun c2 =>
    sb c0 c2 || sb c2 c0 || sb c1 c2 || sb c2 c1 || allFin 20 fun c3 =>
    sb c0 c3 || sb c3 c0 || sb c1 c3 || sb c3 c1 || sb c2 c3 || sb c3 c2 ||
      decide (0 ≤ S4 c0 c1 c2 c3)

theorem chk3_ok : chk3 = true := by decide +kernel

theorem chk4_ok : allFin 20 chk4 = true := by decide +kernel

theorem check3 (c0 c1 c2 : Fin 20) (h01 : ¬ SUB c0 c1) (h10 : ¬ SUB c1 c0)
    (h02 : ¬ SUB c0 c2) (h20 : ¬ SUB c2 c0) (h12 : ¬ SUB c1 c2) (h21 : ¬ SUB c2 c1) :
    0 ≤ S3 c0 c1 c2 := by
  have h1 := (allFin_iff 20 _).mp ((allFin_iff 20 _).mp chk3_ok c0) c1
  simp only [sb_false h01, sb_false h10, Bool.false_or] at h1
  have h2 := (allFin_iff 20 _).mp h1 c2
  simp only [sb_false h02, sb_false h20, sb_false h12, sb_false h21, Bool.false_or] at h2
  exact of_decide_eq_true h2

theorem check4 (c0 c1 c2 c3 : Fin 20) (h01 : ¬ SUB c0 c1) (h10 : ¬ SUB c1 c0)
    (h02 : ¬ SUB c0 c2) (h20 : ¬ SUB c2 c0) (h12 : ¬ SUB c1 c2) (h21 : ¬ SUB c2 c1)
    (h03 : ¬ SUB c0 c3) (h30 : ¬ SUB c3 c0) (h13 : ¬ SUB c1 c3) (h31 : ¬ SUB c3 c1)
    (h23 : ¬ SUB c2 c3) (h32 : ¬ SUB c3 c2) :
    0 ≤ S4 c0 c1 c2 c3 := by
  have h1 := (allFin_iff 20 _).mp ((allFin_iff 20 _).mp chk4_ok c0) c1
  simp only [sb_false h01, sb_false h10, Bool.false_or] at h1
  have h2 := (allFin_iff 20 _).mp h1 c2
  simp only [sb_false h02, sb_false h20, sb_false h12, sb_false h21, Bool.false_or] at h2
  have h3 := (allFin_iff 20 _).mp h2 c3
  simp only [sb_false h03, sb_false h30, sb_false h13, sb_false h31, sb_false h23,
    sb_false h32, Bool.false_or] at h3
  exact of_decide_eq_true h3


open Finset

theorem sumFin_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq n, Fin.sum_univ_succ]

theorem sumFinN_eq : ∀ (n : ℕ) (f : Fin n → ℕ), sumFinN n f = ∑ i, f i
  | 0, f => by simp [sumFinN]
  | n + 1, f => by rw [sumFinN, sumFinN_eq n, Fin.sum_univ_succ]

theorem prodFinN_eq : ∀ (n : ℕ) (f : Fin n → ℕ), prodFinN n f = ∏ i, f i
  | 0, f => by simp [prodFinN]
  | n + 1, f => by rw [prodFinN, prodFinN_eq n, Fin.prod_univ_succ]

theorem pt_bij : Function.Bijective pt := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => pt_inj_key x y (fun j => congrFun h j), ?_⟩
  first
  | simp
  | decide
  | rfl

open Classical in
/-- Membership of the `x`-th cube point in `S`, as a Boolean. -/
noncomputable def memv (S : Set (Fin 3 → Bool)) (x : Fin 8) : Bool := decide (pt x ∈ S)

theorem memv_iff (S : Set (Fin 3 → Bool)) (x : Fin 8) : memv S x = true ↔ pt x ∈ S := by
  classical
  unfold memv
  by_cases h : pt x ∈ S <;> simp [h]

theorem vec8_eq (w : Fin 8 → Bool) (x : Fin 8) :
    vec8 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) x = w x := by
  fin_cases x <;> rfl

theorem sc_code_exists (S : Set (Fin 3 → Bool)) (hS : IsLowerSet S) :
    ∃ k : Fin 20, ∀ x : Fin 8, (pt x ∈ S ↔ lk k x = true) := by
  obtain ⟨k, hk⟩ := enum (memv S 0) (memv S 1) (memv S 2) (memv S 3) (memv S 4) (memv S 5)
    (memv S 6) (memv S 7) (by
      intro x y hxy hy
      rw [vec8_eq (memv S)] at hy ⊢
      exact (memv_iff S x).mpr (hS (Pi.le_def.mpr (hlow x y hxy)) ((memv_iff S y).mp hy)))
  refine ⟨k, fun x => ?_⟩
  rw [hk x, vec8_eq (memv S), memv_iff]

theorem sc_sameCycle_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : ℕ)
    (hK : Fintype.card (Equiv.Perm (Fin n)) ≤ K) (i j : Fin n) :
    σ.SameCycle i j ↔ reach (⇑σ) K i j = true := by
  rw [reach_iff]
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := h.exists_pow_eq'
    refine ⟨t, lt_of_lt_of_le ht (orderOf_le_card_univ.trans hK), ?_⟩
    rw [Equiv.Perm.iterate_eq_pow]
    exact e
  · rintro ⟨t, -, e⟩
    refine ⟨(t : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact e

theorem sc_cycles_prod {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Fin n → Fin n → Bool)
    (hR : ∀ i j, σ.SameCycle i j ↔ R i j = true) {M : Type} [CommMonoid M]
    (g : Finset (Fin n) → M) :
    (OMA.S_arxiv_2107_09838.cycles σ).card =
        (univ.filter (fun i => ∀ j, R i j = true → i ≤ j)).card ∧
      ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ, g c =
        ∏ i ∈ univ.filter (fun i => ∀ j, R i j = true → i ≤ j),
          g (univ.filter (fun j => R i j = true)) := by
  have hrefl : ∀ i, R i i = true := fun i => (hR i i).mp (Equiv.Perm.SameCycle.refl σ i)
  have hsymm : ∀ i j, R i j = true → R j i = true :=
    fun i j h => (hR j i).mp ((hR i j).mpr h).symm
  have htrans : ∀ i j k, R i j = true → R j k = true → R i k = true :=
    fun i j k h1 h2 => (hR i k).mp (((hR i j).mpr h1).trans ((hR j k).mpr h2))
  have hinj : Set.InjOn (fun i => univ.filter (fun j => R i j = true))
      ↑(univ.filter (fun i => ∀ j, R i j = true → i ≤ j)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have hab' : univ.filter (fun j => R a j = true) = univ.filter (fun j => R b j = true) := hab
    have hmem : b ∈ univ.filter (fun j => R b j = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl b⟩
    rw [← hab'] at hmem
    have hab1 : R a b = true := (Finset.mem_filter.mp hmem).2
    exact le_antisymm (ha' b hab1) (hb' a (hsymm a b hab1))
  have himg : OMA.S_arxiv_2107_09838.cycles σ =
      (univ.filter (fun i => ∀ j, R i j = true → i ≤ j)).image
        (fun i => univ.filter (fun j => R i j = true)) := by
    unfold OMA.S_arxiv_2107_09838.cycles
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      have hne : (univ.filter (fun j => R i j = true)).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      refine ⟨(univ.filter (fun j => R i j = true)).min' hne, ?_, ?_⟩
      · intro j hj
        exact Finset.min'_le (univ.filter (fun j => R i j = true)) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans i _ j hm hj⟩)
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR]
        exact ⟨fun h => htrans _ _ _ hm h, fun h => htrans _ _ _ (hsymm _ _ hm) h⟩
    · rintro ⟨a, -, rfl⟩
      refine ⟨a, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR]
  refine ⟨?_, ?_⟩
  · rw [himg, Finset.card_image_of_injOn hinj]
  · rw [himg, Finset.prod_image hinj]

theorem sc_term_eq {n : ℕ} (A : Fin n → Set (Fin 3 → Bool)) (code : Fin n → Fin 20)
    (hcode : ∀ i x, pt x ∈ A i ↔ lk (code i) x = true) (σ : Equiv.Perm (Fin n))
    (R : Fin n → Fin n → Bool) (hR : ∀ i j, σ.SameCycle i j ↔ R i j = true) :
    (-1 : ℝ) ^ ((OMA.S_arxiv_2107_09838.cycles σ).card - 1) *
        ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
          (∑ b : Fin 3 → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ) ^ 3 =
      (Tz n R (fun j x => lk (code j) x) : ℝ) / 8 ^ n := by
  obtain ⟨hc, hp⟩ := sc_cycles_prod σ R hR
    (fun c => (∑ b : Fin 3 → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ) ^ 3)
  rw [hc, hp]
  have F1 : ∀ i, (∑ b : Fin 3 → Bool, ∏ j ∈ univ.filter (fun j => R i j = true),
      (A j).indicator (fun _ => (1 : ℝ)) b) = (cnt n R (fun j x => lk (code j) x) i : ℝ) := by
    intro i
    classical
    rw [← pt_bij.sum_comp, cnt, sumFinN_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prodFinN_eq, Nat.cast_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : R i j = true <;> by_cases h2 : lk (code j) x = true <;>
      simp [h1, h2, Set.indicator_apply, hcode]
  have F2 : (univ.filter (fun i => ∀ j, R i j = true → i ≤ j)).card =
      sumFinN n (fun i => if repB n R i then 1 else 0) := by
    rw [sumFinN_eq, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ∀ j, R i j = true → i ≤ j
    · rw [if_pos h, if_pos ((repB_iff n R i).mpr h)]
    · rw [if_neg h, if_neg (mt (repB_iff n R i).mp h)]
  have F3 : ∏ i ∈ univ.filter (fun i => ∀ j, R i j = true → i ≤ j),
      ((cnt n R (fun j x => lk (code j) x) i : ℝ) / (2 : ℝ) ^ 3) =
      (prodFinN n (fun i => if repB n R i then cnt n R (fun j x => lk (code j) x) i else 8) : ℝ) /
        8 ^ n := by
    rw [Finset.prod_filter, prodFinN_eq, Nat.cast_prod, ← Fin.prod_const n (8 : ℝ), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : ∀ j, R i j = true → i ≤ j
    · rw [if_pos h, if_pos ((repB_iff n R i).mpr h)]
      norm_num
    · rw [if_neg h, if_neg (mt (repB_iff n R i).mp h)]
      norm_num
  simp only [F1]
  rw [F3, F2, Tz]
  first
  | (push_cast; ring)
  | (rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring)

theorem sc_sum_perm (m : ℕ) (G : (Fin (m + 1) → Fin (m + 1)) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), G ⇑σ =
      ∑ p : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), G (dfin p ⇑τ) := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := m)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun τ _ => ?_
  refine congrArg G (funext fun i => ?_)
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [dfin]
  · first
    | simp [dfin, sw, Equiv.swap_apply_def]
    | (simp only [dfin, sw, Fin.cases_succ, Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_apply_def])

theorem sc_perm_one (τ : Equiv.Perm (Fin 1)) : (⇑τ : Fin 1 → Fin 1) = fun k => k :=
  funext fun k => Fin.ext (by have := (τ k).isLt; have := k.isLt; omega)

theorem sc_sum_perm_one (G : (Fin 1 → Fin 1) → ℝ) :
    ∑ τ : Equiv.Perm (Fin 1), G ⇑τ = G (fun k => k) := by
  first
  | simp only [sc_perm_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_one, one_smul]
  | simp [sc_perm_one, Fintype.card_perm]

theorem sc_sum_perm3 (G : (Fin 3 → Fin 3) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), G ⇑σ =
      ∑ q : Fin 3, ∑ r : Fin 2, G (dfin q (dfin r (fun k => k))) := by
  rw [sc_sum_perm 2 G]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sc_sum_perm 1 (fun g => G (dfin q g))]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact sc_sum_perm_one (fun g => G (dfin q (dfin r g)))

theorem sc_sum_perm4 (G : (Fin 4 → Fin 4) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), G ⇑σ =
      ∑ p : Fin 4, ∑ q : Fin 3, ∑ r : Fin 2, G (dfin p (dfin q (dfin r (fun k => k)))) := by
  rw [sc_sum_perm 3 G]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sc_sum_perm3 (fun g => G (dfin p g))

theorem sc_key : ∀ (n : ℕ) (A : Fin n → Set (Fin 3 → Bool)), 3 ≤ n → n ≤ 4 →
    (∀ i, IsLowerSet (A i)) → (∀ i j, i ≠ j → ¬ A i ⊆ A j) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((OMA.S_arxiv_2107_09838.cycles σ).card - 1) *
      ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
        (∑ b : Fin 3 → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) / (2 : ℝ) ^ 3 := by
  intro n A hn3 hn4 hA hInc
  choose code hcode using fun i => sc_code_exists (A i) (hA i)
  have hsub : ∀ i j, i ≠ j → ¬ SUB (code i) (code j) := by
    intro i j hij hs
    apply hInc i j hij
    intro b hb
    obtain ⟨x, rfl⟩ := pt_bij.2 b
    exact (hcode j x).mpr (hs x ((hcode i x).mp hb))
  obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
  · have hK : Fintype.card (Equiv.Perm (Fin 3)) ≤ 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    rw [Finset.sum_congr rfl fun σ _ => sc_term_eq A code hcode σ _ (sc_sameCycle_iff σ 6 hK)]
    rw [sc_sum_perm3 (fun f => (Tz 3 (fun i j => reach f 6 i j) (fun j x => lk (code j) x) : ℝ) /
      8 ^ 3)]
    simp only [table3]
    have hS := check3 (code 0) (code 1) (code 2) (hsub 0 1 (by decide)) (hsub 1 0 (by decide))
      (hsub 0 2 (by decide)) (hsub 2 0 (by decide)) (hsub 1 2 (by decide)) (hsub 2 1 (by decide))
    have hcv : ∀ j, cv3 (code 0) (code 1) (code 2) j = code j := by
      intro j
      fin_cases j <;> rfl
    simp only [S3, sumFin_eq, hcv] at hS
    have hR : (0 : ℝ) ≤ ((∑ q : Fin 3, ∑ r : Fin 2,
        Tz 3 (T3 q r) (fun j x => lk (code j) x) : ℤ) : ℝ) := by exact_mod_cast hS
    refine le_of_le_of_eq (div_nonneg hR (by positivity : (0 : ℝ) ≤ 8 ^ 3)) ?_
    simp only [Int.cast_sum, Finset.sum_div]
  · have hK : Fintype.card (Equiv.Perm (Fin 4)) ≤ 24 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    rw [Finset.sum_congr rfl fun σ _ => sc_term_eq A code hcode σ _ (sc_sameCycle_iff σ 24 hK)]
    rw [sc_sum_perm4 (fun f => (Tz 4 (fun i j => reach f 24 i j) (fun j x => lk (code j) x) : ℝ) /
      8 ^ 4)]
    simp only [table4]
    have hS := check4 (code 0) (code 1) (code 2) (code 3) (hsub 0 1 (by decide))
      (hsub 1 0 (by decide)) (hsub 0 2 (by decide)) (hsub 2 0 (by decide)) (hsub 1 2 (by decide))
      (hsub 2 1 (by decide)) (hsub 0 3 (by decide)) (hsub 3 0 (by decide)) (hsub 1 3 (by decide))
      (hsub 3 1 (by decide)) (hsub 2 3 (by decide)) (hsub 3 2 (by decide))
    have hcv : ∀ j, cv4 (code 0) (code 1) (code 2) (code 3) j = code j := by
      intro j
      fin_cases j <;> rfl
    simp only [S4, sumFin_eq, hcv] at hS
    have hR : (0 : ℝ) ≤ ((∑ p : Fin 4, ∑ q : Fin 3, ∑ r : Fin 2,
        Tz 4 (T4 p q r) (fun j x => lk (code j) x) : ℤ) : ℝ) := by exact_mod_cast hS
    refine le_of_le_of_eq (div_nonneg hR (by positivity : (0 : ℝ) ≤ 8 ^ 4)) ?_
    simp only [Int.cast_sum, Finset.sum_div]

end SahiCube

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H1
  first
  | exact SahiCube.sc_key
  | exact fun n A h1 h2 h3 h4 => by convert SahiCube.sc_key n A h1 h2 h3 h4 using 3
