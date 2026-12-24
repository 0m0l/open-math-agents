-- Credit: @GusEllerm
import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace OMA.P_random_cluster_connectivity_positive_correlation_R3_H2

open OMA.S_random_cluster_connectivity_positive_correlation
open Finset Filter Topology

/-! ## Part A: Explicit finite 3-regular bipartite graph of girth ≥ `g` via Sanov's free group -/

private inductive Step where
  | Ap | Am | Bp | Bm
  deriving DecidableEq

private def Step.inv : Step → Step
  | .Ap => .Am
  | .Am => .Ap
  | .Bp => .Bm
  | .Bm => .Bp

private def Step.act : Step → ℤ × ℤ → ℤ × ℤ
  | .Ap, (x, y) => (x + 2 * y, y)
  | .Am, (x, y) => (x - 2 * y, y)
  | .Bp, (x, y) => (x, y + 2 * x)
  | .Bm, (x, y) => (x, y - 2 * x)

private def Step.actList : List Step → ℤ × ℤ → ℤ × ℤ
  | [], v => v
  | s :: ws, v => s.act (Step.actList ws v)

private lemma Step.actList_append (ws1 ws2 : List Step) (v : ℤ × ℤ) :
    Step.actList (ws1 ++ ws2) v = Step.actList ws1 (Step.actList ws2 v) := by
  induction ws1 with
  | nil => rfl
  | cons s ws ih => simp only [List.cons_append, Step.actList, ih]

private def Step.inReg : Step → ℤ × ℤ → Prop
  | .Ap, (x, y) => |y| < |x| ∧ 0 ≤ x * y ∧ 2 ≤ |x|
  | .Am, (x, y) => |y| < |x| ∧ x * y ≤ 0 ∧ 2 ≤ |x|
  | .Bp, (x, y) => |x| < |y| ∧ 0 ≤ x * y ∧ 2 ≤ |y|
  | .Bm, (x, y) => |x| < |y| ∧ x * y ≤ 0 ∧ 2 ≤ |y|

private def Step.startVec : Step → ℤ × ℤ
  | .Ap => (0, 1)
  | .Am => (0, 1)
  | .Bp => (1, 0)
  | .Bm => (1, 0)

private lemma Step.startVec_reg (s : Step) : s.inReg (s.act s.startVec) := by
  cases s <;> norm_num [Step.inReg, Step.act, Step.startVec]

private lemma abs_add_of_mul_nonneg {a b : ℤ} (h : 0 ≤ a * b) : |a + b| = |a| + |b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by omega)]; ring
  · have : a = 0 ∨ b = 0 := by
      by_contra hne; push Not at hne
      have : a * b < 0 := mul_neg_of_neg_of_pos (lt_of_le_of_ne ha hne.1) (lt_of_le_of_ne hb (Ne.symm hne.2))
      omega
    rcases this with rfl | rfl <;> simp
  · have : a = 0 ∨ b = 0 := by
      by_contra hne; push Not at hne
      have : a * b < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm hne.1)) (lt_of_le_of_ne hb hne.2)
      omega
    rcases this with rfl | rfl <;> simp
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by omega)]

private lemma abs_sub_of_mul_nonpos {a b : ℤ} (h : a * b ≤ 0) : |a - b| = |a| + |b| := by
  have h' : 0 ≤ a * (-b) := by linarith
  simpa [sub_eq_add_neg, abs_neg] using abs_add_of_mul_nonneg h'

private lemma Step.pingpong {s t : Step} (hne : s ≠ t.inv) {v : ℤ × ℤ} (hv : t.inReg v) :
    s.inReg (s.act v) := by
  rcases v with ⟨x, y⟩
  have hxy_le : ∀ a b : ℤ, |a| < |b| → |a * b| ≤ b * b := fun a b h => by
    rw [abs_mul]
    have hb0 : 0 ≤ |b| := abs_nonneg b
    have hmul : |a| * |b| ≤ |b| * |b| := mul_le_mul_of_nonneg_right h.le hb0
    simpa [abs_mul_abs_self] using hmul
  have h_add_y : ∀ a b : ℤ, |a| < |b| → 2 ≤ |b| →
      |b| < |a + 2 * b| ∧ 0 ≤ (a + 2 * b) * b ∧ 2 ≤ |a + 2 * b| := fun a b h1 h2 => by
    have htri : |2 * b| ≤ |a + 2 * b| + |a| := by
      have := abs_sub (a + 2 * b) a
      simpa using this
    have h2b : |2 * b| = 2 * |b| := by rw [abs_mul]; norm_num
    have hbb := hxy_le a b h1
    have hneg : -(b * b) ≤ a * b := neg_le_of_abs_le hbb
    exact ⟨by omega, by nlinarith [sq_nonneg b], by omega⟩
  have h_sub_y : ∀ a b : ℤ, |a| < |b| → 2 ≤ |b| →
      |b| < |a - 2 * b| ∧ (a - 2 * b) * b ≤ 0 ∧ 2 ≤ |a - 2 * b| := fun a b h1 h2 => by
    have htri : |2 * b| ≤ |a - 2 * b| + |a| := by
      have := abs_sub a (a - 2 * b)
      simpa [add_comm] using this
    have h2b : |2 * b| = 2 * |b| := by rw [abs_mul]; norm_num
    have hbb := hxy_le a b h1
    have hpos : a * b ≤ b * b := le_of_abs_le hbb
    exact ⟨by omega, by nlinarith [sq_nonneg b], by omega⟩
  have h_same_add : ∀ a b : ℤ, |b| < |a| → 0 ≤ a * b → 2 ≤ |a| →
      |b| < |a + 2 * b| ∧ 0 ≤ (a + 2 * b) * b ∧ 2 ≤ |a + 2 * b| := fun a b h1 h2 h3 => by
    have hab : |a + 2 * b| = |a| + |2 * b| := abs_add_of_mul_nonneg (by linarith)
    have h2b : |2 * b| = 2 * |b| := by rw [abs_mul]; norm_num
    have hb0 : 0 ≤ |b| := abs_nonneg b
    exact ⟨by omega, by nlinarith [sq_nonneg b], by omega⟩
  have h_same_sub : ∀ a b : ℤ, |b| < |a| → a * b ≤ 0 → 2 ≤ |a| →
      |b| < |a - 2 * b| ∧ (a - 2 * b) * b ≤ 0 ∧ 2 ≤ |a - 2 * b| := fun a b h1 h2 h3 => by
    have hab : |a - 2 * b| = |a| + |2 * b| := abs_sub_of_mul_nonpos (by linarith)
    have h2b : |2 * b| = 2 * |b| := by rw [abs_mul]; norm_num
    have hb0 : 0 ≤ |b| := abs_nonneg b
    exact ⟨by omega, by nlinarith [sq_nonneg b], by omega⟩
  cases s <;> cases t <;> simp only [Step.inv, ne_eq, not_true_eq_false] at hne
  all_goals simp only [Step.inReg, Step.act] at hv ⊢
  · exact h_same_add x y hv.1 hv.2.1 hv.2.2
  · exact h_add_y x y hv.1 hv.2.2
  · exact h_add_y x y hv.1 hv.2.2
  · exact h_same_sub x y hv.1 hv.2.1 hv.2.2
  · exact h_sub_y x y hv.1 hv.2.2
  · exact h_sub_y x y hv.1 hv.2.2
  · have h := h_add_y y x hv.1 hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · have h := h_add_y y x hv.1 hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · have h := h_same_add y x hv.1 (by linarith [hv.2.1]) hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · have h := h_sub_y y x hv.1 hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · have h := h_sub_y y x hv.1 hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  · have h := h_same_sub y x hv.1 (by linarith [hv.2.1]) hv.2.2; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

private lemma Step.act_bound (s : Step) (v : ℤ × ℤ) :
    max |(s.act v).1| |(s.act v).2| ≤ 3 * max |v.1| |v.2| := by
  rcases v with ⟨x, y⟩
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have h1 := abs_add_le x (2 * y)
  have h2 := abs_sub x (2 * y)
  have h3 := abs_add_le y (2 * x)
  have h4 := abs_sub y (2 * x)
  have h5 : |2 * y| = 2 * |y| := by rw [abs_mul]; norm_num
  have h6 : |2 * x| = 2 * |x| := by rw [abs_mul]; norm_num
  cases s <;> simp only [Step.act] <;> apply max_le <;> omega

private lemma Step.actList_bound (ws : List Step) (v : ℤ × ℤ) :
    max |(Step.actList ws v).1| |(Step.actList ws v).2| ≤ 3 ^ ws.length * max |v.1| |v.2| := by
  induction ws with
  | nil => simp [Step.actList]
  | cons s ws ih =>
    simp only [Step.actList, List.length_cons, pow_succ']
    calc
      max |(s.act (Step.actList ws v)).1| |(s.act (Step.actList ws v)).2|
          ≤ 3 * max |(Step.actList ws v).1| |(Step.actList ws v).2| := s.act_bound _
      _ ≤ 3 * (3 ^ ws.length * max |v.1| |v.2|) := by nlinarith
      _ = 3 * 3 ^ ws.length * max |v.1| |v.2| := by ring

private lemma Step.actList_inReg :
    ∀ (ws : List Step) (s : Step), (s :: ws).IsChain (fun a b => a ≠ b.inv) →
      ∃ v0 : ℤ × ℤ, (v0 = (1, 0) ∨ v0 = (0, 1)) ∧ s.inReg (Step.actList (s :: ws) v0) := by
  intro ws
  induction ws with
  | nil =>
    intro s _
    refine ⟨s.startVec, ?_, s.startVec_reg⟩
    cases s <;> simp [Step.startVec]
  | cons t rest ih =>
    intro s hch
    rw [List.isChain_cons_cons] at hch
    obtain ⟨v0, hv0, hreg⟩ := ih t hch.2
    exact ⟨v0, hv0, Step.pingpong hch.1 hreg⟩

private lemma Step.actList_ne_mod (ws : List Step) (hne : ws ≠ [])
    (hred : ws.IsChain (fun a b => a ≠ b.inv)) (M : ℕ) (hM : 3 ^ ws.length + 2 ≤ M) :
    ∃ v0 : ℤ × ℤ, (v0 = (1, 0) ∨ v0 = (0, 1)) ∧
      (((Step.actList ws v0).1 : ZMod M) ≠ (v0.1 : ZMod M) ∨
       ((Step.actList ws v0).2 : ZMod M) ≠ (v0.2 : ZMod M)) := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons s rest =>
    obtain ⟨v0, hv0, hreg⟩ := Step.actList_inReg rest s hred
    have hv0_max : max |v0.1| |v0.2| = 1 := by
      rcases hv0 with rfl | rfl <;> norm_num
    have hbd := Step.actList_bound (s :: rest) v0
    rw [hv0_max, mul_one] at hbd
    set w := Step.actList (s :: rest) v0
    have hge2 : 2 ≤ |w.1| ∨ 2 ≤ |w.2| := by
      cases s <;> simp only [Step.inReg] at hreg
      · exact Or.inl hreg.2.2
      · exact Or.inl hreg.2.2
      · exact Or.inr hreg.2.2
      · exact Or.inr hreg.2.2
    have hmod_ne : ∀ a b : ℤ, a ≠ b → |a - b| < (M : ℤ) → (a : ZMod M) ≠ (b : ZMod M) := by
      intro a b hab hlt heq
      have h0 : ((a - b : ℤ) : ZMod M) = 0 := by push_cast; exact sub_eq_zero.mpr heq
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hdvd : (M : ℤ) ∣ |a - b| := by
        rcases le_or_gt 0 (a - b) with h | h
        · rw [abs_of_nonneg h]; exact h0
        · rw [abs_of_neg h]; exact dvd_neg.mpr h0
      have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
      have hle : (M : ℤ) ≤ |a - b| := Int.le_of_dvd hpos hdvd
      omega
    have h1_le : |v0.1| ≤ 1 ∧ |v0.2| ≤ 1 := by rcases hv0 with rfl | rfl <;> norm_num
    have hw1 : |w.1| ≤ (3 : ℤ) ^ (s :: rest).length := le_trans (le_max_left _ _) hbd
    have hw2 : |w.2| ≤ (3 : ℤ) ^ (s :: rest).length := le_trans (le_max_right _ _) hbd
    have hM_z : (3 : ℤ) ^ (s :: rest).length + 2 ≤ (M : ℤ) := by exact_mod_cast hM
    refine ⟨v0, hv0, ?_⟩
    rcases hge2 with h2 | h2
    · left
      refine hmod_ne w.1 v0.1 ?_ ?_
      · intro heq; rw [heq] at h2; omega
      · have := abs_sub w.1 v0.1; omega
    · right
      refine hmod_ne w.2 v0.2 ?_ ?_
      · intro heq; rw [heq] at h2; omega
      · have := abs_sub w.2 v0.2; omega

/-- Finite group `SL₂(ZMod M)` represented as 4-tuples with `a * d - b * c = 1`. -/
private structure SL2 (M : ℕ) where
  a : ZMod M
  b : ZMod M
  c : ZMod M
  d : ZMod M
  det : a * d - b * c = 1
  deriving DecidableEq

private lemma SL2.ext {M : ℕ} {X Y : SL2 M}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp_all

private noncomputable instance instFintypeSL2 (M : ℕ) [NeZero M] : Fintype (SL2 M) := by
  classical
  let e : SL2 M ≃ {p : ZMod M × ZMod M × ZMod M × ZMod M // p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 1} :=
    { toFun := fun X => ⟨(X.a, X.b, X.c, X.d), X.det⟩
      invFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

private def SL2.one (M : ℕ) : SL2 M := ⟨1, 0, 0, 1, by ring⟩

private def SL2.mul {M : ℕ} (X Y : SL2 M) : SL2 M :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d, by
    have h1 := X.det; have h2 := Y.det
    linear_combination (Y.a * Y.d - Y.b * Y.c) * h1 + h2⟩

private def SL2.inv {M : ℕ} (X : SL2 M) : SL2 M :=
  ⟨X.d, -X.b, -X.c, X.a, by linear_combination X.det⟩

private lemma SL2.mul_assoc {M : ℕ} (X Y Z : SL2 M) :
    SL2.mul (SL2.mul X Y) Z = SL2.mul X (SL2.mul Y Z) := by
  apply SL2.ext <;> simp [SL2.mul] <;> ring

private lemma SL2.one_mul {M : ℕ} (X : SL2 M) : SL2.mul (SL2.one M) X = X := by
  apply SL2.ext <;> simp [SL2.mul, SL2.one]

private lemma SL2.mul_one {M : ℕ} (X : SL2 M) : SL2.mul X (SL2.one M) = X := by
  apply SL2.ext <;> simp [SL2.mul, SL2.one]

private lemma SL2.inv_mul_cancel {M : ℕ} (X : SL2 M) :
    SL2.mul (SL2.inv X) X = SL2.one M := by
  apply SL2.ext <;> simp [SL2.mul, SL2.inv, SL2.one]
  · linear_combination X.det
  · ring
  · ring
  · linear_combination X.det

private lemma SL2.mul_inv_cancel {M : ℕ} (X : SL2 M) :
    SL2.mul X (SL2.inv X) = SL2.one M := by
  apply SL2.ext <;> simp [SL2.mul, SL2.inv, SL2.one]
  · linear_combination X.det
  · ring
  · ring
  · linear_combination X.det

private lemma SL2.mul_inv_cancel_left {M : ℕ} (X Y : SL2 M) :
    SL2.mul X (SL2.mul (SL2.inv X) Y) = Y := by
  rw [← SL2.mul_assoc, SL2.mul_inv_cancel, SL2.one_mul]

private lemma SL2.inv_mul_cancel_left {M : ℕ} (X Y : SL2 M) :
    SL2.mul (SL2.inv X) (SL2.mul X Y) = Y := by
  rw [← SL2.mul_assoc, SL2.inv_mul_cancel, SL2.one_mul]

private lemma SL2.mul_right_cancel {M : ℕ} {X Y Z : SL2 M}
    (h : SL2.mul X Z = SL2.mul Y Z) : X = Y := by
  have := congrArg (fun W => SL2.mul W (SL2.inv Z)) h
  simpa [SL2.mul_assoc, SL2.mul_inv_cancel, SL2.mul_one] using this

private def Step.toSL2 (M : ℕ) : Step → SL2 M
  | .Ap => ⟨1, 2, 0, 1, by ring⟩
  | .Am => ⟨1, -2, 0, 1, by ring⟩
  | .Bp => ⟨1, 0, 2, 1, by ring⟩
  | .Bm => ⟨1, 0, -2, 1, by ring⟩

private def Step.listToSL2 (M : ℕ) : List Step → SL2 M
  | [] => SL2.one M
  | s :: ws => SL2.mul (s.toSL2 M) (Step.listToSL2 M ws)

private lemma Step.listToSL2_append (M : ℕ) (ws1 ws2 : List Step) :
    Step.listToSL2 M (ws1 ++ ws2) = SL2.mul (Step.listToSL2 M ws1) (Step.listToSL2 M ws2) := by
  induction ws1 with
  | nil => simp [Step.listToSL2, SL2.one_mul]
  | cons s ws ih => simp [Step.listToSL2, ih, SL2.mul_assoc]

/-- The columns of `Step.listToSL2 M ws` match `Step.actList ws (1, 0)` and `(0, 1)` mod `M`. -/
private lemma Step.listToSL2_cols (M : ℕ) (ws : List Step) :
    ((Step.listToSL2 M ws).a = ((Step.actList ws (1, 0)).1 : ZMod M) ∧
     (Step.listToSL2 M ws).c = ((Step.actList ws (1, 0)).2 : ZMod M)) ∧
    ((Step.listToSL2 M ws).b = ((Step.actList ws (0, 1)).1 : ZMod M) ∧
     (Step.listToSL2 M ws).d = ((Step.actList ws (0, 1)).2 : ZMod M)) := by
  induction ws with
  | nil => simp [Step.listToSL2, Step.actList, SL2.one]
  | cons s ws ih =>
    rcases ih with ⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩
    cases s <;>
    simp only [Step.listToSL2, Step.toSL2, SL2.mul, Step.actList, Step.act, ha, hb, hc, hd] <;>
    exact ⟨⟨by push_cast; ring, by push_cast; ring⟩, ⟨by push_cast; ring, by push_cast; ring⟩⟩

private lemma Step.listToSL2_ne_one (ws : List Step) (hne : ws ≠ [])
    (hred : ws.IsChain (fun a b => a ≠ b.inv)) (M : ℕ) (hM : 3 ^ ws.length + 2 ≤ M) :
    Step.listToSL2 M ws ≠ SL2.one M := by
  intro heq
  obtain ⟨v0, hv0, hne_col⟩ := Step.actList_ne_mod ws hne hred M hM
  obtain ⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩ := Step.listToSL2_cols M ws
  rcases hv0 with rfl | rfl
  · rcases hne_col with h1 | h2
    · apply h1; rw [← ha, heq]; simp [SL2.one]
    · apply h2; rw [← hc, heq]; simp [SL2.one]
  · rcases hne_col with h1 | h2
    · apply h1; rw [← hb, heq]; simp [SL2.one]
    · apply h2; rw [← hd, heq]; simp [SL2.one]

/-- Generators `I, A, B` of our 3-regular bipartite Cayley graph `H_g`. -/
private def gen (M : ℕ) : Fin 3 → SL2 M
  | ⟨0, _⟩ => SL2.one M
  | ⟨1, _⟩ => Step.Ap.toSL2 M
  | ⟨2, _⟩ => Step.Bp.toSL2 M

private lemma gen_inj {M : ℕ} (hM : 5 ≤ M) : Function.Injective (gen M) := by
  have h2ne0 : (2 : ZMod M) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod M) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  · have := congrArg SL2.b hij; simp [gen, SL2.one, Step.toSL2] at this; exact absurd this.symm h2ne0
  · have := congrArg SL2.c hij; simp [gen, SL2.one, Step.toSL2] at this; exact absurd this.symm h2ne0
  · have := congrArg SL2.b hij; simp [gen, SL2.one, Step.toSL2] at this; exact absurd this h2ne0
  · have := congrArg SL2.b hij; simp [gen, Step.toSL2] at this; exact absurd this h2ne0
  · have := congrArg SL2.c hij; simp [gen, SL2.one, Step.toSL2] at this; exact absurd this h2ne0
  · have := congrArg SL2.b hij; simp [gen, Step.toSL2] at this; exact absurd this.symm h2ne0

private def wordOfPair (l k : Fin 3) : List Step :=
  match l.1, k.1 with
  | 0, 1 => [.Ap]
  | 0, 2 => [.Bp]
  | 1, 0 => [.Am]
  | 2, 0 => [.Bm]
  | 1, 2 => [.Am, .Bp]
  | 2, 1 => [.Bm, .Ap]
  | _, _ => []

private lemma wordOfPair_ne_nil {l k : Fin 3} (hne : l ≠ k) : wordOfPair l k ≠ [] := by
  fin_cases l <;> fin_cases k <;> simp_all [wordOfPair]

private lemma wordOfPair_len {l k : Fin 3} : (wordOfPair l k).length ≤ 2 := by
  fin_cases l <;> fin_cases k <;> decide

private lemma wordOfPair_chain {l k : Fin 3} (hne : l ≠ k) :
    (wordOfPair l k).IsChain (fun a b => a ≠ b.inv) := by
  fin_cases l <;> fin_cases k <;> simp_all [wordOfPair, Step.inv]

private lemma wordOfPair_join {l1 k1 l2 k2 : Fin 3} (h1 : l1 ≠ k1) (h2 : l2 ≠ k2) (hj : k1 ≠ l2) :
    ∀ a b, (wordOfPair l1 k1).getLast? = some a → (wordOfPair l2 k2).head? = some b → a ≠ b.inv := by
  fin_cases l1 <;> fin_cases k1 <;> fin_cases l2 <;> fin_cases k2 <;>
    simp_all [wordOfPair, Step.inv]

private lemma wordOfPair_toSL2 (M : ℕ) {l k : Fin 3} (hne : l ≠ k) :
    Step.listToSL2 M (wordOfPair l k) = SL2.mul (SL2.inv (gen M l)) (gen M k) := by
  fin_cases l <;> fin_cases k <;> try exact absurd rfl hne
  all_goals
    apply SL2.ext <;> simp [wordOfPair, Step.listToSL2, Step.toSL2, gen, SL2.one, SL2.mul, SL2.inv]

private def modOf (g : ℕ) : ℕ := 3 ^ (max g 4) + 2

private lemma modOf_ge5 (g : ℕ) : 5 ≤ modOf g := by
  unfold modOf
  have : 3 ^ 4 ≤ 3 ^ max g 4 := Nat.pow_le_pow_right (by norm_num) (le_max_right g 4)
  omega

private instance instNeZeroModOf (g : ℕ) : NeZero (modOf g) :=
  ⟨by have := modOf_ge5 g; omega⟩

/-- The explicit finite 3-regular bipartite graph `H_g` of girth ≥ `g`. -/
private def HGraph (g : ℕ) : SimpleGraph (SL2 (modOf g) × Bool) where
  Adj u v :=
    (u.2 = false ∧ v.2 = true ∧ ∃ k : Fin 3, v.1 = SL2.mul (gen (modOf g) k) u.1) ∨
    (u.2 = true ∧ v.2 = false ∧ ∃ k : Fin 3, u.1 = SL2.mul (gen (modOf g) k) v.1)
  symm := ⟨by
    rintro ⟨X, bx⟩ ⟨Y, by_⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩⟩
  loopless := ⟨by
    rintro ⟨X, b⟩ (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> rw [h1] at h2 <;> cases h2⟩

private lemma HGraph_bipartite (g : ℕ) :
    ∀ u v, (HGraph g).Adj u v → u.2 ≠ v.2 := by
  rintro u v (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> rw [h1, h2] <;> decide

private lemma HGraph_regular (g : ℕ) :
    ∀ u : SL2 (modOf g) × Bool, Nat.card {v // (HGraph g).Adj u v} = 3 := by
  classical
  rintro ⟨X, b⟩
  cases b
  · let e : Fin 3 ≃ {v // (HGraph g).Adj (X, false) v} :=
      { toFun := fun k => ⟨(SL2.mul (gen (modOf g) k) X, true), Or.inl ⟨rfl, rfl, k, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ =>
          Classical.choose (hv.resolve_right (by rintro ⟨h, _⟩; cases h)).2.2
        left_inv := fun k => by
          have hk := Classical.choose_spec
            ((Or.inl ⟨rfl, rfl, k, rfl⟩ : (HGraph g).Adj (X, false) (SL2.mul (gen (modOf g) k) X, true)).resolve_right
              (by rintro ⟨h, _⟩; cases h)).2.2
          exact gen_inj (modOf_ge5 g) (SL2.mul_right_cancel hk.symm)
        right_inv := fun ⟨⟨Y, by_⟩, hv⟩ => by
          have h1 := hv.resolve_right (by rintro ⟨h, _⟩; cases h)
          have hby : by_ = true := h1.2.1
          have hk := Classical.choose_spec h1.2.2
          exact Subtype.ext (Prod.ext hk.symm hby.symm) }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  · let e : Fin 3 ≃ {v // (HGraph g).Adj (X, true) v} :=
      { toFun := fun k =>
          ⟨(SL2.mul (SL2.inv (gen (modOf g) k)) X, false),
            Or.inr ⟨rfl, rfl, k, (SL2.mul_inv_cancel_left (gen (modOf g) k) X).symm⟩⟩
        invFun := fun ⟨v, hv⟩ =>
          Classical.choose (hv.resolve_left (by rintro ⟨h, _⟩; cases h)).2.2
        left_inv := fun k => by
          have hinv := Classical.choose_spec
            ((Or.inr ⟨rfl, rfl, k, (SL2.mul_inv_cancel_left (gen (modOf g) k) X).symm⟩ :
              (HGraph g).Adj (X, true) (SL2.mul (SL2.inv (gen (modOf g) k)) X, false)).resolve_left
              (by rintro ⟨h, _⟩; cases h)).2.2
          have h2 := SL2.mul_inv_cancel_left (gen (modOf g) k) X
          exact gen_inj (modOf_ge5 g) (SL2.mul_right_cancel (hinv.symm.trans h2.symm))
        right_inv := fun ⟨⟨Y, by_⟩, hv⟩ => by
          have h1 := hv.resolve_left (by rintro ⟨h, _⟩; cases h)
          have hby : by_ = false := h1.2.1
          have hk := Classical.choose_spec h1.2.2
          apply Subtype.ext
          apply Prod.ext
          · dsimp only
            have := congrArg (fun Z => SL2.mul (SL2.inv (gen (modOf g) (Classical.choose h1.2.2))) Z) hk
            simpa [SL2.inv_mul_cancel_left] using this
          · exact hby.symm }
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma isChain_append_of_join {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R)
    (hj : ∀ a b, l1.getLast? = some a → l2.head? = some b → R a b) :
    (l1 ++ l2).IsChain R := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp
      | cons y ys =>
        rw [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨hj x y rfl rfl, h2⟩
    | cons x2 xs' =>
      rw [List.isChain_cons_cons] at h1
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro a b ha hb
      exact hj a b (by simpa using ha) hb

/-- Extract a reduced `List Step` from any trail in `HGraph g` between two `false` vertices. -/
private lemma HGraph_trail_word (g : ℕ) :
    ∀ (len : ℕ) {X Y : SL2 (modOf g)} (w : (HGraph g).Walk (X, false) (Y, false)),
      w.length ≤ len → w.IsTrail → ¬ w.Nil →
      ∃ (ws : List Step) (kFirst : Fin 3),
        ws ≠ [] ∧ ws.length ≤ w.length ∧
        ws.IsChain (fun a b => a ≠ b.inv) ∧
        (∀ l0 k0, l0 ≠ k0 → kFirst ≠ l0 →
          ∀ a b, ws.getLast? = some a → (wordOfPair l0 k0).head? = some b → a ≠ b.inv) ∧
        (∃ Z, (HGraph g).Adj (X, false) (Z, true) ∧ Z = SL2.mul (gen (modOf g) kFirst) X ∧
          s((X, false), (Z, true)) ∈ w.edges) ∧
        SL2.mul (Step.listToSL2 (modOf g) ws) X = Y := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro X Y w hlen htr hnnil
    cases w with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hnnil
    | @cons _ v _ huv q =>
      rcases v with ⟨Z, bz⟩
      have hbz : bz = true := by
        have := HGraph_bipartite g _ _ huv
        cases bz <;> simp_all
      subst hbz
      have hk_ex : ∃ k : Fin 3, Z = SL2.mul (gen (modOf g) k) X :=
        (huv.resolve_right (by rintro ⟨h, _⟩; cases h)).2.2
      obtain ⟨k, hkZ⟩ := hk_ex
      cases q with
      | @cons _ w' _ hvw rest =>
        rcases w' with ⟨X', bx'⟩
        have hbx' : bx' = false := by
          have := HGraph_bipartite g _ _ hvw
          cases bx' <;> simp_all
        subst hbx'
        have hl_ex : ∃ l : Fin 3, Z = SL2.mul (gen (modOf g) l) X' :=
          (hvw.resolve_left (by rintro ⟨h, _⟩; cases h)).2.2
        obtain ⟨l, hlZ⟩ := hl_ex
        have hnodup : (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw rest)).edges.Nodup :=
          htr.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        have hlk : l ≠ k := by
          intro heq
          subst heq
          have hXX' : X = X' := by
            have h1 := hkZ.symm.trans hlZ
            have := congrArg (fun M => SL2.mul (SL2.inv (gen (modOf g) l)) M) h1
            simpa [SL2.inv_mul_cancel_left] using this
          subst hXX'
          exact hnodup.1 (by rw [Sym2.eq_swap]; exact List.mem_cons_self)
        have hX'_eq : SL2.mul (Step.listToSL2 (modOf g) (wordOfPair l k)) X = X' := by
          rw [wordOfPair_toSL2 (modOf g) hlk, SL2.mul_assoc, ← hkZ, hlZ, ← SL2.mul_assoc,
              SL2.inv_mul_cancel, SL2.one_mul]
        have hfirst_edge :
            ∃ Z0, (HGraph g).Adj (X, false) (Z0, true) ∧ Z0 = SL2.mul (gen (modOf g) k) X ∧
              s((X, false), (Z0, true)) ∈
                (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw rest)).edges :=
          ⟨Z, huv, hkZ, by simp⟩
        cases rest with
        | nil =>
          refine ⟨wordOfPair l k, k, wordOfPair_ne_nil hlk, ?_, wordOfPair_chain hlk, ?_,
            hfirst_edge, hX'_eq⟩
          · have := wordOfPair_len (l := l) (k := k)
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
            omega
          · intro l0 k0 h0 hj
            exact wordOfPair_join hlk h0 hj
        | @cons _ v2 _ hwv2 rest2 =>
          let rest' := SimpleGraph.Walk.cons hwv2 rest2
          have hrest_tr : rest'.IsTrail := ⟨hnodup.2.2⟩
          have hrest_len : rest'.length < len := by
            simp only [SimpleGraph.Walk.length_cons] at hlen
            dsimp [rest']
            omega
          obtain ⟨ws_r, k_r, hne_r, hlen_r, hch_r, hjoin_r, ⟨Zr, _, hZr_eq, hZr_mem⟩, hmul_r⟩ :=
            ih rest'.length hrest_len (SimpleGraph.Walk.cons hwv2 rest2) le_rfl hrest_tr
              (by intro h; cases h)
          have hkr_ne_l : k_r ≠ l := by
            intro heq
            subst heq
            have hZZr : Zr = Z := hZr_eq.trans hlZ.symm
            subst hZZr
            exact hnodup.2.1 (by rw [Sym2.eq_swap]; exact hZr_mem)
          refine ⟨ws_r ++ wordOfPair l k, k, ?_, ?_, ?_, ?_, hfirst_edge, ?_⟩
          · intro hemp; exact hne_r (List.append_eq_nil_iff.mp hemp).1
          · rw [List.length_append]
            have := wordOfPair_len (l := l) (k := k)
            dsimp [rest'] at hlen_r
            simp only [SimpleGraph.Walk.length_cons] at hlen_r ⊢
            omega
          · exact isChain_append_of_join hch_r (wordOfPair_chain hlk) (hjoin_r l k hlk hkr_ne_l)
          · intro l0 k0 h0 hj a b ha hb
            rw [List.getLast?_append_of_ne_nil _ (wordOfPair_ne_nil hlk)] at ha
            exact wordOfPair_join hlk h0 hj a b ha hb
          · rw [Step.listToSL2_append, SL2.mul_assoc, hX'_eq, hmul_r]

private lemma HGraph_girth (g : ℕ) :
    ∀ (v : SL2 (modOf g) × Bool) (c : (HGraph g).Walk v v), c.IsCycle → g ≤ c.length := by
  classical
  intro v c hc
  -- Rotate cycle so it starts at a `false` vertex
  have hex_false : ∃ (X : SL2 (modOf g)) (c' : (HGraph g).Walk (X, false) (X, false)),
      c'.IsCycle ∧ c'.length = c.length := by
    rcases v with ⟨X, b⟩
    cases b
    · exact ⟨X, c, hc, rfl⟩
    · cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ u _ huv q =>
        rcases u with ⟨Y, by_⟩
        have hby : by_ = false := by
          have := HGraph_bipartite g _ _ huv
          cases by_ <;> simp_all
        subst hby
        have hu_mem : (Y, false) ∈ (SimpleGraph.Walk.cons huv q).support := by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ q.start_mem_support
        exact ⟨Y, (SimpleGraph.Walk.cons huv q).rotate (Y, false) hu_mem,
          hc.rotate hu_mem, SimpleGraph.Walk.length_rotate _ (Y, false) hu_mem⟩
  obtain ⟨X, c', hc', hclen⟩ := hex_false
  rw [← hclen]
  by_contra hlt
  push Not at hlt
  have hnnil : ¬ c'.Nil := by intro h; cases h; exact hc'.ne_nil rfl
  obtain ⟨ws, _, hws_ne, hws_len, hws_ch, _, _, hmul⟩ :=
    HGraph_trail_word g c'.length c' le_rfl hc'.isTrail hnnil
  have hws_one : Step.listToSL2 (modOf g) ws = SL2.one (modOf g) := by
    apply SL2.mul_right_cancel (Z := X)
    rw [SL2.one_mul, hmul]
  have hM_ge : 3 ^ ws.length + 2 ≤ modOf g := by
    unfold modOf
    have hpow : 3 ^ ws.length ≤ 3 ^ max g 4 :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (le_trans hws_len (le_of_lt hlt)) (le_max_left g 4))
    omega
  exact Step.listToSL2_ne_one ws hws_ne hws_ch (modOf g) hM_ge hws_one

/-! ## Part B: 2-terminal cubic bipartite gadget `HMinus g` and series-attached graph `J0 i` -/

private abbrev VH (g : ℕ) := SL2 (modOf g) × Bool

private def x₀ (g : ℕ) : VH g := (SL2.one (modOf g), false)
private def y₀ (g : ℕ) : VH g := (SL2.one (modOf g), true)

private lemma x₀_ne_y₀ (g : ℕ) : x₀ g ≠ y₀ g := by
  intro h; have := congrArg Prod.snd h; simp [x₀, y₀] at this

private lemma HGraph_adj_x₀_y₀ (g : ℕ) : (HGraph g).Adj (x₀ g) (y₀ g) :=
  Or.inl ⟨rfl, rfl, ⟨0, by decide⟩, by simp [x₀, y₀, gen, SL2.one_mul]⟩

/-- `HGraph g` with the single edge `s(x₀ g, y₀ g)` deleted. -/
private def HMinus (g : ℕ) : SimpleGraph (VH g) where
  Adj u v := (HGraph g).Adj u v ∧ s(u, v) ≠ s(x₀ g, y₀ g)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => (HGraph g).loopless.irrefl _ h.1⟩

private lemma HMinus_le_HGraph (g : ℕ) : HMinus g ≤ HGraph g :=
  fun _ _ h => h.1

private lemma HMinus_bipartite (g : ℕ) : ∀ u v, (HMinus g).Adj u v → u.2 ≠ v.2 :=
  fun u v h => HGraph_bipartite g u v h.1

private lemma HMinus_deg_x₀ (g : ℕ) : Nat.card {v // (HMinus g).Adj (x₀ g) v} = 2 := by
  classical
  let e : Fin 2 ≃ {v // (HMinus g).Adj (x₀ g) v} :=
    { toFun := fun k =>
        ⟨(SL2.mul (gen (modOf g) k.succ) (SL2.one (modOf g)), true),
          ⟨Or.inl ⟨rfl, rfl, k.succ, rfl⟩, by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hgen : gen (modOf g) k.succ = gen (modOf g) 0 := by
                have := congrArg Prod.fst h2
                simpa [y₀, SL2.mul_one, gen] using this
              exact Fin.succ_ne_zero k (gen_inj (modOf_ge5 g) hgen)
            · exact x₀_ne_y₀ g h1⟩⟩
      invFun := fun ⟨v, hv⟩ =>
        let h1 := hv.1.resolve_right (by rintro ⟨h, _⟩; cases h)
        let k := Classical.choose h1.2.2
        have hk0 : k ≠ 0 := by
          intro heq
          have hk : v.1 = SL2.mul (gen (modOf g) k) (x₀ g).1 := Classical.choose_spec h1.2.2
          rw [heq] at hk
          have hv_eq : v = y₀ g := Prod.ext (by simpa [x₀, y₀, gen, SL2.one_mul] using hk) h1.2.1
          exact hv.2 (by rw [hv_eq])
        k.pred hk0
      left_inv := fun k => by
        have h1 : (HGraph g).Adj (x₀ g) (SL2.mul (gen (modOf g) k.succ) (SL2.one (modOf g)), true) :=
          Or.inl ⟨rfl, rfl, k.succ, rfl⟩
        have hk := Classical.choose_spec (h1.resolve_right (by rintro ⟨h, _⟩; cases h)).2.2
        have heq : Classical.choose (h1.resolve_right (by rintro ⟨h, _⟩; cases h)).2.2 = k.succ :=
          gen_inj (modOf_ge5 g) (SL2.mul_right_cancel hk.symm)
        ext
        simp [heq]
      right_inv := fun ⟨⟨Y, by_⟩, hv⟩ => by
        have h1 := hv.1.resolve_right (by rintro ⟨h, _⟩; cases h)
        have hby : by_ = true := h1.2.1
        have hk := Classical.choose_spec h1.2.2
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          rw [Fin.succ_pred]
          exact hk.symm
        · exact hby.symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma HMinus_deg_y₀ (g : ℕ) : Nat.card {v // (HMinus g).Adj (y₀ g) v} = 2 := by
  classical
  let e : Fin 2 ≃ {v // (HMinus g).Adj (y₀ g) v} :=
    { toFun := fun k =>
        ⟨(SL2.mul (SL2.inv (gen (modOf g) k.succ)) (SL2.one (modOf g)), false),
          ⟨Or.inr ⟨rfl, rfl, k.succ, (SL2.mul_inv_cancel_left (gen (modOf g) k.succ) (SL2.one (modOf g))).symm⟩, by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (x₀_ne_y₀ g).symm h1
            · have hinv : SL2.inv (gen (modOf g) k.succ) = SL2.one (modOf g) := by
                have := congrArg Prod.fst h2
                simpa [x₀, SL2.mul_one] using this
              have hgen : gen (modOf g) k.succ = gen (modOf g) 0 := by
                have := congrArg (fun Z => SL2.mul (gen (modOf g) k.succ) Z) hinv
                simpa [SL2.mul_inv_cancel, SL2.mul_one, gen] using this.symm
              exact Fin.succ_ne_zero k (gen_inj (modOf_ge5 g) hgen)⟩⟩
      invFun := fun ⟨v, hv⟩ =>
        let h1 := hv.1.resolve_left (by rintro ⟨h, _⟩; cases h)
        let k := Classical.choose h1.2.2
        have hk0 : k ≠ 0 := by
          intro heq
          have hk : (y₀ g).1 = SL2.mul (gen (modOf g) k) v.1 := Classical.choose_spec h1.2.2
          rw [heq] at hk
          have hv_eq : v = x₀ g := Prod.ext (by simpa [x₀, y₀, gen, SL2.one_mul] using hk.symm) h1.2.1
          exact hv.2 (by rw [hv_eq, Sym2.eq_swap])
        k.pred hk0
      left_inv := fun k => by
        have h1 : (HGraph g).Adj (y₀ g)
            (SL2.mul (SL2.inv (gen (modOf g) k.succ)) (SL2.one (modOf g)), false) :=
          Or.inr ⟨rfl, rfl, k.succ, (SL2.mul_inv_cancel_left (gen (modOf g) k.succ) (SL2.one (modOf g))).symm⟩
        have hk := Classical.choose_spec (h1.resolve_left (by rintro ⟨h, _⟩; cases h)).2.2
        have h2 := SL2.mul_inv_cancel_left (gen (modOf g) k.succ) (SL2.one (modOf g))
        have heq : Classical.choose (h1.resolve_left (by rintro ⟨h, _⟩; cases h)).2.2 = k.succ :=
          gen_inj (modOf_ge5 g) (SL2.mul_right_cancel (hk.symm.trans h2.symm))
        ext
        simp [heq]
      right_inv := fun ⟨⟨Y, by_⟩, hv⟩ => by
        have h1 := hv.1.resolve_left (by rintro ⟨h, _⟩; cases h)
        have hby : by_ = false := h1.2.1
        have hk := Classical.choose_spec h1.2.2
        apply Subtype.ext
        apply Prod.ext
        · dsimp only
          rw [Fin.succ_pred]
          have := congrArg (fun Z => SL2.mul (SL2.inv (gen (modOf g) (Classical.choose h1.2.2))) Z) hk
          simpa [y₀, SL2.inv_mul_cancel_left] using this
        · exact hby.symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma HMinus_deg_other (g : ℕ) {u : VH g} (hx : u ≠ x₀ g) (hy : u ≠ y₀ g) :
    Nat.card {v // (HMinus g).Adj u v} = 3 := by
  have heq : {v // (HMinus g).Adj u v} ≃ {v // (HGraph g).Adj u v} :=
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv.1⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, hv, by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx h1
        · exact hy h1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr heq, HGraph_regular g u]

/-- Every simple path between `x₀ g` and `y₀ g` in `HMinus g` has length ≥ `g - 1`. -/
private lemma HMinus_path_ge (g : ℕ) {a b : VH g}
    (hab : (a = x₀ g ∧ b = y₀ g) ∨ (a = y₀ g ∧ b = x₀ g))
    (p : (HMinus g).Walk a b) (hp : p.IsPath) : g ≤ p.length + 1 := by
  have hnotmem : ∀ {u v : VH g} (q : (HMinus g).Walk u v),
      s(x₀ g, y₀ g) ∉ (q.mapLe (HMinus_le_HGraph g)).edges := by
    intro u v q
    induction q with
    | nil => simp
    | @cons x y z hxy rest ih =>
      simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons,
        List.mem_cons, not_or]
      exact ⟨Ne.symm hxy.2, ih⟩
  have hhadj : (HGraph g).Adj b a := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (HGraph_adj_x₀_y₀ g).symm
    · exact HGraph_adj_x₀_y₀ g
  have hba_eq : s(b, a) = s(x₀ g, y₀ g) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Sym2.eq_swap
    · rfl
  let p' : (HGraph g).Walk a b := p.mapLe (HMinus_le_HGraph g)
  have hp'_path : p'.IsPath := SimpleGraph.Walk.IsPath.mapLe (HMinus_le_HGraph g) hp
  have hba_not : s(b, a) ∉ p'.edges := by rw [hba_eq]; exact hnotmem p
  let c : (HGraph g).Walk b b := SimpleGraph.Walk.cons hhadj p'
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by intro h; dsimp [c] at h; cases h⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hba_not, hp'_path.isTrail.edges_nodup⟩
    · simpa [c] using hp'_path.support_nodup
  have hg := HGraph_girth g b c hc_cyc
  simpa [c, p'] using hg

section Construction

variable {m : ℕ} (W : SimpleGraph (Fin m)) (b : Fin m → Bool) (g : ℕ)

private abbrev Ports (W : SimpleGraph (Fin m)) :=
  Σ v : Fin m, Fin (3 - Nat.card {u // W.Adj v u})

private abbrev VJ (W : SimpleGraph (Fin m)) (g i : ℕ) :=
  (Fin m × Bool) ⊕ (Ports W × Fin (i + 1) × VH g)

private def leftEnd (i : ℕ) (p : Ports W) (j : Fin (i + 2)) : VJ W g i :=
  if h : j.1 = 0 then Sum.inl (p.1, false)
  else Sum.inr (p, ⟨j.1 - 1, by omega⟩, y₀ g)

private def rightEnd (i : ℕ) (p : Ports W) (j : Fin (i + 2)) : VJ W g i :=
  if h : j.1 < i + 1 then Sum.inr (p, ⟨j.1, h⟩, x₀ g)
  else Sum.inl (p.1, true)

private lemma leftEnd_ne_rightEnd (i : ℕ) (p1 p2 : Ports W) (j1 j2 : Fin (i + 2)) :
    leftEnd W g i p1 j1 ≠ rightEnd W g i p2 j2 := by
  unfold leftEnd rightEnd
  split_ifs <;> intro h
  · simp at h
  · simp at h
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact (x₀_ne_y₀ g).symm h.2.2
  · simp at h

private lemma bridge_pair_inj (i : ℕ) {p1 p2 : Ports W} {j1 j2 : Fin (i + 2)}
    (hl : leftEnd W g i p1 j1 = leftEnd W g i p2 j2)
    (hr : rightEnd W g i p1 j1 = rightEnd W g i p2 j2) : p1 = p2 ∧ j1 = j2 := by
  unfold leftEnd at hl
  unfold rightEnd at hr
  by_cases h1 : j1.1 = 0 <;> by_cases h2 : j2.1 = 0
  · have h1' : j1.1 < i + 1 := by omega
    have h2' : j2.1 < i + 1 := by omega
    simp only [h1', h2', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hr
    exact ⟨hr.1, Fin.ext (by omega)⟩
  · simp only [h1, h2, ↓reduceDIte] at hl; simp at hl
  · simp only [h1, h2, ↓reduceDIte] at hl; simp at hl
  · by_cases h3 : j1.1 < i + 1 <;> by_cases h4 : j2.1 < i + 1
    · simp only [h3, h4, ↓reduceDIte] at hr
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hr
      exact ⟨hr.1, Fin.ext hr.2.1⟩
    · simp only [h3, h4, ↓reduceDIte] at hr; simp at hr
    · simp only [h3, h4, ↓reduceDIte] at hr; simp at hr
    · simp only [h1, h2, ↓reduceDIte] at hl
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hl
      exact ⟨hl.1, Fin.ext (by omega)⟩

private def bridgeEdge (i : ℕ) (p : Ports W) (j : Fin (i + 2)) : Sym2 (VJ W g i) :=
  s(leftEnd W g i p j, rightEnd W g i p j)

private lemma bridgeEdge_inj (i : ℕ) :
    Function.Injective (fun x : Ports W × Fin (i + 2) => bridgeEdge W g i x.1 x.2) := by
  rintro ⟨p1, j1⟩ ⟨p2, j2⟩ h
  simp only [bridgeEdge, Sym2.eq_iff] at h
  rcases h with ⟨hl, hr⟩ | ⟨h1, _⟩
  · obtain ⟨rfl, rfl⟩ := bridge_pair_inj W g i hl hr
    rfl
  · exact absurd h1 (leftEnd_ne_rightEnd W g i p1 p2 j1 j2)

private def J0 (i : ℕ) : SimpleGraph (VJ W g i) where
  Adj u v :=
    (∃ x y b0, u = Sum.inl (x, b0) ∧ v = Sum.inl (y, b0) ∧ W.Adj x y) ∨
    (∃ p k x y, u = Sum.inr (p, k, x) ∧ v = Sum.inr (p, k, y) ∧ (HMinus g).Adj x y) ∨
    (∃ p j, (u = leftEnd W g i p j ∧ v = rightEnd W g i p j) ∨
            (u = rightEnd W g i p j ∧ v = leftEnd W g i p j))
  symm := ⟨by
    rintro u v (⟨x, y, b0, rfl, rfl, h⟩ | ⟨p, k, x, y, rfl, rfl, h⟩ | ⟨p, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨y, x, b0, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inl ⟨p, k, y, x, rfl, rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨p, j, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨p, j, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨by
    rintro u (⟨x, y, b0, h1, h2, h⟩ | ⟨p, k, x, y, h1, h2, h⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · rw [h1] at h2; simp only [Sum.inl.injEq, Prod.mk.injEq] at h2
      exact W.loopless.irrefl _ (h2.1 ▸ h)
    · rw [h1] at h2; simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
      exact (HMinus g).loopless.irrefl _ (h2.2.2 ▸ h)
    · exact leftEnd_ne_rightEnd W g i p p j j (h1.symm.trans h2)
    · exact leftEnd_ne_rightEnd W g i p p j j (h2.symm.trans h1)⟩

private def colJ (i : ℕ) : VJ W g i → Bool
  | Sum.inl (v, false) => b v
  | Sum.inl (v, true) => !b v
  | Sum.inr (p, _, z) => xor (!b p.1) z.2

private lemma colJ_leftEnd (i : ℕ) (p : Ports W) (j : Fin (i + 2)) :
    colJ W b g i (leftEnd W g i p j) = b p.1 := by
  unfold leftEnd
  split_ifs
  · rfl
  · simp [colJ, y₀]

private lemma colJ_rightEnd (i : ℕ) (p : Ports W) (j : Fin (i + 2)) :
    colJ W b g i (rightEnd W g i p j) = !b p.1 := by
  unfold rightEnd
  split_ifs
  · simp [colJ, x₀]
  · rfl

private lemma J0_bipartite (hb : ∀ u v, W.Adj u v → b u ≠ b v) (i : ℕ) :
    ∀ u v, (J0 W g i).Adj u v → colJ W b g i u ≠ colJ W b g i v := by
  rintro u v (⟨x, y, b0, rfl, rfl, h⟩ | ⟨p, k, x, y, rfl, rfl, h⟩ | ⟨p, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · cases b0
    · exact hb x y h
    · simp only [colJ, ne_eq, Bool.not_inj_iff]; exact hb x y h
  · rcases x with ⟨_, bx⟩; rcases y with ⟨_, by_⟩
    simp only [colJ]
    have hxy := HMinus_bipartite g _ _ h
    cases b p.1 <;> cases bx <;> cases by_ <;> simp_all
  · rw [colJ_leftEnd, colJ_rightEnd]; cases b p.1 <;> decide
  · rw [colJ_rightEnd, colJ_leftEnd]; cases b p.1 <;> decide

private lemma J0_regular (hd : ∀ v, Nat.card {u // W.Adj v u} ≤ 3) (i : ℕ) :
    ∀ u : VJ W g i, Nat.card {v // (J0 W g i).Adj u v} = 3 := by
  classical
  rintro (⟨v, b0⟩ | ⟨p, k, x⟩)
  · cases b0
    · let e : {w // W.Adj v w} ⊕ Fin (3 - Nat.card {w // W.Adj v w}) ≃
          {z // (J0 W g i).Adj (Sum.inl (v, false)) z} :=
        { toFun := fun
            | Sum.inl ⟨w, hw⟩ => ⟨Sum.inl (w, false), Or.inl ⟨v, w, false, rfl, rfl, hw⟩⟩
            | Sum.inr r =>
                ⟨Sum.inr (⟨v, r⟩, ⟨0, Nat.succ_pos i⟩, x₀ g),
                  Or.inr (Or.inr ⟨⟨v, r⟩, ⟨0, Nat.succ_pos (i + 1)⟩,
                    Or.inl ⟨by simp [leftEnd], by simp [rightEnd]⟩⟩)⟩
          invFun := fun ⟨z, hz⟩ =>
            match z, hz with
            | Sum.inl (w, false), hz =>
                Sum.inl ⟨w, by
                  rcases hz with ⟨x, y, b1, h1, h2, h⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · cases h1; cases h2; exact h
                  · cases h1
                  · unfold rightEnd at h2; split_ifs at h2 <;> cases h2
                  · unfold rightEnd at h1; split_ifs at h1 <;> cases h1⟩
            | Sum.inl (_, true), hz =>
                False.elim (by
                  rcases hz with ⟨_, _, _, h1, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · cases h1; cases h2
                  · cases h1
                  · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
                  · simp only [rightEnd] at h1; split_ifs at h1 <;> simp at h1)
            | Sum.inr (p, _, _), hz =>
                Sum.inr (by
                  have hv : p.1 = v := by
                    rcases hz with ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p', j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                    · cases h2
                    · cases h1
                    · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2
                      exact h2.1 ▸ h1.symm
                    · simp only [rightEnd] at h1; split_ifs at h1 <;> simp at h1
                  exact hv ▸ p.2)
          left_inv := by
            rintro (⟨w, hw⟩ | r) <;> rfl
          right_inv := by
            rintro ⟨z, hz⟩
            rcases z with ⟨w, bw⟩ | ⟨p, k, x⟩
            · cases bw
              · rfl
              · exfalso
                rcases hz with ⟨_, _, _, h1, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                · cases h1; cases h2
                · cases h1
                · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
                · simp only [rightEnd] at h1; split_ifs at h1 <;> simp at h1
            · rcases hz with ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p', j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
              · cases h2
              · cases h1
              · unfold leftEnd at h1; unfold rightEnd at h2
                by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 < i + 1
                · simp only [hj0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at h1 h2
                  rcases h2 with ⟨rfl, rfl, rfl⟩
                  rcases p with ⟨vp, rp⟩
                  dsimp at h1
                  rcases h1 with ⟨rfl, _⟩
                  apply Subtype.ext
                  simp
                · omega
                · simp only [hj0, ↓reduceDIte] at h1; simp at h1
                · simp only [hj0, ↓reduceDIte] at h1; simp at h1
              · simp only [rightEnd] at h1; split_ifs at h1 <;> simp at h1 }
      rw [Nat.card_congr e.symm, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
      have := hd v; omega
    · let e : {w // W.Adj v w} ⊕ Fin (3 - Nat.card {w // W.Adj v w}) ≃
          {z // (J0 W g i).Adj (Sum.inl (v, true)) z} :=
        { toFun := fun
            | Sum.inl ⟨w, hw⟩ => ⟨Sum.inl (w, true), Or.inl ⟨v, w, true, rfl, rfl, hw⟩⟩
            | Sum.inr r =>
                ⟨Sum.inr (⟨v, r⟩, ⟨i, Nat.lt_succ_self i⟩, y₀ g),
                  Or.inr (Or.inr ⟨⟨v, r⟩, ⟨i + 1, Nat.lt_succ_self (i + 1)⟩,
                    Or.inr ⟨by simp [rightEnd], by simp [leftEnd]⟩⟩)⟩
          invFun := fun ⟨z, hz⟩ =>
            match z, hz with
            | Sum.inl (w, true), hz =>
                Sum.inl ⟨w, by
                  rcases hz with ⟨x, y, b1, h1, h2, h⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                  · cases h1; cases h2; exact h
                  · cases h1
                  · simp only [leftEnd] at h1; split_ifs at h1 <;> simp at h1
                  · simp only [leftEnd] at h2; split_ifs at h2 <;> simp at h2⟩
            | Sum.inl (_, false), hz =>
                False.elim (by
                  rcases hz with ⟨_, _, _, h1, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                  · cases h1; cases h2
                  · cases h1
                  · simp only [leftEnd] at h1; split_ifs at h1 <;> simp at h1
                  · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2 <;> omega)
            | Sum.inr (p, _, _), hz =>
                Sum.inr (by
                  have hv : p.1 = v := by
                    rcases hz with ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p', j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                    · cases h2
                    · cases h1
                    · simp only [leftEnd] at h1; split_ifs at h1 <;> simp at h1
                    · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2
                      exact h2.1 ▸ h1.symm
                  exact hv ▸ p.2)
          left_inv := by
            rintro (⟨w, hw⟩ | r) <;> rfl
          right_inv := by
            rintro ⟨z, hz⟩
            rcases z with ⟨w, bw⟩ | ⟨p, k, x⟩
            · cases bw
              · exfalso
                rcases hz with ⟨_, _, _, h1, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · cases h1; cases h2
                · cases h1
                · simp only [leftEnd] at h1; split_ifs at h1 <;> simp at h1
                · simp only [leftEnd, rightEnd] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
              · rfl
            · rcases hz with ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p', j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
              · cases h2
              · cases h1
              · simp only [leftEnd] at h1; split_ifs at h1 <;> simp at h1
              · unfold rightEnd at h1; unfold leftEnd at h2
                by_cases hj1 : j.1 < i + 1 <;> by_cases hj0 : j.1 = 0
                · simp only [hj1, ↓reduceDIte] at h1; simp at h1
                · simp only [hj1, ↓reduceDIte] at h1; simp at h1
                · omega
                · simp only [hj1, hj0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h1 h2
                  rcases h2 with ⟨rfl, rfl, rfl⟩
                  rcases p with ⟨vp, rp⟩
                  dsimp at h1
                  rcases h1 with ⟨rfl, _⟩
                  have hji : j.1 - 1 = i := by omega
                  dsimp only
                  apply Subtype.ext
                  change (Sum.inr ((⟨v, rp⟩ : Ports W), (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)), y₀ g) : VJ W g i) =
                    Sum.inr ((⟨v, rp⟩ : Ports W), (⟨j.1 - 1, _⟩ : Fin (i + 1)), y₀ g)
                  congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hji.symm) rfl) }
      rw [Nat.card_congr e.symm, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
      have := hd v; omega
  · by_cases hx : x = x₀ g
    · subst hx
      let j0 : Fin (i + 2) := ⟨k.1, by omega⟩
      have hj0_right : rightEnd W g i p j0 = Sum.inr (p, k, x₀ g) := by
        simp [rightEnd, j0, k.2]
      let e : {y // (HMinus g).Adj (x₀ g) y} ⊕ Unit ≃
          {z // (J0 W g i).Adj (Sum.inr (p, k, x₀ g)) z} :=
        { toFun := fun
            | Sum.inl ⟨y, hy⟩ =>
                ⟨Sum.inr (p, k, y), Or.inr (Or.inl ⟨p, k, x₀ g, y, rfl, rfl, hy⟩)⟩
            | Sum.inr () =>
                ⟨leftEnd W g i p j0, Or.inr (Or.inr ⟨p, j0, Or.inr ⟨hj0_right.symm, rfl⟩⟩)⟩
          invFun := fun x =>
            match x.1 with
            | Sum.inr (p', k', y) =>
                if h : p' = p ∧ k' = k ∧ (HMinus g).Adj (x₀ g) y then Sum.inl ⟨y, h.2.2⟩
                else Sum.inr ()
            | Sum.inl _ => Sum.inr ()
          left_inv := by
            rintro (⟨y, hy⟩ | u)
            · simp [hy]
            · cases u
              dsimp only
              unfold leftEnd
              by_cases h0 : j0.1 = 0
              · simp [h0]
              · simp only [h0, ↓reduceDIte]
                rw [dif_neg]
                rintro ⟨_, hk, _⟩
                have hk' := congrArg Fin.val hk
                dsimp [j0] at h0 hk'; omega
          right_inv := by
            rintro ⟨z, hz⟩
            rcases z with ⟨w, bw⟩ | ⟨p', k', y⟩
            · dsimp only
              rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨p1, j1, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
              · cases h1
              · cases h2
              · unfold leftEnd at h1; by_cases h0 : j1.1 = 0
                · simp only [h0, ↓reduceDIte] at h1; simp at h1
                · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
                  exact absurd h1.2.2 (x₀_ne_y₀ g)
              · unfold rightEnd at h1; by_cases hj' : j1.1 < i + 1
                · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
                  rcases h1 with ⟨rfl, hk', _⟩
                  have hjj : j1 = j0 := Fin.ext hk'.symm
                  subst hjj
                  exact Subtype.ext h2.symm
                · simp only [hj', ↓reduceDIte] at h1; simp at h1
            · by_cases h : p' = p ∧ k' = k ∧ (HMinus g).Adj (x₀ g) y
              · rcases h with ⟨rfl, rfl, hy⟩
                simp [hy]
              · simp only [dif_neg h]
                rcases hz with ⟨_, _, _, h1, _⟩ | ⟨p1, k1, x1, y1, h1, h2, hadj⟩ | ⟨p1, j1, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · cases h1
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
                  rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩
                  exact absurd ⟨rfl, rfl, hadj⟩ h
                · unfold leftEnd at h1; by_cases h0 : j1.1 = 0
                  · simp only [h0, ↓reduceDIte] at h1; simp at h1
                  · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
                    exact absurd h1.2.2 (x₀_ne_y₀ g)
                · unfold rightEnd at h1; by_cases hj' : j1.1 < i + 1
                  · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
                    rcases h1 with ⟨rfl, hk', _⟩
                    have hjj : j1 = j0 := Fin.ext hk'.symm
                    subst hjj
                    exact Subtype.ext h2.symm
                  · simp only [hj', ↓reduceDIte] at h1; simp at h1 }
      rw [Nat.card_congr e.symm, Nat.card_sum, HMinus_deg_x₀ g, Nat.card_unique]
    · by_cases hy : x = y₀ g
      · subst hy
        let j1 : Fin (i + 2) := ⟨k.1 + 1, by omega⟩
        have hj1_left : leftEnd W g i p j1 = Sum.inr (p, k, y₀ g) := by
          simp [leftEnd, j1]
        let e : {y // (HMinus g).Adj (y₀ g) y} ⊕ Unit ≃
            {z // (J0 W g i).Adj (Sum.inr (p, k, y₀ g)) z} :=
          { toFun := fun
              | Sum.inl ⟨y, hy⟩ =>
                  ⟨Sum.inr (p, k, y), Or.inr (Or.inl ⟨p, k, y₀ g, y, rfl, rfl, hy⟩)⟩
              | Sum.inr () =>
                  ⟨rightEnd W g i p j1, Or.inr (Or.inr ⟨p, j1, Or.inl ⟨hj1_left.symm, rfl⟩⟩)⟩
            invFun := fun x =>
              match x.1 with
              | Sum.inr (p', k', y) =>
                  if h : p' = p ∧ k' = k ∧ (HMinus g).Adj (y₀ g) y then Sum.inl ⟨y, h.2.2⟩
                  else Sum.inr ()
              | Sum.inl _ => Sum.inr ()
            left_inv := by
              rintro (⟨y, hy⟩ | u)
              · simp [hy]
              · cases u
                dsimp only
                unfold rightEnd
                by_cases h1 : j1.1 < i + 1
                · simp only [h1, ↓reduceDIte]
                  rw [dif_neg]
                  rintro ⟨_, hk, _⟩
                  have hk' := congrArg Fin.val hk
                  dsimp [j1] at hk'; omega
                · simp [h1]
            right_inv := by
              rintro ⟨z, hz⟩
              rcases z with ⟨w, bw⟩ | ⟨p', k', y⟩
              · dsimp only
                rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨p1, j2, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                · cases h1
                · cases h2
                · unfold leftEnd at h1; by_cases h0 : j2.1 = 0
                  · simp only [h0, ↓reduceDIte] at h1; simp at h1
                  · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
                    rcases h1 with ⟨rfl, hk', _⟩
                    have hjj : j2 = j1 := Fin.ext (by dsimp [j1]; omega)
                    subst hjj
                    exact Subtype.ext h2.symm
                · unfold rightEnd at h1; by_cases hj' : j2.1 < i + 1
                  · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
                    exact absurd h1.2.2 (x₀_ne_y₀ g).symm
                  · simp only [hj', ↓reduceDIte] at h1; simp at h1
              · by_cases h : p' = p ∧ k' = k ∧ (HMinus g).Adj (y₀ g) y
                · rcases h with ⟨rfl, rfl, hy⟩
                  simp [hy]
                · simp only [dif_neg h]
                  rcases hz with ⟨_, _, _, h1, _⟩ | ⟨p1, k1, x1, y1, h1, h2, hadj⟩ | ⟨p1, j2, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · cases h1
                  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
                    rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩
                    exact absurd ⟨rfl, rfl, hadj⟩ h
                  · unfold leftEnd at h1; by_cases h0 : j2.1 = 0
                    · simp only [h0, ↓reduceDIte] at h1; simp at h1
                    · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
                      rcases h1 with ⟨rfl, hk', _⟩
                      have hjj : j2 = j1 := Fin.ext (by dsimp [j1]; omega)
                      subst hjj
                      exact Subtype.ext h2.symm
                  · unfold rightEnd at h1; by_cases hj' : j2.1 < i + 1
                    · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
                      exact absurd h1.2.2 (x₀_ne_y₀ g).symm
                    · simp only [hj', ↓reduceDIte] at h1; simp at h1 }
        rw [Nat.card_congr e.symm, Nat.card_sum, HMinus_deg_y₀ g, Nat.card_unique]
      · let e : {y // (HMinus g).Adj x y} ≃ {z // (J0 W g i).Adj (Sum.inr (p, k, x)) z} :=
          { toFun := fun ⟨y, hy⟩ =>
              ⟨Sum.inr (p, k, y), Or.inr (Or.inl ⟨p, k, x, y, rfl, rfl, hy⟩)⟩
            invFun := fun ⟨z, hz⟩ =>
              match z, hz with
              | Sum.inl _, hz =>
                  False.elim (by
                    rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨p', j', ⟨h1, _⟩ | ⟨h1, _⟩⟩
                    · cases h1
                    · cases h2
                    · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
                      · simp only [h0, ↓reduceDIte] at h1; simp at h1
                      · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact hy h1.2.2
                    · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
                      · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact hx h1.2.2
                      · simp only [hj', ↓reduceDIte] at h1; simp at h1)
              | Sum.inr (_, _, y), hz =>
                  ⟨y, by
                    rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, hadj⟩ | ⟨p', j', ⟨h1, _⟩ | ⟨h1, _⟩⟩
                    · cases h1
                    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
                      exact h1.2.2 ▸ h2.2.2 ▸ hadj
                    · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
                      · simp only [h0, ↓reduceDIte] at h1; simp at h1
                      · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact absurd h1.2.2 hy
                    · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
                      · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact absurd h1.2.2 hx
                      · simp only [hj', ↓reduceDIte] at h1; simp at h1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := by
              rintro ⟨z, hz⟩
              rcases z with _ | ⟨p', k', y⟩
              · exfalso
                rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨p', j', ⟨h1, _⟩ | ⟨h1, _⟩⟩
                · cases h1
                · cases h2
                · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
                  · simp only [h0, ↓reduceDIte] at h1; simp at h1
                  · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact hy h1.2.2
                · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
                  · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact hx h1.2.2
                  · simp only [hj', ↓reduceDIte] at h1; simp at h1
              · rcases hz with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, _⟩ | ⟨p', j', ⟨h1, _⟩ | ⟨h1, _⟩⟩
                · cases h1
                · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
                  rcases h1 with ⟨rfl, rfl, _⟩; rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
                · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
                  · simp only [h0, ↓reduceDIte] at h1; simp at h1
                  · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact absurd h1.2.2 hy
                · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
                  · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1; exact absurd h1.2.2 hx
                  · simp only [hj', ↓reduceDIte] at h1; simp at h1 }
        rw [Nat.card_congr e.symm, HMinus_deg_other g hx hy]

/-- Any path starting inside gadget `(p, k)` at `e_in ∈ {x₀, y₀}` that leaves `(p, k)` without
using the external bridge at `e_in` must traverse `(p, k)` to the opposite terminal `e_out`. -/
private lemma gadget_exit_path (i : ℕ) (p : Ports W) (k : Fin (i + 1))
    {e_in e_out : VH g} (hpair : (e_in = x₀ g ∧ e_out = y₀ g) ∨ (e_in = y₀ g ∧ e_out = x₀ g))
    {z : VH g} {w : VJ W g i} (q : (J0 W g i).Walk (Sum.inr (p, k, z)) w)
    (hw_out : ∀ z', w ≠ Sum.inr (p, k, z'))
    (hno_exit_in : ∀ u, s(Sum.inr (p, k, e_in), u) ∈ q.edges → ∃ y, u = Sum.inr (p, k, y)) :
    ∃ r : (HMinus g).Walk z e_out, r.IsPath ∧ r.length ≤ q.length := by
  generalize ha : (Sum.inr (p, k, z) : VJ W g i) = a at q
  revert hw_out hno_exit_in
  induction q generalizing z with
  | nil => intro hw_out _; exact absurd ha.symm (hw_out z)
  | @cons a b c hab rest ih =>
    intro hw_out hno_exit_in
    subst ha
    rcases b with ⟨v, bv⟩ | ⟨p', k', z'⟩
    · -- First step exits `(p, k)` directly from `z` to `Sum.inl (v, bv)`
      have hz_eq : z = e_out := by
        have hne_in : z ≠ e_in := by
          intro heq
          subst heq
          obtain ⟨y, hy⟩ := hno_exit_in (Sum.inl (v, bv)) (by simp)
          cases hy
        rcases hab with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨p1, j1, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · cases h1
        · cases h2
        · unfold leftEnd at h1; by_cases h0 : j1.1 = 0
          · simp only [h0, ↓reduceDIte] at h1; simp at h1
          · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1.2.2
            · exact absurd h1.2.2 hne_in
        · unfold rightEnd at h1; by_cases h0 : j1.1 < i + 1
          · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd h1.2.2 hne_in
            · exact h1.2.2
          · simp only [h0, ↓reduceDIte] at h1; simp at h1
      subst hz_eq
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Nat.zero_le _⟩
    · by_cases hpk : p' = p ∧ k' = k
      · rcases hpk with ⟨rfl, rfl⟩
        have hadj : (HMinus g).Adj z z' := by
          rcases hab with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, h⟩ | ⟨p1, j1, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · cases h1
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
            exact h1.2.2 ▸ h2.2.2 ▸ h
          · unfold leftEnd at h1; unfold rightEnd at h2
            by_cases h0 : j1.1 = 0 <;> by_cases h3 : j1.1 < i + 1
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
            · simp only [h0, h3, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1 h2
              omega
            · simp only [h3, ↓reduceDIte] at h2; simp at h2
          · unfold rightEnd at h1; unfold leftEnd at h2
            by_cases h3 : j1.1 < i + 1 <;> by_cases h0 : j1.1 = 0
            · simp only [h0, ↓reduceDIte] at h2; simp at h2
            · simp only [h0, h3, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1 h2
              omega
            · simp only [h3, ↓reduceDIte] at h1; simp at h1
            · simp only [h3, ↓reduceDIte] at h1; simp at h1
        obtain ⟨r, _, hr_len⟩ := ih rfl hw_out (fun u hu =>
          hno_exit_in u (List.mem_cons_of_mem _ hu))
        refine ⟨(SimpleGraph.Walk.cons hadj r).bypass, SimpleGraph.Walk.bypass_isPath _, ?_⟩
        have h1 := SimpleGraph.Walk.length_bypass_le_length (SimpleGraph.Walk.cons hadj r)
        simp only [SimpleGraph.Walk.length_cons] at h1 ⊢
        omega
      · -- First step exits `(p, k)` to a different gadget `(p', k')`
        have hz_eq : z = e_out := by
          have hne_in : z ≠ e_in := by
            intro heq
            subst heq
            obtain ⟨y, hy⟩ := hno_exit_in (Sum.inr (p', k', z')) (by simp)
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hy
            exact hpk ⟨hy.1, hy.2.1⟩
          rcases hab with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, _⟩ | ⟨p1, j1, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · cases h1
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
            exact absurd ⟨h2.1.trans h1.1.symm, h2.2.1.trans h1.2.1.symm⟩ hpk
          · unfold leftEnd at h1; by_cases h0 : j1.1 = 0
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
            · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1.2.2
              · exact absurd h1.2.2 hne_in
          · unfold rightEnd at h1; by_cases h0 : j1.1 < i + 1
            · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd h1.2.2 hne_in
              · exact h1.2.2
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
        subst hz_eq
        exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Nat.zero_le _⟩

private lemma tail_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

private lemma J0_girth (hg : ∀ v (p : W.Walk v v), p.IsCycle → g ≤ p.length) (i : ℕ) :
    ∀ v (c : (J0 W g i).Walk v v), c.IsCycle → g ≤ c.length := by
  classical
  intro v c hc
  by_cases hbr : ∃ (p : Ports W) (j : Fin (i + 2)), bridgeEdge W g i p j ∈ c.edges
  · -- Case 2: `c` uses some bridge edge `bridgeEdge W g i p j`
    obtain ⟨p, j, hmem⟩ := hbr
    have hex_end : ∃ (k : Fin (i + 1)) (e_in e_out : VH g) (u_out : VJ W g i),
        ((e_in = x₀ g ∧ e_out = y₀ g) ∨ (e_in = y₀ g ∧ e_out = x₀ g)) ∧
        (∀ z', u_out ≠ Sum.inr (p, k, z')) ∧
        s(u_out, Sum.inr (p, k, e_in)) ∈ c.edges ∧
        (∀ u, (J0 W g i).Adj (Sum.inr (p, k, e_in)) u → u ≠ u_out → ∃ y, u = Sum.inr (p, k, y)) := by
      by_cases hj : j.1 < i + 1
      · refine ⟨⟨j.1, hj⟩, x₀ g, y₀ g, leftEnd W g i p j, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro z' h
          unfold leftEnd at h; by_cases h0 : j.1 = 0
          · simp only [h0, ↓reduceDIte] at h; simp at h
          · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega
        · simpa [bridgeEdge, rightEnd, hj] using hmem
        · intro u hadj hne
          rcases hadj with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, _⟩ | ⟨p', j', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
          · cases h1
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, _⟩; exact ⟨_, h2⟩
          · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
            · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
              exact absurd h1.2.2 (x₀_ne_y₀ g)
          · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
            · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
              rcases h1 with ⟨rfl, hjj', _⟩
              have hjj : j' = j := Fin.ext hjj'.symm
              subst hjj
              exact absurd h2 hne
            · simp only [hj', ↓reduceDIte] at h1; simp at h1
      · have hj_eq : j.1 = i + 1 := by omega
        refine ⟨⟨i, Nat.lt_succ_self i⟩, y₀ g, x₀ g, rightEnd W g i p j, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro z' h
          unfold rightEnd at h; by_cases h1 : j.1 < i + 1
          · omega
          · simp only [h1, ↓reduceDIte] at h; simp at h
        · have hl : leftEnd W g i p j = Sum.inr (p, ⟨i, Nat.lt_succ_self i⟩, y₀ g) := by
            unfold leftEnd
            have hne0 : ¬ j.1 = 0 := by omega
            simp only [hne0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and, and_true]
            omega
          rw [bridgeEdge, hl, Sym2.eq_swap] at hmem
          exact hmem
        · intro u hadj hne
          rcases hadj with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2, _⟩ | ⟨p', j', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
          · cases h1
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, _⟩; exact ⟨_, h2⟩
          · unfold leftEnd at h1; by_cases h0 : j'.1 = 0
            · simp only [h0, ↓reduceDIte] at h1; simp at h1
            · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
              rcases h1 with ⟨rfl, hjj', _⟩
              have hjj : j' = j := Fin.ext (by omega)
              subst hjj
              exact absurd h2 hne
          · unfold rightEnd at h1; by_cases hj' : j'.1 < i + 1
            · simp only [hj', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h1
              exact absurd h1.2.2 (x₀_ne_y₀ g).symm
            · simp only [hj', ↓reduceDIte] at h1; simp at h1
    obtain ⟨k, e_in, e_out, u_out, hpair, hout, hedge_mem, honly⟩ := hex_end
    have hu_out_mem : u_out ∈ c.support := c.fst_mem_support_of_mem_edges hedge_mem
    let c1 := c.rotate u_out hu_out_mem
    have hc1 : c1.IsCycle := hc.rotate hu_out_mem
    have hc1_len : c1.length = c.length := c.length_rotate u_out hu_out_mem
    have hedge_c1 : s(u_out, Sum.inr (p, k, e_in)) ∈ c1.edges := by
      have hperm := SimpleGraph.Walk.rotate_edges c u_out hu_out_mem
      exact hperm.mem_iff.mpr hedge_mem
    have hex_orient : ∃ (hstep : (J0 W g i).Adj u_out (Sum.inr (p, k, e_in)))
        (q : (J0 W g i).Walk (Sum.inr (p, k, e_in)) u_out),
        (SimpleGraph.Walk.cons hstep q).IsCycle ∧ (SimpleGraph.Walk.cons hstep q).length = c.length := by
      cases hc1_eq : c1 with
      | nil => exact absurd hc1_eq hc1.ne_nil
      | @cons _ w1 _ h1 rest1 =>
        by_cases hw1 : w1 = Sum.inr (p, k, e_in)
        · subst hw1
          exact ⟨h1, rest1, hc1_eq ▸ hc1, by rw [← hc1_eq, hc1_len]⟩
        · have hmem_rest : s(u_out, Sum.inr (p, k, e_in)) ∈ rest1.edges := by
            rw [hc1_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge_c1
            refine hedge_c1.resolve_left ?_
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact hw1 h.symm
            · exact hout e_in h.symm
          have hc1_rev : c1.reverse.IsCycle := hc1.reverse
          cases hrev_eq : c1.reverse with
          | nil => exact absurd hrev_eq hc1_rev.ne_nil
          | @cons _ w2 _ h2 rest2 =>
            have hw2 : w2 = Sum.inr (p, k, e_in) := by
              have hnot_rest2 : s(u_out, Sum.inr (p, k, e_in)) ∉ rest2.edges := by
                intro hmem2
                have hlast : ∀ {a b : VJ W g i} (p0 : (J0 W g i).Walk a b)
                    (hn : p0.support.Nodup) (x : VJ W g i) (hxe : s(b, x) ∈ p0.edges),
                    ∃ _ : (J0 W g i).Adj b x, p0.reverse.edges.head? = some s(b, x) := by
                  intro a b p0
                  induction p0 with
                  | nil => intro _ _ h; simp at h
                  | @cons u1 u2 u3 hu12 r0 ihr =>
                    intro hn x hxe
                    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxe
                    rcases hxe with heq | hmem0
                    · cases r0 with
                      | nil =>
                        rw [Sym2.eq_iff] at heq
                        rcases heq with ⟨h3, _⟩ | ⟨_, rfl⟩
                        · exact absurd h3.symm ((J0 W g i).ne_of_adj hu12)
                        · exact ⟨hu12.symm, by simp⟩
                      | @cons _ u4 _ hu24 r1 =>
                        have hu3_in : u3 ∈ (SimpleGraph.Walk.cons hu24 r1).support :=
                          SimpleGraph.Walk.end_mem_support _
                        rw [Sym2.eq_iff] at heq
                        rcases heq with ⟨h3, _⟩ | ⟨h3, _⟩
                        · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
                          exact absurd (h3 ▸ hu3_in) hn.1
                        · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
                          have hu3_r1 : u3 ∈ r1.support := SimpleGraph.Walk.end_mem_support r1
                          exact absurd (h3 ▸ hu3_r1) hn.2.1
                    · have hn' : r0.support.Nodup := by
                        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
                        exact hn.2
                      obtain ⟨hbx, hhd⟩ := ihr hn' x hmem0
                      refine ⟨hbx, ?_⟩
                      rw [SimpleGraph.Walk.edges_reverse] at hhd ⊢
                      simp only [SimpleGraph.Walk.edges_cons, List.reverse_cons]
                      rw [List.head?_append_of_ne_nil]
                      · exact hhd
                      · intro hnil
                        rw [List.reverse_eq_nil_iff] at hnil
                        rw [hnil] at hmem0; simp at hmem0
                have hrest1_nodup : rest1.support.Nodup := by
                  have := hc1.support_nodup
                  rw [hc1_eq] at this
                  exact this
                obtain ⟨_, hhd⟩ := hlast rest1 hrest1_nodup (Sum.inr (p, k, e_in)) hmem_rest
                have hrev_hd : c1.reverse.edges.head? = some s(u_out, Sum.inr (p, k, e_in)) := by
                  rw [SimpleGraph.Walk.edges_reverse, hc1_eq, SimpleGraph.Walk.edges_cons,
                    List.reverse_cons, List.head?_append_of_ne_nil]
                  · simpa [SimpleGraph.Walk.edges_reverse] using hhd
                  · intro hnil
                    rw [List.reverse_eq_nil_iff] at hnil
                    rw [hnil] at hmem_rest; simp at hmem_rest
                rw [hrev_eq, SimpleGraph.Walk.edges_cons, List.head?_cons] at hrev_hd
                have hseq : s(u_out, w2) = s(u_out, Sum.inr (p, k, e_in)) := Option.some.inj hrev_hd
                have hnodup_e := hc1_rev.isTrail.edges_nodup
                rw [hrev_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup_e
                exact hnodup_e.1 (hseq ▸ hmem2)
              have hmem_rev : s(u_out, Sum.inr (p, k, e_in)) ∈ c1.reverse.edges := by
                rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
                exact hedge_c1
              rw [hrev_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_rev
              have hseq := hmem_rev.resolve_right hnot_rest2
              rw [Sym2.eq_iff] at hseq
              rcases hseq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h.symm
              · exact absurd h.symm (hout e_in)
            subst hw2
            exact ⟨h2, rest2, hrev_eq ▸ hc1_rev, by rw [← hrev_eq, SimpleGraph.Walk.length_reverse, hc1_len]⟩
    obtain ⟨hstep, q, hcyc_q, hlen_q⟩ := hex_orient
    have hno_exit : ∀ u, s(Sum.inr (p, k, e_in), u) ∈ q.edges → ∃ y, u = Sum.inr (p, k, y) := by
      intro u hu
      have hadj : (J0 W g i).Adj (Sum.inr (p, k, e_in)) u := q.adj_of_mem_edges hu
      have hne : u ≠ u_out := by
        intro heq
        subst heq
        have hnd := hcyc_q.isTrail.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by rwa [Sym2.eq_swap])
      exact honly u hadj hne
    obtain ⟨r, hr_path, hr_len⟩ := gadget_exit_path W g i p k hpair q hout hno_exit
    have hge := HMinus_path_ge g hpair r hr_path
    rw [← hlen_q, SimpleGraph.Walk.length_cons]
    omega
  · -- Case 1: `c` uses NO bridge edge, so it stays in a single copy of `W` or a single `HMinus g`
    push Not at hbr
    rcases v with ⟨v0, b0⟩ | ⟨p0, k0, x0⟩
    · have hlift : ∀ {u1 u2 : Fin m} (q : (J0 W g i).Walk (Sum.inl (u1, b0)) (Sum.inl (u2, b0))),
          (∀ p j, bridgeEdge W g i p j ∉ q.edges) →
          ∃ q' : W.Walk u1 u2, q'.length = q.length ∧
            q'.support.map (fun x => Sum.inl (x, b0)) = q.support ∧
            q'.edges.map (Sym2.map (fun x => Sum.inl (x, b0))) = q.edges := by
        intro u1 u2 q
        generalize ha : (Sum.inl (u1, b0) : VJ W g i) = a at q
        generalize hb' : (Sum.inl (u2, b0) : VJ W g i) = b' at q
        induction q generalizing u1 with
        | nil =>
          intro _
          rw [← ha] at hb'; cases hb'
          subst ha
          exact ⟨SimpleGraph.Walk.nil, rfl, by simp, by simp⟩
        | @cons a1 a2 a3 h12 rest ih =>
          intro hnob
          subst ha
          have ha2 : ∃ u', a2 = Sum.inl (u', b0) ∧ W.Adj u1 u' := by
            rcases h12 with ⟨x, y, b1, h1, h2, h⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · cases h1; exact ⟨y, h2, h⟩
            · cases h1
            · exfalso
              have hbr_eq : bridgeEdge W g i p j = s(Sum.inl (u1, b0), a2) := by rw [bridgeEdge, h1, h2]
              exact hnob p j (by rw [hbr_eq]; exact List.mem_cons_self)
            · exfalso
              have hbr_eq : bridgeEdge W g i p j = s(Sum.inl (u1, b0), a2) := by
                rw [bridgeEdge, ← h1, ← h2, Sym2.eq_swap]
              exact hnob p j (by rw [hbr_eq]; exact List.mem_cons_self)
          obtain ⟨u', rfl, hadj⟩ := ha2
          obtain ⟨q', hlen', hsup', hedg'⟩ := ih rfl hb' (fun p j hm => hnob p j (List.mem_cons_of_mem _ hm))
          refine ⟨SimpleGraph.Walk.cons hadj q', by simp [hlen'], by simp [hsup'], by simp [hedg']⟩
      obtain ⟨c', hlen', hsup', hedg'⟩ := hlift c hbr
      have hc' : c'.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hnd := hc.isTrail.edges_nodup
          rw [← hedg'] at hnd
          exact List.Nodup.of_map _ hnd
        · intro hnil
          rw [hnil] at hlen'
          have := hc.three_le_length
          simp at hlen'; omega
        · have hnd := hc.support_nodup
          rw [← hsup', tail_map] at hnd
          exact List.Nodup.of_map _ hnd
      rw [← hlen']
      exact hg v0 c' hc'
    · have hlift : ∀ {x1 x2 : VH g} (q : (J0 W g i).Walk (Sum.inr (p0, k0, x1)) (Sum.inr (p0, k0, x2))),
          (∀ p j, bridgeEdge W g i p j ∉ q.edges) →
          ∃ q' : (HMinus g).Walk x1 x2, q'.length = q.length ∧
            q'.support.map (fun x => Sum.inr (p0, k0, x)) = q.support ∧
            q'.edges.map (Sym2.map (fun x => Sum.inr (p0, k0, x))) = q.edges := by
        intro x1 x2 q
        generalize ha : (Sum.inr (p0, k0, x1) : VJ W g i) = a at q
        generalize hb' : (Sum.inr (p0, k0, x2) : VJ W g i) = b' at q
        induction q generalizing x1 with
        | nil =>
          intro _
          rw [← ha] at hb'; simp only [Sum.inr.injEq, Prod.mk.injEq] at hb'
          rcases hb' with ⟨_, _, rfl⟩
          subst ha
          exact ⟨SimpleGraph.Walk.nil, rfl, by simp, by simp⟩
        | @cons a1 a2 a3 h12 rest ih =>
          intro hnob
          subst ha
          have ha2 : ∃ x', a2 = Sum.inr (p0, k0, x') ∧ (HMinus g).Adj x1 x' := by
            rcases h12 with ⟨_, _, _, h1, _⟩ | ⟨p1, k1, y1, y2, h1, h2, h⟩ | ⟨p, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · cases h1
            · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨y2, h2, h⟩
            · exfalso
              have hbr_eq : bridgeEdge W g i p j = s(Sum.inr (p0, k0, x1), a2) := by
                rw [bridgeEdge, h1, h2]
              exact hnob p j (by rw [hbr_eq]; exact List.mem_cons_self)
            · exfalso
              have hbr_eq : bridgeEdge W g i p j = s(Sum.inr (p0, k0, x1), a2) := by
                rw [bridgeEdge, ← h1, ← h2, Sym2.eq_swap]
              exact hnob p j (by rw [hbr_eq]; exact List.mem_cons_self)
          obtain ⟨x', rfl, hadj⟩ := ha2
          obtain ⟨q', hlen', hsup', hedg'⟩ := ih rfl hb' (fun p j hm => hnob p j (List.mem_cons_of_mem _ hm))
          refine ⟨SimpleGraph.Walk.cons hadj q', by simp [hlen'], by simp [hsup'], by simp [hedg']⟩
      obtain ⟨c', hlen', hsup', hedg'⟩ := hlift c hbr
      have hc' : c'.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hnd := hc.isTrail.edges_nodup
          rw [← hedg'] at hnd
          exact List.Nodup.of_map _ hnd
        · intro hnil
          rw [hnil] at hlen'
          have := hc.three_le_length
          simp at hlen'; omega
        · have hnd := hc.support_nodup
          rw [← hsup', tail_map] at hnd
          exact List.Nodup.of_map _ hnd
      let cH := c'.map (SimpleGraph.Hom.ofLE (HMinus_le_HGraph g))
      have hcH : cH.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_map]
          exact hc'.isTrail.edges_nodup.map (Sym2.map.injective Function.injective_id)
        · intro h
          dsimp [cH] at h
          cases c' with
          | nil => exact hc'.ne_nil rfl
          | cons _ _ => simp [SimpleGraph.Walk.map_cons] at h
        · rw [SimpleGraph.Walk.support_map, tail_map]
          exact hc'.support_nodup.map Function.injective_id
      have hge := HGraph_girth g x0 cH hcH
      simpa [cH, hlen'] using hge

/-! ## Part C: Random-cluster factorization on `Good` configurations and exponential decay of `Bad` -/

private lemma componentCount_le_insert_add_one {V : Type*} [Fintype V] [DecidableEq (Sym2 V)]
    (A : Finset (Sym2 V)) (e : Sym2 V) :
    componentCount A ≤ componentCount (insert e A) + 1 := by
  classical
  refine Sym2.inductionOn e fun x y => ?_
  have hle : spanningGraph A ≤ spanningGraph (insert s(x, y) A) :=
    SimpleGraph.fromEdgeSet_mono (show (A : Set (Sym2 V)) ⊆ ↑(insert s(x, y) A) from
      fun _ h => Finset.mem_insert_of_mem h)
  let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hwalk : ∀ {u v : V} (p : (spanningGraph (insert s(x, y) A)).Walk u v),
      (spanningGraph A).Reachable u v ∨
      (((spanningGraph A).Reachable u x ∨ (spanningGraph A).Reachable u y) ∧
       ((spanningGraph A).Reachable v x ∨ (spanningGraph A).Reachable v y)) := by
    intro u v p
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u z v huz rest ih =>
      simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert] at huz
      rcases huz.1 with heq | hmem
      · rw [Sym2.eq_iff] at heq
        have hu_xy : (spanningGraph A).Reachable u x ∨ (spanningGraph A).Reachable u y := by
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl (SimpleGraph.Reachable.refl _)
          · exact Or.inr (SimpleGraph.Reachable.refl _)
        have hz_xy : (spanningGraph A).Reachable z x ∨ (spanningGraph A).Reachable z y := by
          rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        rcases ih with hzv | ⟨_, hv_xy⟩
        · exact Or.inr ⟨hu_xy, hz_xy.imp (fun h => hzv.symm.trans h) (fun h => hzv.symm.trans h)⟩
        · exact Or.inr ⟨hu_xy, hv_xy⟩
      · have huzA : (spanningGraph A).Reachable u z :=
          SimpleGraph.Adj.reachable ⟨hmem, huz.2⟩
        rcases ih with hzv | ⟨hz_xy, hv_xy⟩
        · exact Or.inl (huzA.trans hzv)
        · exact Or.inr ⟨hz_xy.imp (fun h => huzA.trans h) (fun h => huzA.trans h), hv_xy⟩
  let cx := (spanningGraph A).connectedComponentMk x
  let cy := (spanningGraph A).connectedComponentMk y
  let ι : (spanningGraph A).ConnectedComponent →
      (spanningGraph (insert s(x, y) A)).ConnectedComponent ⊕ Unit :=
    fun C => if C = cy ∧ C ≠ cx then Sum.inr () else Sum.inl (φ C)
  have hinj : Function.Injective ι := by
    intro C1 C2 h
    dsimp only [ι] at h
    by_cases h1 : C1 = cy ∧ C1 ≠ cx <;> by_cases h2 : C2 = cy ∧ C2 ≠ cx
    · exact h1.1.trans h2.1.symm
    · rw [if_pos h1, if_neg h2] at h; cases h
    · rw [if_neg h1, if_pos h2] at h; cases h
    · rw [if_neg h1, if_neg h2] at h
      have hφ : φ C1 = φ C2 := Sum.inl.inj h
      induction C1 using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction C2 using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          have hreach : (spanningGraph (insert s(x, y) A)).Reachable u v :=
            SimpleGraph.ConnectedComponent.exact hφ
          obtain ⟨p⟩ := hreach
          rcases hwalk p with huv | ⟨hu_xy, hv_xy⟩
          · exact SimpleGraph.ConnectedComponent.sound huv
          · have hu_eq : (spanningGraph A).connectedComponentMk u = cx := by
              rcases hu_xy with hux | huy
              · exact SimpleGraph.ConnectedComponent.sound hux
              · have hucy : (spanningGraph A).connectedComponentMk u = cy :=
                  SimpleGraph.ConnectedComponent.sound huy
                by_contra hne
                exact h1 ⟨hucy, hne⟩
            have hv_eq : (spanningGraph A).connectedComponentMk v = cx := by
              rcases hv_xy with hvx | hvy
              · exact SimpleGraph.ConnectedComponent.sound hvx
              · have hvcy : (spanningGraph A).connectedComponentMk v = cy :=
                  SimpleGraph.ConnectedComponent.sound hvy
                by_contra hne
                exact h2 ⟨hvcy, hne⟩
            exact hu_eq.trans hv_eq.symm
  have hfin1 : Finite (spanningGraph (insert s(x, y) A)).ConnectedComponent :=
    Finite.of_surjective _ (fun C => C.ind fun v => ⟨v, rfl⟩)
  have hfin2 : Finite (spanningGraph A).ConnectedComponent :=
    Finite.of_surjective _ (fun C => C.ind fun v => ⟨v, rfl⟩)
  let f1 : Fintype (spanningGraph (insert s(x, y) A)).ConnectedComponent := @Fintype.ofFinite _ hfin1
  let f2 : Fintype (spanningGraph A).ConnectedComponent := @Fintype.ofFinite _ hfin2
  unfold componentCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard := Fintype.card_le_of_injective ι hinj
  simpa [Fintype.card_sum] using hcard

private lemma componentCount_sdiff_le {V : Type*} [Fintype V] [DecidableEq (Sym2 V)]
    (A T : Finset (Sym2 V)) (hTA : T ⊆ A) :
    componentCount (A \ T) ≤ componentCount A + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    obtain ⟨heA, hTA'⟩ := Finset.insert_subset_iff.mp hTA
    have hins : insert e (A \ insert e T) = A \ T := by
      ext f
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      by_cases hf : f = e
      · subst hf; simp [heA, he]
      · simp [hf]
    have h1 := componentCount_le_insert_add_one (A \ insert e T) e
    rw [hins] at h1
    have h2 := ih hTA'
    rw [Finset.card_insert_of_notMem he]
    omega

private lemma weight_sdiff_ge {V : Type*} [Fintype V] [DecidableEq (Sym2 V)] {q w : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hw : 0 < w)
    (A T : Finset (Sym2 V)) (hTA : T ⊆ A) :
    (q / w) ^ T.card * weight q (fun _ => w) A ≤ weight q (fun _ => w) (A \ T) := by
  have hc := componentCount_sdiff_le A T hTA
  have hqpow : q ^ componentCount A * q ^ T.card ≤ q ^ componentCount (A \ T) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hq.le hq1.le hc
  have hcard : (A \ T).card + T.card = A.card := Finset.card_sdiff_add_card_eq_card hTA
  have hwpos : 0 < w ^ T.card := by positivity
  simp only [weight, Finset.prod_const]
  rw [div_pow, ← hcard, pow_add w (A \ T).card T.card]
  have heq : q ^ T.card / w ^ T.card * (q ^ componentCount A * (w ^ (A \ T).card * w ^ T.card)) =
      q ^ componentCount A * q ^ T.card * w ^ (A \ T).card := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hqpow (by positivity)

private lemma sum_powerset_pow_card {α : Type*} [DecidableEq α] (S : Finset α) (x : ℝ) :
    ∑ T ∈ S.powerset, x ^ T.card = (1 + x) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.card_insert_of_notMem ha,
      pow_succ, mul_add, mul_one]
    · have hsum : ∑ T ∈ s.powerset, x ^ (insert a T).card = ∑ T ∈ s.powerset, x ^ T.card * x := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, pow_succ]
      rw [hsum, ← Finset.sum_mul, ih]
    · intro T1 hT1 T2 hT2 heq
      have h1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
      have h2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun U => U.erase a) heq
    · rw [Finset.disjoint_left]
      intro U hU hIm
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hIm
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))

private lemma bernoulli_linear {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]

private lemma inv_pow_one_add_tendsto_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i : ℕ => ((1 + x) ^ (i + 2))⁻¹) atTop (𝓝 0) := by
  have hlin : Tendsto (fun i : ℕ => (1 + ((i + 2 : ℕ) : ℝ) * x)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => ((i + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have h2 : Tendsto (fun i : ℕ => 1 + ((i + 2 : ℕ) : ℝ) * x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (h1.atTop_mul_const hx)
    exact h2.inv_tendsto_atTop
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) hlin
  exact inv_anti₀ (by positivity) (bernoulli_linear hx.le (i + 2))

private def ι0 (i : ℕ) : Fin m ↪ VJ W g i :=
  ⟨fun v => Sum.inl (v, false), fun _ _ h => by cases h; rfl⟩

private def Bp (i : ℕ) [DecidableEq (Sym2 (VJ W g i))] (p : Ports W) : Finset (Sym2 (VJ W g i)) :=
  Finset.univ.image (bridgeEdge W g i p)

private lemma Bp_card (i : ℕ) [DecidableEq (Sym2 (VJ W g i))] (p : Ports W) : (Bp W g i p).card = i + 2 := by
  unfold Bp
  rw [Finset.card_image_of_injective]
  · simp
  · intro j1 j2 h
    exact (Prod.mk.inj (bridgeEdge_inj W g i h)).2

private def Good (i : ℕ) [DecidableEq (Sym2 (VJ W g i))] (AR : Finset (Sym2 (VJ W g i))) : Prop :=
  ∀ p : Ports W, ¬ (Bp W g i p ⊆ AR)

/-- On any `Good` background configuration `AR ⊆ E(J0 i) \ E(W0)`, the cut-side map is constant
along all edges of `AR`, giving exact connectivity equivalence and component-count additivity. -/
private lemma good_decomp (i : ℕ) [DecidableEq (Sym2 (VJ W g i))]
    {A0 : Finset (Sym2 (Fin m))} {AR : Finset (Sym2 (VJ W g i))}
    (hA0 : ∀ e ∈ A0, e ∈ W.edgeSet)
    (hAR : ∀ e ∈ AR, e ∈ (J0 W g i).edgeSet ∧ ∀ f ∈ W.edgeSet, (ι0 W g i).sym2Map f ≠ e)
    (hGood : Good W g i AR) :
    (∀ u v, connectivityEvent (ι0 W g i u) (ι0 W g i v) (A0.map (ι0 W g i).sym2Map ∪ AR) ↔
      connectivityEvent u v A0) ∧
    componentCount (A0.map (ι0 W g i).sym2Map ∪ AR) =
      componentCount A0 + (componentCount AR - m) := by
  let eW := (ι0 W g i).sym2Map
  let A := A0.map eW ∪ AR
  -- Pick one absent bridge `jStar p` per port `p`
  have hex_j : ∀ p : Ports W, ∃ j : Fin (i + 2), bridgeEdge W g i p j ∉ AR := by
    intro p
    have hnot := hGood p
    rw [Finset.subset_iff] at hnot
    push Not at hnot
    obtain ⟨e, he, hnotAR⟩ := hnot
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨j, hnotAR⟩
  choose jStar hjStar using hex_j
  let side : VJ W g i → Option (Fin m) := fun
    | Sum.inl (v, false) => some v
    | Sum.inl (_, true) => none
    | Sum.inr (p, k, _) => if k.1 < (jStar p).1 then some p.1 else none
  -- Every edge of `AR` preserves `side`!
  have hAR_side : ∀ x y, (spanningGraph AR).Adj x y → side x = side y := by
    intro x y hadj
    have hmem : s(x, y) ∈ AR := hadj.1
    have hJ : (J0 W g i).Adj x y := by
      simpa [SimpleGraph.mem_edgeSet] using (hAR s(x, y) hmem).1
    have hnotEW : ∀ f ∈ W.edgeSet, eW f ≠ s(x, y) := (hAR s(x, y) hmem).2
    rcases hJ with ⟨u, v, b0, rfl, rfl, hW⟩ | ⟨p, k, z1, z2, rfl, rfl, _⟩ | ⟨p, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · cases b0
      · exfalso
        exact hnotEW s(u, v) hW rfl
      · rfl
    · rfl
    · have hjne : j ≠ jStar p := fun heq => hjStar p (heq ▸ hmem)
      have hne_val : j.1 ≠ (jStar p).1 := fun h => hjne (Fin.ext h)
      unfold leftEnd rightEnd
      by_cases h1 : j.1 = 0 <;> by_cases h2 : j.1 < i + 1
      · simp only [h1, ↓reduceDIte, side]
        have : 0 < (jStar p).1 := by omega
        simp [this]
      · omega
      · simp only [h1, h2, ↓reduceDIte, side]
        have hiff : j.1 - 1 < (jStar p).1 ↔ j.1 < (jStar p).1 := by omega
        simp [hiff]
      · simp only [h1, ↓reduceDIte, side]
        have hnotlt : ¬ (j.1 - 1 < (jStar p).1) := by omega
        simp [h2, hnotlt]
    · have hjne : j ≠ jStar p := fun heq => hjStar p (by rw [← heq, bridgeEdge, Sym2.eq_swap]; exact hmem)
      have hne_val : j.1 ≠ (jStar p).1 := fun h => hjne (Fin.ext h)
      unfold leftEnd rightEnd
      by_cases h2 : j.1 < i + 1 <;> by_cases h1 : j.1 = 0
      · simp only [h1, ↓reduceDIte, side]
        have : 0 < (jStar p).1 := by omega
        simp [this]
      · simp only [h1, h2, ↓reduceDIte, side]
        have hiff : j.1 < (jStar p).1 ↔ j.1 - 1 < (jStar p).1 := by omega
        simp [hiff]
      · omega
      · simp only [h1, ↓reduceDIte, side]
        have hnotlt : ¬ (j.1 - 1 < (jStar p).1) := by omega
        simp [h2, hnotlt]
  have hAR_reach_side : ∀ x y, (spanningGraph AR).Reachable x y → side x = side y := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hAR_side _ _ h).trans ih
  -- Therefore `ι0 u` and `ι0 v` are never AR-connected for `u ≠ v`
  have hAR_inj : ∀ u v : Fin m, (spanningGraph AR).Reachable (ι0 W g i u) (ι0 W g i v) → u = v := by
    intro u v hr
    have hEq := hAR_reach_side _ _ hr
    exact Option.some.inj hEq
  -- Every walk in `spanningGraph A` projects to `spanningGraph A0` on `some` vertices
  have hA_side : ∀ {x y : VJ W g i}, (spanningGraph A).Reachable x y →
      ∀ u, side x = some u → ∃ v, side y = some v ∧ (spanningGraph A0).Reachable u v := by
    intro x y ⟨p⟩
    induction p with
    | nil => intro u hu; exact ⟨u, hu, SimpleGraph.Reachable.refl _⟩
    | @cons x z y hxz rest ih =>
      intro u hu
      have hmem : s(x, z) ∈ A := hxz.1
      rcases Finset.mem_union.mp hmem with hW | hR
      · obtain ⟨f, hfA0, hfeq⟩ := Finset.mem_map.mp hW
        have hf_step : ∃ u', side z = some u' ∧ (spanningGraph A0).Reachable u u' := by
          refine Sym2.inductionOn f (fun a b hab hfe => ?_) hfA0 hfeq
          change s(Sum.inl (a, false), Sum.inl (b, false)) = s(x, z) at hfe
          have hab_adj : W.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using hA0 s(a, b) hab
          have hab_ne : a ≠ b := W.ne_of_adj hab_adj
          rw [Sym2.eq_iff] at hfe
          rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [side, Option.some.injEq] at hu
            subst hu
            exact ⟨b, rfl, SimpleGraph.Adj.reachable ⟨hab, hab_ne⟩⟩
          · simp only [side, Option.some.injEq] at hu
            subst hu
            have hba : (spanningGraph A0).Adj b a := by
              rw [spanningGraph, SimpleGraph.fromEdgeSet_adj]
              exact ⟨by simpa [Sym2.eq_swap] using hab, hab_ne.symm⟩
            exact ⟨a, rfl, hba.reachable⟩
        obtain ⟨u', hu', hru⟩ := hf_step
        obtain ⟨v, hv, hrv⟩ := ih u' hu'
        exact ⟨v, hv, hru.trans hrv⟩
      · have hside : side x = side z := hAR_side x z ⟨hR, hxz.2⟩
        exact ih u (hside.symm.trans hu)
  -- Connectivity equivalence
  have hconn : ∀ u v, connectivityEvent (ι0 W g i u) (ι0 W g i v) A ↔ connectivityEvent u v A0 := by
    intro u v
    constructor
    · intro hr
      obtain ⟨v', hv', hruv⟩ := hA_side hr u rfl
      have hv_eq : v' = v := Option.some.inj hv'.symm
      exact hv_eq ▸ hruv
    · intro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : (spanningGraph A).Adj (ι0 W g i a) (ι0 W g i b) :=
          ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(a, b), hab.1, rfl⟩),
            (ι0 W g i).injective.ne hab.2⟩
        exact hstep.reachable.trans ih
  refine ⟨hconn, ?_⟩
  -- Component-count decomposition via explicit `Equiv` with Free components of `AR`
  let Free := {C : (spanningGraph AR).ConnectedComponent //
    ∀ u : Fin m, C ≠ (spanningGraph AR).connectedComponentMk (ι0 W g i u)}
  have huniq : ∀ x u1 u2, (spanningGraph AR).Reachable (ι0 W g i u1) x →
      (spanningGraph AR).Reachable (ι0 W g i u2) x → u1 = u2 :=
    fun _ _ _ h1 h2 => hAR_inj _ _ (h1.trans h2.symm)
  classical
  -- Equivalence 1: `(spanningGraph AR).ConnectedComponent ≃ Fin m ⊕ Free`
  let eAR : (spanningGraph AR).ConnectedComponent ≃ Fin m ⊕ Free :=
    { toFun := fun C =>
        if h : ∃ u : Fin m, C = (spanningGraph AR).connectedComponentMk (ι0 W g i u) then
          Sum.inl (Classical.choose h)
        else
          Sum.inr ⟨C, fun u hu => h ⟨u, hu⟩⟩
      invFun := fun
        | Sum.inl u => (spanningGraph AR).connectedComponentMk (ι0 W g i u)
        | Sum.inr ⟨C, _⟩ => C
      left_inv := fun C => by
        dsimp
        split_ifs with h
        · exact (Classical.choose_spec h).symm
        · rfl
      right_inv := by
        rintro (u | ⟨C, hC⟩)
        · have h : ∃ u' : Fin m, (spanningGraph AR).connectedComponentMk (ι0 W g i u) =
              (spanningGraph AR).connectedComponentMk (ι0 W g i u') := ⟨u, rfl⟩
          simp only [dif_pos h]
          exact congrArg Sum.inl (hAR_inj _ _ (SimpleGraph.ConnectedComponent.exact (Classical.choose_spec h).symm))
        · have h : ¬ ∃ u : Fin m, C = (spanningGraph AR).connectedComponentMk (ι0 W g i u) :=
            fun ⟨u, hu⟩ => hC u hu
          simp [dif_neg h] }
  -- Equivalence 2: `(spanningGraph A).ConnectedComponent ≃ (spanningGraph A0).ConnectedComponent ⊕ Free`
  let fVert : VJ W g i → (spanningGraph A0).ConnectedComponent ⊕ Free := fun x =>
    if h : ∃ u : Fin m, (spanningGraph AR).Reachable (ι0 W g i u) x then
      Sum.inl ((spanningGraph A0).connectedComponentMk (Classical.choose h))
    else
      Sum.inr ⟨(spanningGraph AR).connectedComponentMk x,
        fun u hu => h ⟨u, SimpleGraph.ConnectedComponent.exact hu.symm⟩⟩
  have hfVert_adj : ∀ x y, (spanningGraph A).Adj x y → fVert x = fVert y := by
    intro x y hadj
    rcases Finset.mem_union.mp hadj.1 with hW | hR
    · obtain ⟨f, hfA0, hfeq⟩ := Finset.mem_map.mp hW
      have hf_case : ∀ {a b : Fin m}, s(a, b) ∈ A0 → eW s(a, b) = s(x, y) → fVert x = fVert y := by
        intro a b hab hfe
        change s(ι0 W g i a, ι0 W g i b) = s(x, y) at hfe
        have hab_adj : W.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using hA0 s(a, b) hab
        have hab_ne : a ≠ b := W.ne_of_adj hab_adj
        have ha_ex : ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) (ι0 W g i a) :=
          ⟨a, SimpleGraph.Reachable.refl _⟩
        have hb_ex : ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) (ι0 W g i b) :=
          ⟨b, SimpleGraph.Reachable.refl _⟩
        have ha_ch : Classical.choose ha_ex = a :=
          huniq _ _ _ (Classical.choose_spec ha_ex) (SimpleGraph.Reachable.refl _)
        have hb_ch : Classical.choose hb_ex = b :=
          huniq _ _ _ (Classical.choose_spec hb_ex) (SimpleGraph.Reachable.refl _)
        have hmk : (spanningGraph A0).connectedComponentMk a = (spanningGraph A0).connectedComponentMk b :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hab, hab_ne⟩)
        rw [Sym2.eq_iff] at hfe
        rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [fVert]; rw [dif_pos ha_ex, dif_pos hb_ex, ha_ch, hb_ch, hmk]
        · dsimp only [fVert]; rw [dif_pos hb_ex, dif_pos ha_ex, hb_ch, ha_ch, hmk]
      exact Sym2.inductionOn f (fun a b => hf_case) hfA0 hfeq
    · have hxyR : (spanningGraph AR).Reachable x y :=
        SimpleGraph.Adj.reachable ⟨hR, hadj.2⟩
      dsimp only [fVert]
      by_cases hx : ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) x
      · have hy : ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) y :=
          let ⟨u, hu⟩ := hx; ⟨u, hu.trans hxyR⟩
        rw [dif_pos hx, dif_pos hy]
        have hu_eq : Classical.choose hx = Classical.choose hy :=
          huniq y _ _ ((Classical.choose_spec hx).trans hxyR) (Classical.choose_spec hy)
        rw [hu_eq]
      · have hy : ¬ ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) y :=
          fun ⟨u, hu⟩ => hx ⟨u, hu.trans hxyR.symm⟩
        rw [dif_neg hx, dif_neg hy]
        congr 1; apply Subtype.ext
        exact SimpleGraph.ConnectedComponent.sound hxyR
  have hfVert_walk : ∀ x y (p : (spanningGraph A).Walk x y), p.IsPath → fVert x = fVert y := by
    intro x y p
    induction p with
    | nil => intro _; rfl
    | cons h _ ih => intro hp; exact (hfVert_adj _ _ h).trans (ih hp.of_cons)
  have hAR_le_A : spanningGraph AR ≤ spanningGraph A :=
    SimpleGraph.fromEdgeSet_mono (show (AR : Set (Sym2 (VJ W g i))) ⊆ ↑A from
      fun _ h => Finset.mem_union_right _ h)
  let eA : (spanningGraph A).ConnectedComponent ≃
      (spanningGraph A0).ConnectedComponent ⊕ Free :=
    { toFun := SimpleGraph.ConnectedComponent.lift fVert hfVert_walk
      invFun := fun
        | Sum.inl C0 =>
            SimpleGraph.ConnectedComponent.lift (fun u => (spanningGraph A).connectedComponentMk (ι0 W g i u))
              (fun u v p _ => SimpleGraph.ConnectedComponent.sound ((hconn u v).mpr ⟨p⟩)) C0
        | Sum.inr ⟨CR, _⟩ =>
            SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hAR_le_A) CR
      left_inv := SimpleGraph.ConnectedComponent.ind fun x => by
        simp only [SimpleGraph.ConnectedComponent.lift_mk]
        dsimp only [fVert]
        split_ifs with h
        · simp only [SimpleGraph.ConnectedComponent.lift_mk]
          exact SimpleGraph.ConnectedComponent.sound ((Classical.choose_spec h).mono hAR_le_A)
        · rfl
      right_inv := by
        rintro (C0 | ⟨CR, hCR⟩)
        · refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) C0
          simp only [SimpleGraph.ConnectedComponent.lift_mk]
          have h : ∃ u', (spanningGraph AR).Reachable (ι0 W g i u') (ι0 W g i u) :=
            ⟨u, SimpleGraph.Reachable.refl _⟩
          dsimp only [fVert]
          rw [dif_pos h, huniq _ _ _ (Classical.choose_spec h) (SimpleGraph.Reachable.refl _)]
        · refine SimpleGraph.ConnectedComponent.ind (fun x hx => ?_) CR hCR
          simp only [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.lift_mk,
            SimpleGraph.Hom.ofLE_apply]
          have h : ¬ ∃ u, (spanningGraph AR).Reachable (ι0 W g i u) x :=
            fun ⟨u, hu⟩ => hx u (SimpleGraph.ConnectedComponent.sound hu.symm)
          dsimp only [fVert]
          rw [dif_neg h] }
  have hcardA : componentCount A = componentCount A0 + Nat.card Free := by
    unfold componentCount
    rw [Nat.card_congr eA, Nat.card_sum]
  have hcardAR : componentCount AR = m + Nat.card Free := by
    unfold componentCount
    rw [Nat.card_congr eAR, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
  change componentCount A = componentCount A0 + (componentCount AR - m)
  omega

/-- Convergence of the renormalized random-cluster partition sums of `J0 i` to `W`. -/
private lemma J0_converges {q w : ℝ} (hq : 0 < q) (hq1 : q < 1) (hw : 0 < w) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ P : (Fin m → Fin m → Prop) → Prop,
        Tendsto (fun i => r i * partitionSum (J0 W g i) q (fun _ => w)
          (fun A => P (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A))) atTop
          (𝓝 (partitionSum W q (fun _ => w) (fun A => P (fun u v => connectivityEvent u v A)))) := by
  classical
  let eW (i : ℕ) := (ι0 W g i).sym2Map
  let EW (i : ℕ) : Finset (Sym2 (VJ W g i)) := W.edgeFinset.map (eW i)
  let ER (i : ℕ) : Finset (Sym2 (VJ W g i)) := (J0 W g i).edgeFinset \ EW i
  have hEW_sub (i : ℕ) : EW i ⊆ (J0 W g i).edgeFinset := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    refine Sym2.inductionOn f (fun u v hf => ?_) hf
    rw [SimpleGraph.mem_edgeFinset] at hf ⊢
    exact Or.inl ⟨u, v, false, rfl, rfl, hf⟩
  let Zgood (i : ℕ) : ℝ :=
    ∑ AR ∈ (ER i).powerset.filter (Good W g i), q ^ (componentCount AR - m) * w ^ AR.card
  have hZgood_pos (i : ℕ) : 0 < Zgood i := by
    have h0_mem : (∅ : Finset (Sym2 (VJ W g i))) ∈ (ER i).powerset.filter (Good W g i) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.empty_subset _, fun p hsub => ?_⟩
      have hcard := Finset.card_le_card hsub
      rw [Bp_card W g i p, Finset.card_empty] at hcard
      omega
    refine Finset.sum_pos' (fun AR _ => by positivity) ⟨∅, h0_mem, by positivity⟩
  let Zbad (i : ℕ) : ℝ :=
    ∑ A ∈ (J0 W g i).edgeFinset.powerset.filter (fun A => ¬ Good W g i (A ∩ ER i)),
      weight q (fun _ => w) A
  have hweight_nonneg {V : Type} [Fintype V] (A : Finset (Sym2 V)) :
      0 ≤ weight q (fun _ => w) A :=
    mul_nonneg (pow_nonneg hq.le _) (Finset.prod_nonneg fun _ _ => hw.le)
  have hZbad_nonneg (i : ℕ) : 0 ≤ Zbad i :=
    Finset.sum_nonneg fun A _ => hweight_nonneg A
  -- Exact Good-part factorization for any event `P`
  have hsplit : ∀ (i : ℕ) (P : (Fin m → Fin m → Prop) → Prop),
      let PJ := fun A => P (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A)
      let PW := fun A0 => P (fun u v => connectivityEvent u v A0)
      partitionSum (J0 W g i) q (fun _ => w) PJ =
        partitionSum W q (fun _ => w) PW * Zgood i +
        ∑ A ∈ ((J0 W g i).edgeFinset.powerset.filter PJ).filter (fun A => ¬ Good W g i (A ∩ ER i)),
          weight q (fun _ => w) A := by
    intro i P
    dsimp only
    let PJ := fun A => P (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A)
    let PW := fun A0 => P (fun u v => connectivityEvent u v A0)
    unfold partitionSum
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun A => Good W g i (A ∩ ER i))]
    congr 1
    -- Match Good filtered sum with product `partitionSum W ... * Zgood i`
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => x.1.map (eW i) ∪ x.2) ?_ ?_ ?_ ?_
    · rintro ⟨A0, AR⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at h
      obtain ⟨⟨hA0, hPW⟩, ⟨hAR, hG⟩⟩ := h
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
      have hsub : A0.map (eW i) ∪ AR ⊆ (J0 W g i).edgeFinset := by
        refine Finset.union_subset ?_ (hAR.trans Finset.sdiff_subset)
        exact (Finset.map_subset_map.mpr hA0).trans (hEW_sub i)
      have hdisj : Disjoint (A0.map (eW i)) (ER i) :=
        Disjoint.mono_left (Finset.map_subset_map.mpr hA0) disjoint_sdiff_self_right
      have hinterR : (A0.map (eW i) ∪ AR) ∩ ER i = AR := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.empty_union, Finset.inter_eq_left.mpr hAR]
      have hA0_set : ∀ e ∈ A0, e ∈ W.edgeSet := fun e he => SimpleGraph.mem_edgeFinset.mp (hA0 he)
      have hAR_set : ∀ e ∈ AR, e ∈ (J0 W g i).edgeSet ∧ ∀ f ∈ W.edgeSet, (ι0 W g i).sym2Map f ≠ e := by
        intro e he
        have hs := Finset.mem_sdiff.mp (hAR he)
        refine ⟨SimpleGraph.mem_edgeFinset.mp hs.1, fun f hf hfeq => hs.2 ?_⟩
        exact Finset.mem_map.mpr ⟨f, SimpleGraph.mem_edgeFinset.mpr hf, hfeq⟩
      have hconn := (good_decomp W g i hA0_set hAR_set hG).1
      have hPJ : PJ (A0.map (eW i) ∪ AR) := by
        have hPeq : (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) (A0.map (eW i) ∪ AR)) =
            (fun u v => connectivityEvent u v A0) := by
          funext u v; exact propext (hconn u v)
        dsimp only [PJ]
        rw [hPeq]
        exact hPW
      exact ⟨⟨hsub, hPJ⟩, hinterR.symm ▸ hG⟩
    · rintro ⟨A0, AR⟩ h1 ⟨A0', AR'⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at h1 h2
      have hdisj1 : Disjoint (A0.map (eW i)) (ER i) :=
        Disjoint.mono_left (Finset.map_subset_map.mpr h1.1.1) disjoint_sdiff_self_right
      have hdisj2 : Disjoint (A0'.map (eW i)) (ER i) :=
        Disjoint.mono_left (Finset.map_subset_map.mpr h2.1.1) disjoint_sdiff_self_right
      have hdisj1W : Disjoint AR (EW i) := Disjoint.mono_left h1.2.1 disjoint_sdiff_self_left
      have hdisj2W : Disjoint AR' (EW i) := Disjoint.mono_left h2.2.1 disjoint_sdiff_self_left
      have hAReq : AR = AR' := by
        have h := congrArg (fun S => S ∩ ER i) heq
        simpa [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj1,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj2,
          Finset.inter_eq_left.mpr h1.2.1, Finset.inter_eq_left.mpr h2.2.1] using h
      have hA0eq : A0 = A0' := by
        have h := congrArg (fun S => S ∩ EW i) heq
        have hmap1 : A0.map (eW i) ⊆ EW i := Finset.map_subset_map.mpr h1.1.1
        have hmap2 : A0'.map (eW i) ⊆ EW i := Finset.map_subset_map.mpr h2.1.1
        have hmap : A0.map (eW i) = A0'.map (eW i) := by
          simpa [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hdisj1W,
            Finset.disjoint_iff_inter_eq_empty.mp hdisj2W,
            Finset.inter_eq_left.mpr hmap1, Finset.inter_eq_left.mpr hmap2] using h
        exact Finset.map_inj.mp hmap
      exact Prod.ext hA0eq hAReq
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      obtain ⟨⟨hAJ, hPJ⟩, hG⟩ := hA
      obtain ⟨A0, hA0, hA0_eq⟩ := Finset.subset_map_iff.mp (Finset.inter_subset_right : A ∩ EW i ⊆ EW i)
      have hAR : A ∩ ER i ⊆ ER i := Finset.inter_subset_right
      have hA_eq : A0.map (eW i) ∪ (A ∩ ER i) = A := by
        rw [← hA0_eq]
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, ER, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he
          by_cases heW : e ∈ EW i
          · exact Or.inl ⟨he, heW⟩
          · exact Or.inr ⟨he, hAJ he, heW⟩
      have hA0_set : ∀ e ∈ A0, e ∈ W.edgeSet := fun e he => SimpleGraph.mem_edgeFinset.mp (hA0 he)
      have hAR_set : ∀ e ∈ A ∩ ER i, e ∈ (J0 W g i).edgeSet ∧ ∀ f ∈ W.edgeSet, (ι0 W g i).sym2Map f ≠ e := by
        intro e he
        have hs := Finset.mem_sdiff.mp (hAR he)
        refine ⟨SimpleGraph.mem_edgeFinset.mp hs.1, fun f hf hfeq => hs.2 ?_⟩
        exact Finset.mem_map.mpr ⟨f, SimpleGraph.mem_edgeFinset.mpr hf, hfeq⟩
      have hconn := (good_decomp W g i hA0_set hAR_set hG).1
      have hPW : PW A0 := by
        have hPeq : (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A) =
            (fun u v => connectivityEvent u v A0) := by
          funext u v; rw [← hA_eq]; exact propext (hconn u v)
        dsimp only [PW]
        rw [← hPeq]
        exact hPJ
      refine ⟨(A0, A ∩ ER i), ?_, hA_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨hA0, hPW⟩, ⟨hAR, hG⟩⟩
    · rintro ⟨A0, AR⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at h
      obtain ⟨⟨hA0, _⟩, ⟨hAR, hG⟩⟩ := h
      have hdisj : Disjoint (A0.map (eW i)) AR :=
        Disjoint.mono (Finset.map_subset_map.mpr hA0) hAR disjoint_sdiff_self_right
      have hA0_set : ∀ e ∈ A0, e ∈ W.edgeSet := fun e he => SimpleGraph.mem_edgeFinset.mp (hA0 he)
      have hAR_set : ∀ e ∈ AR, e ∈ (J0 W g i).edgeSet ∧ ∀ f ∈ W.edgeSet, (ι0 W g i).sym2Map f ≠ e := by
        intro e he
        have hs := Finset.mem_sdiff.mp (hAR he)
        refine ⟨SimpleGraph.mem_edgeFinset.mp hs.1, fun f hf hfeq => hs.2 ?_⟩
        exact Finset.mem_map.mpr ⟨f, SimpleGraph.mem_edgeFinset.mpr hf, hfeq⟩
      have hcc' := (good_decomp W g i hA0_set hAR_set hG).2
      have hcard : (A0.map (eW i) ∪ AR).card = A0.card + AR.card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
      dsimp only [eW] at hcard ⊢
      simp only [weight, Finset.prod_const, hcc', hcard, pow_add]
      ring
  -- Exponential decay bound on `Zbad i`
  let ZW : ℝ := partitionSum W q (fun _ => w) (fun _ => True)
  let Ztot (i : ℕ) : ℝ := partitionSum (J0 W g i) q (fun _ => w) (fun _ => True)
  have hZtot_eq (i : ℕ) : Ztot i = ZW * Zgood i + Zbad i := by
    have h := hsplit i (fun _ => True)
    dsimp only at h
    convert h using 2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A; simp
  have hBad_bound (i : ℕ) :
      Zbad i ≤ (Fintype.card (Ports W) : ℝ) * ((1 + q / w) ^ (i + 2))⁻¹ * Ztot i := by
    have hper_port : ∀ p : Ports W,
        (1 + q / w) ^ (i + 2) *
          ∑ A ∈ (J0 W g i).edgeFinset.powerset.filter (fun A => Bp W g i p ⊆ A),
            weight q (fun _ => w) A ≤ Ztot i := by
      intro p
      let Badp := (J0 W g i).edgeFinset.powerset.filter (fun A => Bp W g i p ⊆ A)
      rw [← Bp_card W g i p, ← sum_powerset_pow_card (Bp W g i p) (q / w),
        Finset.sum_mul_sum, ← Finset.sum_product']
      calc
        ∑ x ∈ (Bp W g i p).powerset ×ˢ Badp, (q / w) ^ x.1.card * weight q (fun _ => w) x.2
            ≤ ∑ x ∈ (Bp W g i p).powerset ×ˢ Badp, weight q (fun _ => w) (x.2 \ x.1) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter] at hx
              exact weight_sdiff_ge hq hq1 hw x.2 x.1 (hx.1.trans hx.2.2)
        _ = ∑ B ∈ ((Bp W g i p).powerset ×ˢ Badp).image (fun x => x.2 \ x.1),
              weight q (fun _ => w) B := by
              symm
              refine Finset.sum_image ?_
              rintro ⟨T1, A1⟩ h1 ⟨T2, A2⟩ h2 heq
              dsimp only at heq
              simp only [Badp, Finset.mem_coe, Finset.mem_product, Finset.mem_powerset,
                Finset.mem_filter] at h1 h2
              have hAeq : A1 = A2 := by
                have h1u : (A1 \ T1) ∪ Bp W g i p = A1 := by
                  ext e; simp only [Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨h, _⟩ | h); exact h; exact h1.2.2 h
                  · intro h; by_cases hb : e ∈ Bp W g i p
                    · exact Or.inr hb
                    · exact Or.inl ⟨h, fun ht => hb (h1.1 ht)⟩
                have h2u : (A2 \ T2) ∪ Bp W g i p = A2 := by
                  ext e; simp only [Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (⟨h, _⟩ | h); exact h; exact h2.2.2 h
                  · intro h; by_cases hb : e ∈ Bp W g i p
                    · exact Or.inr hb
                    · exact Or.inl ⟨h, fun ht => hb (h2.1 ht)⟩
                rw [← h1u, ← h2u, heq]
              have hTeq : T1 = T2 := by
                have h1s : Bp W g i p \ (A1 \ T1) = T1 := by
                  ext e; simp only [Finset.mem_sdiff]
                  constructor
                  · rintro ⟨hb, hnot⟩
                    by_contra ht; exact hnot ⟨h1.2.2 hb, ht⟩
                  · intro ht; exact ⟨h1.1 ht, fun h => h.2 ht⟩
                have h2s : Bp W g i p \ (A2 \ T2) = T2 := by
                  ext e; simp only [Finset.mem_sdiff]
                  constructor
                  · rintro ⟨hb, hnot⟩
                    by_contra ht; exact hnot ⟨h2.2.2 hb, ht⟩
                  · intro ht; exact ⟨h2.1 ht, fun h => h.2 ht⟩
                rw [← h1s, ← h2s, heq]
              exact Prod.ext hTeq hAeq
        _ ≤ Ztot i := by
              unfold Ztot partitionSum
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => hweight_nonneg A)
              intro B hB
              obtain ⟨⟨T, A⟩, hTA, rfl⟩ := Finset.mem_image.mp hB
              simp only [Badp, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hTA ⊢
              exact ⟨Finset.sdiff_subset.trans hTA.2.1, trivial⟩
    have hsub_biUnion :
        (J0 W g i).edgeFinset.powerset.filter (fun A => ¬ Good W g i (A ∩ ER i)) ⊆
        Finset.univ.biUnion (fun p : Ports W =>
          (J0 W g i).edgeFinset.powerset.filter (fun A => Bp W g i p ⊆ A)) := by
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      unfold Good at hA
      push Not at hA
      obtain ⟨hAJ, p, hp⟩ := hA
      rw [Finset.mem_biUnion]
      exact ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hAJ, hp.trans Finset.inter_subset_left⟩⟩
    have hpow_pos : 0 < (1 + q / w) ^ (i + 2) := by positivity
    have hbiUnion_le : ∀ (S : Finset (Ports W))
        (F : Ports W → Finset (Finset (Sym2 (VJ W g i))))
        (f : Finset (Sym2 (VJ W g i)) → ℝ),
        (∀ x, 0 ≤ f x) → ∑ x ∈ S.biUnion F, f x ≤ ∑ a ∈ S, ∑ x ∈ F a, f x := by
      intro S F f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ x ∈ F a ∪ s.biUnion F, f x ≤ ∑ x ∈ F a, f x + ∑ x ∈ s.biUnion F, f x := by
          have h1 := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := f)
          have h2 : 0 ≤ ∑ x ∈ F a ∩ s.biUnion F, f x := Finset.sum_nonneg fun x _ => hf x
          linarith
        exact hu.trans (add_le_add le_rfl ih)
    dsimp only [Zbad]
    calc
      ∑ A ∈ (J0 W g i).edgeFinset.powerset.filter (fun A => ¬ Good W g i (A ∩ ER i)),
            weight q (fun _ => w) A
          ≤ ∑ A ∈ Finset.univ.biUnion (fun p : Ports W =>
              (J0 W g i).edgeFinset.powerset.filter (fun A => Bp W g i p ⊆ A)),
            weight q (fun _ => w) A :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion (fun A _ _ => hweight_nonneg A)
      _ ≤ ∑ p : Ports W,
          ∑ A ∈ (J0 W g i).edgeFinset.powerset.filter (fun A => Bp W g i p ⊆ A),
            weight q (fun _ => w) A :=
          hbiUnion_le Finset.univ _ _ (fun A => hweight_nonneg A)
      _ ≤ ∑ _p : Ports W, ((1 + q / w) ^ (i + 2))⁻¹ * Ztot i := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [inv_mul_eq_div, le_div_iff₀' hpow_pos]
          exact hper_port p
      _ = (Fintype.card (Ports W) : ℝ) * ((1 + q / w) ^ (i + 2))⁻¹ * Ztot i := by
          simp [mul_assoc]
  -- Ratio `Zbad i / Zgood i → 0`
  let r : ℕ → ℝ := fun i => (Zgood i)⁻¹
  have hr_pos : ∀ i, 0 < r i := fun i => inv_pos.mpr (hZgood_pos i)
  have hratio_zero : Tendsto (fun i => r i * Zbad i) atTop (𝓝 0) := by
    let M : ℝ := (Fintype.card (Ports W) : ℝ)
    have hdecay : Tendsto (fun i : ℕ => M * ((1 + q / w) ^ (i + 2))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (inv_pow_one_add_tendsto_zero (div_pos hq hw)).const_mul M
    have hev : ∀ᶠ i in atTop, M * ((1 + q / w) ^ (i + 2))⁻¹ ≤ (1 / 2 : ℝ) :=
      hdecay.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hupper : Tendsto (fun i : ℕ => 2 * ZW * (M * ((1 + q / w) ^ (i + 2))⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul (2 * ZW)
    refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (hr_pos i).le (hZbad_nonneg i))
      (hev.mono fun i hi => ?_) hupper
    have h1 := hBad_bound i
    rw [hZtot_eq i] at h1
    set α := M * ((1 + q / w) ^ (i + 2))⁻¹
    have h2 : (1 - α) * Zbad i ≤ α * (ZW * Zgood i) := by linarith
    have h3 : (1 / 2 : ℝ) * Zbad i ≤ α * (ZW * Zgood i) :=
      (mul_le_mul_of_nonneg_right (by linarith) (hZbad_nonneg i)).trans h2
    have h4 : Zbad i ≤ 2 * ZW * α * Zgood i := by linarith
    dsimp only [r]
    rw [inv_mul_le_iff₀ (hZgood_pos i)]
    linarith
  refine ⟨r, hr_pos, fun P => ?_⟩
  let PW := fun A0 => P (fun u v => connectivityEvent u v A0)
  let PJ := fun i A => P (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A)
  have hlo : ∀ i, partitionSum W q (fun _ => w) PW ≤
      r i * partitionSum (J0 W g i) q (fun _ => w) (PJ i) := by
    intro i
    rw [hsplit i P, mul_add]
    have h1 : r i * (partitionSum W q (fun _ => w) PW * Zgood i) =
        partitionSum W q (fun _ => w) PW := by
      dsimp only [r]; field_simp [(hZgood_pos i).ne']
    rw [h1]
    exact le_add_of_nonneg_right (mul_nonneg (hr_pos i).le
      (Finset.sum_nonneg fun A _ => hweight_nonneg A))
  have hhi : ∀ i, r i * partitionSum (J0 W g i) q (fun _ => w) (PJ i) ≤
      partitionSum W q (fun _ => w) PW + r i * Zbad i := by
    intro i
    rw [hsplit i P, mul_add]
    have h1 : r i * (partitionSum W q (fun _ => w) PW * Zgood i) =
        partitionSum W q (fun _ => w) PW := by
      dsimp only [r]; field_simp [(hZgood_pos i).ne']
    rw [h1]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (hr_pos i).le)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => hweight_nonneg A)
    intro A hA
    simp only [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1.1, hA.2⟩
  have hhi_lim : Tendsto (fun i => partitionSum W q (fun _ => w) PW + r i * Zbad i)
      atTop (𝓝 (partitionSum W q (fun _ => w) PW)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hratio_zero
  exact tendsto_const_nhds.squeeze hhi_lim hlo hhi

end Construction

end OMA.P_random_cluster_connectivity_positive_correlation_R3_H2

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R3.H2 := by
  classical
  open OMA.S_random_cluster_connectivity_positive_correlation
    OMA.P_random_cluster_connectivity_positive_correlation_R3_H2 in
  intro m W g hd ⟨b, hb⟩ hg q w hq hq1 hw
  let n : ℕ → ℕ := fun i => Fintype.card (VJ W g i)
  let eV : ∀ i, VJ W g i ≃ Fin (n i) := fun i => Fintype.equivFin (VJ W g i)
  let J : ∀ i, SimpleGraph (Fin (n i)) := fun i => SimpleGraph.comap (eV i).symm (J0 W g i)
  let ι : ∀ i, Fin m ↪ Fin (n i) := fun i => (ι0 W g i).trans (eV i).toEmbedding
  obtain ⟨r, hr_pos, hr_lim⟩ := J0_converges W g hq hq1 hw
  refine ⟨n, J, ι, r, hr_pos, ?_, ?_, ?_, ?_⟩
  · -- 3-regular
    intro i v
    let φ : {u // (J i).Adj v u} ≃ {u // (J0 W g i).Adj ((eV i).symm v) u} :=
      { toFun := fun ⟨u, hu⟩ => ⟨(eV i).symm u, hu⟩
        invFun := fun ⟨u, hu⟩ => ⟨eV i u, by simpa [J] using hu⟩
        left_inv := fun ⟨u, _⟩ => by ext; simp
        right_inv := fun ⟨u, _⟩ => by ext; simp }
    rw [Nat.card_congr φ, J0_regular W g hd i]
  · -- Bipartite
    intro i
    exact ⟨fun v => colJ W b g i ((eV i).symm v),
      fun u v huv => J0_bipartite W b g hb i _ _ huv⟩
  · -- Girth ≥ g
    intro i v p hp
    let φ : J i ≃g J0 W g i := ⟨(eV i).symm, fun {_ _} => Iff.rfl⟩
    let p' := p.map φ.toHom
    have hp' : p'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact hp.isTrail.edges_nodup.map (Sym2.map.injective φ.injective)
      · intro h
        dsimp [p'] at h
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons _ _ => simp [SimpleGraph.Walk.map_cons] at h
      · rw [SimpleGraph.Walk.support_map, tail_map]
        exact hp.support_nodup.map φ.injective
    have hge := J0_girth W g hg i _ p' hp'
    simpa [p'] using hge
  · -- Partition sums coincide under `eV i`
    intro P
    have hsum_eq : ∀ i,
        partitionSum (J i) q (fun _ => w)
          (fun A => P (fun u v => connectivityEvent (ι i u) (ι i v) A)) =
        partitionSum (J0 W g i) q (fun _ => w)
          (fun A => P (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A)) := by
      intro i
      let f := (eV i).toEmbedding.sym2Map
      have hJ_mem : ∀ e, e ∈ (J i).edgeSet ↔ e ∈ (J0 W g i).edgeFinset.map f := by
        intro e
        refine Sym2.inductionOn e fun x y => ?_
        simp only [SimpleGraph.mem_edgeSet, Finset.mem_map, SimpleGraph.mem_edgeFinset]
        constructor
        · intro hxy
          refine ⟨s((eV i).symm x, (eV i).symm y), hxy, ?_⟩
          change s(eV i ((eV i).symm x), eV i ((eV i).symm y)) = s(x, y)
          simp
        · rintro ⟨e', he', hfe'⟩
          refine Sym2.inductionOn e' (fun x' y' he' hfe' => ?_) he' hfe'
          change s(eV i x', eV i y') = s(x, y) at hfe'
          rw [Sym2.eq_iff] at hfe'
          rcases hfe' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [J] using he'
          · simpa [J] using he'.symm
      let φA (A : Finset (Sym2 (VJ W g i))) : spanningGraph A ≃g spanningGraph (A.map f) :=
        ⟨eV i, by
          intro x y
          simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
          change f s(x, y) ∈ A.map f ∧ eV i x ≠ eV i y ↔ s(x, y) ∈ A ∧ x ≠ y
          rw [Finset.mem_map', (eV i).injective.ne_iff]⟩
      have hreach (u v : Fin m) (A : Finset (Sym2 (VJ W g i))) :
          connectivityEvent (ι i u) (ι i v) (A.map f) ↔
          connectivityEvent (ι0 W g i u) (ι0 W g i v) A :=
        SimpleGraph.Iso.reachable_iff (φ := φA A)
      symm
      unfold partitionSum
      refine Finset.sum_bij (fun A _ => A.map f) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset, hJ_mem]
          exact Finset.map_subset_map.mpr hA.1 he
        · have hPeq : (fun u v => connectivityEvent (ι i u) (ι i v) (A.map f)) =
              (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A) := by
            funext u v; exact propext (hreach u v A)
          exact hPeq.symm ▸ hA.2
      · exact fun _ _ _ _ heq => Finset.map_inj.mp heq
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB
        have hB_map : B ⊆ (J0 W g i).edgeFinset.map f := fun e he =>
          (hJ_mem e).mp (SimpleGraph.mem_edgeFinset.mp (hB.1 he))
        obtain ⟨A, hA_sub, rfl⟩ := Finset.subset_map_iff.mp hB_map
        have hPeq : (fun u v => connectivityEvent (ι i u) (ι i v) (A.map f)) =
            (fun u v => connectivityEvent (ι0 W g i u) (ι0 W g i v) A) := by
          funext u v; exact propext (hreach u v A)
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hPeq ▸ hB.2⟩, rfl⟩
      · intro A _
        have hcc : componentCount A = componentCount (A.map f) :=
          Nat.card_congr (φA A).connectedComponentEquiv
        simp only [weight, hcc, Finset.prod_map]
    simpa only [hsum_eq] using hr_lim P
