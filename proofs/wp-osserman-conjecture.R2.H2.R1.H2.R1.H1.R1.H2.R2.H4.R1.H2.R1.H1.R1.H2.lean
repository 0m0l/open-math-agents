import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Opposite
open scoped Simplicial BigOperators

noncomputable section

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2

def removeParity {m : ℕ} (s : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  s.filter fun v => (v.val + (s.sort (· ≤ ·)).idxOf v) % 2 = p

def face {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

def faceValue {X : SSet.{0}} {d m : ℕ} (c : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) : ZMod 2 :=
  if h : s.card = d + 1 then c (X.map (face s h).op x) else 0

/-- The parity-split face formula for the cup of index r + s - m. -/
def cupValue {X : SSet.{0}} {r s m : ℕ} (a : X _⦋r⦌ → ZMod 2)
    (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) : ZMod 2 :=
  if m ≤ r + s then
    ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
      faceValue a (Finset.univ \ removeParity u 0) x *
        faceValue b (Finset.univ \ removeParity u 1) x
  else 0

/-- The bar simplicial set of the additive group of order two, written as
vertex labels modulo common translation with the first label fixed at zero. -/
def bar : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id A := by
    ext v i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v i
    dsimp
    abel

def generator (d : ℕ) : bar _⦋d⦌ :=
  ⟨fun j => (j.val : ZMod 2), by simp⟩

lemma generator_succ_ne (d : ℕ) (i : Fin d) :
    (generator d).val i.castSucc ≠ (generator d).val i.succ := by
  change (i.val : ZMod 2) ≠ ((i.val + 1 : ℕ) : ZMod 2)
  simp

lemma eq_generator_of_adjacent (d : ℕ) (v : bar _⦋d⦌)
    (h : ∀ i : Fin d, v.val i.castSucc ≠ v.val i.succ) : v = generator d := by
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact v.property
  | succ i hi =>
    have hne := h i
    have hg := generator_succ_ne d i
    change v.val i.castSucc = (generator d).val i.castSucc at hi
    rw [hi] at hne
    exact (show ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z by decide) _ _ _ hne hg

lemma bar_degenerate_iff_adjacent (d : ℕ) (v : bar _⦋d + 1⦌) :
    v ∈ bar.degenerate (d + 1) ↔ ∃ i : Fin (d + 1), v.val i.castSucc = v.val i.succ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    change u.val (i.predAbove i.castSucc) - _ = u.val (i.predAbove i.succ) - _
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · rintro ⟨i, hi⟩
    refine ⟨i, bar.δ i.castSucc v, ?_⟩
    apply Subtype.ext
    funext j
    change (v.val (i.castSucc.succAbove (i.predAbove j)) - _) -
      (v.val (i.castSucc.succAbove (i.predAbove 0)) - _) = v.val j
    rw [sub_sub_sub_cancel_right]
    have h0 : v.val (i.castSucc.succAbove (i.predAbove 0)) = 0 := by
      by_cases hz : (0 : Fin (d + 2)) = i.castSucc
      · have hz' := congrArg (fun j => i.castSucc.succAbove (i.predAbove j)) hz
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hz'
        rw [hz', ← hi]
        exact (congrArg v.val hz.symm).trans v.property
      · rw [Fin.succAbove_predAbove hz]
        exact v.property
    rw [h0, sub_zero]
    by_cases h₁ : j = i.castSucc
    · subst j
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
    · rw [Fin.succAbove_predAbove h₁]

lemma generator_nondegenerate (d : ℕ) : generator d ∈ bar.nonDegenerate d := by
  cases d with
  | zero => simp
  | succ d =>
    by_contra h
    obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent d _).1
      ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h)
    exact generator_succ_ne _ i hi

lemma eq_generator_of_nondegenerate {d : ℕ} {v : bar _⦋d⦌} (h : v ∈ bar.nonDegenerate d) :
    v = generator d := by
  apply eq_generator_of_adjacent
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    intro i hi
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
      ((bar_degenerate_iff_adjacent d v).2 ⟨i, hi⟩) h

def barValues (d : ℕ) (x : bar _⦋d⦌) : ZMod 2 := by
  classical
  exact if x = generator d then 1 else 0

lemma adj_rank {m k : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = k)
    (i : Fin m) (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    ((u.orderIsoOfFin h).symm ⟨i.castSucc, h₀⟩).val + 1 =
      ((u.orderIsoOfFin h).symm ⟨i.succ, h₁⟩).val := by
  let e := u.orderIsoOfFin h
  let a := e.symm ⟨i.castSucc, h₀⟩
  let b := e.symm ⟨i.succ, h₁⟩
  have hab : a < b := e.symm.strictMono Fin.castSucc_lt_succ
  change a.val + 1 = b.val
  by_contra he
  have hgap : a.val + 1 < b.val := by omega
  let c : Fin k := ⟨a.val + 1, hgap.trans b.isLt⟩
  have ha : (e a).val = i.castSucc := congrArg Subtype.val (e.apply_symm_apply _)
  have hb : (e b).val = i.succ := congrArg Subtype.val (e.apply_symm_apply _)
  have hc₀ : a < c := by change a.val < a.val + 1; omega
  have hc₁ : c < b := hgap
  have hl : (e a).val < (e c).val := e.strictMono hc₀
  have hr : (e c).val < (e b).val := e.strictMono hc₁
  rw [ha] at hl
  rw [hb] at hr
  change i.val < (e c).val.val at hl
  change (e c).val.val < i.val + 1 at hr
  omega

lemma normalized_face_zero_of_repeat {d m : ℕ} (x : bar _⦋m⦌)
    (i : Fin m) (hx : x.val i.castSucc = x.val i.succ)
    (u : Finset (Fin (m + 1))) (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    faceValue (barValues d) u x = 0 := by
  unfold faceValue
  split
  next h =>
    let e := u.orderIsoOfFin h
    let a := e.symm ⟨i.castSucc, h₀⟩
    let b := e.symm ⟨i.succ, h₁⟩
    have he : a.val + 1 = b.val := adj_rank u h i h₀ h₁
    let c : Fin d := ⟨a.val, by omega⟩
    have ha : (u.orderEmbOfFin h) c.castSucc = i.castSucc :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have hb : (u.orderEmbOfFin h) c.succ = i.succ := by
      have eq : c.succ = b := Fin.ext he
      rw [eq]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hh : (bar.map (face u h).op x).val c.castSucc =
        (bar.map (face u h).op x).val c.succ := by
      change x.val ((u.orderEmbOfFin h) c.castSucc) - _ =
        x.val ((u.orderEmbOfFin h) c.succ) - _
      rw [ha, hb, hx]
    exact if_neg (fun hgen => generator_succ_ne d c (by simpa only [hgen] using hh))
  · rfl

lemma repeat_same_parity {m : ℕ} (u : Finset (Fin (m + 1))) (i : Fin m)
    (h₀ : i.castSucc ∈ u) (h₁ : i.succ ∈ u) :
    (i.castSucc.val + (u.sort (· ≤ ·)).idxOf i.castSucc) % 2 =
      (i.succ.val + (u.sort (· ≤ ·)).idxOf i.succ) % 2 := by
  have hr := adj_rank u rfl i h₀ h₁
  rw [Finset.orderIsoOfFin_symm_apply, Finset.orderIsoOfFin_symm_apply] at hr
  change (u.sort (· ≤ ·)).idxOf i.castSucc + 1 = (u.sort (· ≤ ·)).idxOf i.succ at hr
  change (i.val + _) % 2 = (i.val + 1 + _) % 2
  omega

lemma bar_square_zero_of_degenerate (d : ℕ) (x : bar _⦋d + 2⦌) (hx : x ≠ generator (d + 2)) :
    cupValue (barValues d) (barValues d) x = 0 := by
  have hd : x ∈ bar.degenerate (d + 2) := by
    apply (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2
    exact fun h => hx (eq_generator_of_nondegenerate h)
  obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent (d + 1) x).1 hd
  unfold cupValue
  split
  next h =>
    apply Finset.sum_eq_zero
    intro u _
    by_contra hm
    have used (p : ℕ)
        (hne : faceValue (barValues d) (Finset.univ \ removeParity u p) x ≠ 0) :
        i.castSucc ∈ removeParity u p ∨ i.succ ∈ removeParity u p := by
      by_contra! hn
      exact hne (normalized_face_zero_of_repeat (d := d) x i hi _
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn.1⟩)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn.2⟩))
    obtain h₀ | h₀ := used 0 (fun h => hm (by rw [h, zero_mul]))
    all_goals obtain h₁ | h₁ := used 1 (fun h => hm (by rw [h, mul_zero]))
    all_goals rw [removeParity, Finset.mem_filter] at h₀ h₁
    · omega
    · have hr := repeat_same_parity u i h₀.1 h₁.1
      omega
    · have hr := repeat_same_parity u i h₁.1 h₀.1
      omega
    · omega
  · rfl

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1.H2 := by
  intro d x hx
  exact OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2.bar_square_zero_of_degenerate d x hx
