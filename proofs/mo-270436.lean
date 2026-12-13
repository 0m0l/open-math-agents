import OMAStatements.S_mo_270436
import Mathlib

namespace OMA.H270436
open OMA.S_mo_270436

variable {G : Type} [Group G]

def extT (n : ℕ) (r : Fin n → Fin n → Bool) : ℕ → ℕ → Bool :=
  fun a b ↦ if h : a < n ∧ b < n then r ⟨a, h.1⟩ ⟨b, h.2⟩ else false

lemma restr_extT (n : ℕ) (r : Fin n → Fin n → Bool) :
    (fun i j : Fin n ↦ extT n r i j) = r := by
  funext i j; simp [extT, i.2, j.2]

def CC (w : ℕ → G) (n : ℕ) : Set (ℕ → ℕ → Bool) := {R | Good w n (fun i j : Fin n ↦ R i j)}

lemma good_succ (w : ℕ → G) (n : ℕ) (R : ℕ → ℕ → Bool)
    (h : Good w (n + 1) (fun i j : Fin (n + 1) ↦ R i j)) : Good w n (fun i j : Fin n ↦ R i j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_, fun i j k l ↦ ?_⟩
  · simpa using h1 i.castSucc j.castSucc
  · simpa using h2 i.castSucc j.castSucc
  · simpa using h3 i.castSucc j.castSucc k.castSucc
  · simpa using h4 i.castSucc j.castSucc k.castSucc l.castSucc

lemma CC_closed (w : ℕ → G) (n : ℕ) : IsClosed (CC w n) := by
  have hc : Continuous (fun (R : ℕ → ℕ → Bool) (i j : Fin n) ↦ R i j) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply (j : ℕ)).comp (continuous_apply (i : ℕ))
  exact (isClosed_discrete {r : Fin n → Fin n → Bool | Good w n r}).preimage hc

lemma exists_R (w : ℕ → G) (hall : ∀ n, ∃ r, Good w n r) :
    ∃ R : ℕ → ℕ → Bool, ∀ n, Good w n (fun i j : Fin n ↦ R i j) := by
  obtain ⟨R, hR⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (CC w)
    (fun n R hR ↦ good_succ w n R hR)
    (fun n ↦ by
      obtain ⟨r, hr⟩ := hall n
      refine ⟨extT n r, ?_⟩
      show Good w n (fun i j : Fin n ↦ extT n r i j)
      rw [restr_extT]; exact hr)
    (CC_closed w 0).isCompact (CC_closed w)
  exact ⟨R, fun n ↦ Set.mem_iInter.1 hR n⟩

section
variable {w : ℕ → G} {R : ℕ → ℕ → Bool} (hR : ∀ n, Good w n (fun i j : Fin n ↦ R i j))
include hR

lemma R_inv (i j k l : ℕ) (h : (w i)⁻¹ * w j = (w k)⁻¹ * w l) : R i j = R k l := by
  have := (hR (i + j + k + l + 1)).2.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ ⟨l, by omega⟩ h
  simpa using this

lemma R_total (i j : ℕ) : R i j = true ∨ R j i = true := by
  have := (hR (i + j + 1)).2.1 ⟨i, by omega⟩ ⟨j, by omega⟩
  simpa using this

lemma R_trans (i j k : ℕ) (h1 : R i j = true) (h2 : R j k = true) : R i k = true := by
  have := (hR (i + j + k + 1)).2.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ h1 h2
  simpa using this

lemma R_antisymm (i j : ℕ) : (R i j = true ∧ R j i = true) ↔ w i = w j := by
  have := (hR (i + j + 1)).1 ⟨i, by omega⟩ ⟨j, by omega⟩
  simpa using this

end

lemma lo_of (w : ℕ → G) (hw : Function.Surjective w) (R : ℕ → ℕ → Bool)
    (hR : ∀ n, Good w n (fun i j : Fin n ↦ R i j)) : LO G := by
  classical
  set idx := Function.surjInv hw with hidxd
  have hidx : ∀ a, w (idx a) = a := Function.surjInv_eq hw
  let o : LinearOrder G :=
    { le := fun a b ↦ R (idx a) (idx b) = true
      le_refl := fun a ↦ by
        rcases R_total hR (idx a) (idx a) with h | h <;> exact h
      le_trans := fun a b c h1 h2 ↦ R_trans hR _ _ _ h1 h2
      le_antisymm := fun a b h1 h2 ↦ by
        have := (R_antisymm hR (idx a) (idx b)).1 ⟨h1, h2⟩
        rwa [hidx, hidx] at this
      le_total := fun a b ↦ R_total hR (idx a) (idx b)
      toDecidableLE := Classical.decRel _ }
  refine ⟨o, fun a b c hbc ↦ ?_⟩
  show R (idx (a * b)) (idx (a * c)) = true
  have hbc' : R (idx b) (idx c) = true := hbc
  rw [R_inv hR (idx (a * b)) (idx (a * c)) (idx b) (idx c) (by
    rw [hidx, hidx, hidx, hidx, mul_inv_rev, mul_assoc, inv_mul_cancel_left])]
  exact hbc'

lemma good_of_lo [DecidableEq G] (w : ℕ → G) (o : LinearOrder G)
    (ho : ∀ a b c : G, o.le b c → o.le (a * b) (a * c)) (n : ℕ) :
    ∃ r, Good w n r := by
  letI := o
  have key : ∀ x y : G, x ≤ y ↔ 1 ≤ x⁻¹ * y := by
    intro x y
    constructor
    · intro h
      have := ho x⁻¹ x y h
      rwa [inv_mul_cancel] at this
    · intro h
      have := ho x 1 (x⁻¹ * y) h
      rwa [mul_one, mul_inv_cancel_left] at this
  refine ⟨fun i j ↦ decide (w i ≤ w j), ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
    · intro h; rw [h]; exact ⟨le_rfl, le_rfl⟩
  · intro i j
    simp only [decide_eq_true_eq]
    exact le_total _ _
  · intro i j k
    simp only [decide_eq_true_eq]
    exact le_trans
  · intro i j k l h
    simp only [decide_eq_decide]
    rw [key, key (w k), h]

end OMA.H270436

open OMA.S_mo_270436 in
theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  constructor
  · intro hno
    by_contra hcon
    push_neg at hcon
    have hall : ∀ n, ∃ r, Good w n r := by
      intro n
      have := hcon n
      simp only [rejects, decide_eq_true_eq, not_not, Bool.not_eq_true, decide_eq_false_iff_not] at this
      exact this
    obtain ⟨R, hR⟩ := OMA.H270436.exists_R w hall
    exact hno (OMA.H270436.lo_of w hw R hR)
  · rintro ⟨n, hn⟩ ⟨o, ho⟩
    simp only [rejects, decide_eq_true_eq] at hn
    exact hn (OMA.H270436.good_of_lo w o ho n)
