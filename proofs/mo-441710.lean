import OMAStatements.S_mo_441710
import Mathlib

open OMA.S_mo_441710

namespace OMA.mo441710

/-- `L'` extends `L`. -/
def Ext (L L' : List ℕ) : Prop := L.length ≤ L'.length ∧ ∀ i < L.length, L'.getD i 0 = L.getD i 0

/-- `f` agrees with the finite sequence `L`. -/
def Agrees (f : ℕ → ℕ) (L : List ℕ) : Prop := ∀ i < L.length, f i = L.getD i 0

theorem ext_trans {A B C : List ℕ} (h1 : Ext A B) (h2 : Ext B C) : Ext A C :=
  ⟨h1.1.trans h2.1, fun i hi => by rw [h2.2 i (lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem fm_list {C : Set (ℕ → ℕ)} (h : FinitelyMeetable C) (L : List ℕ) :
    ∃ L' : List ℕ, Ext L L' ∧ ∀ f, Agrees f L' → f ∈ C := by
  obtain ⟨m, hm, s, hs, hC⟩ := h L.length (fun i => L.getD i 0)
  refine ⟨List.ofFn s, ⟨by simpa using hm, fun i hi => ?_⟩, fun f hf => hC f (fun i => ?_)⟩
  · have := hs ⟨i, hi⟩
    simp only [Fin.castLE_mk] at this
    rw [List.getD_eq_getElem _ _ (by simpa using lt_of_lt_of_le hi hm)]
    simpa using this
  · have := hf i (by simp)
    rw [this, List.getD_eq_getElem _ _ (by simp)]
    simp

end OMA.mo441710

open OMA.mo441710 in
theorem OMA.solution : type_of% @OMA.S_mo_441710.main := by
  intro C hC
  choose E hE hEC using fun k L => fm_list (hC k) L
  let bit : Bool → ℕ := fun b => if b then 1 else 0
  let node : (ℕ → Bool) → ℕ → List ℕ := fun x k =>
    Nat.rec [] (fun k t => E k (t ++ [bit (x k)])) k
  have node_zero : ∀ x, node x 0 = [] := fun x => rfl
  have node_succ : ∀ x k, node x (k + 1) = E k (node x k ++ [bit (x k)]) := fun x k => rfl
  have step : ∀ x k, Ext (node x k ++ [bit (x k)]) (node x (k + 1)) := fun x k => by
    rw [node_succ]; exact hE _ _
  have step' : ∀ x k, Ext (node x k) (node x (k + 1)) := fun x k => by
    refine ext_trans ⟨by simp, fun i hi => ?_⟩ (step x k)
    rw [List.getD_append _ _ _ _ hi]
  have chain : ∀ x k j, k ≤ j → Ext (node x k) (node x j) := by
    intro x k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ j _ ih => exact ext_trans ih (step' x j)
  have len : ∀ x k, k ≤ (node x k).length := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have := (step x k).1
      simp at this
      omega
  let fx : (ℕ → Bool) → ℕ → ℕ := fun x i => (node x (i + 1)).getD i 0
  have agrees : ∀ x k, Agrees (fx x) (node x k) := by
    intro x k i hi
    show (node x (i + 1)).getD i 0 = (node x k).getD i 0
    have h1 := chain x (i + 1) (max k (i + 1)) (le_max_right _ _)
    have h2 := chain x k (max k (i + 1)) (le_max_left _ _)
    rw [← h1.2 i (lt_of_lt_of_le (Nat.lt_succ_self i) (len x (i + 1))), h2.2 i hi]
  have mem : ∀ x k, fx x ∈ C k := by
    intro x k
    have := hEC k (node x k ++ [bit (x k)])
    rw [← node_succ] at this
    exact this _ (agrees x (k + 1))
  have inj : Function.Injective fx := by
    intro x y hxy
    by_contra hne
    have hex : ∃ k, x k ≠ y k := by
      by_contra h; push Not at h; exact hne (funext h)
    let k := Nat.find hex
    have hk : x k ≠ y k := Nat.find_spec hex
    have hlt : ∀ j < k, x j = y j := fun j hj => by
      have := Nat.find_min hex hj; push Not at this; exact this
    have heq : ∀ j ≤ k, node x j = node y j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => rw [node_succ, node_succ, ih (by omega), hlt j (by omega)]
    set t := node x k with ht
    have hx := step x k
    have hy := step y k
    rw [← heq k le_rfl] at hy
    have px : fx x t.length = bit (x k) := by
      rw [agrees x (k + 1) t.length (lt_of_lt_of_le (by simp [ht]) hx.1), hx.2 t.length (by simp [ht])]
      simp [ht]
    have py : fx y t.length = bit (y k) := by
      rw [agrees y (k + 1) t.length (lt_of_lt_of_le (by simp [ht]) hy.1), hy.2 t.length (by simp [ht])]
      simp [ht]
    have : bit (x k) = bit (y k) := by rw [← px, ← py, hxy]
    revert this hk
    cases x k <;> cases y k <;> simp [bit]
  refine ⟨⟨fx (fun _ => true), Set.mem_iInter.mpr (mem _)⟩, ?_⟩
  apply le_antisymm
  · exact Cardinal.mk_subtype_le _
  · have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk {f : ℕ → ℕ // ∀ i, f ∈ C i} :=
      Cardinal.mk_le_of_injective (f := fun x => (⟨fx x, mem x⟩ : {f : ℕ → ℕ // ∀ i, f ∈ C i}))
        (fun a b h => inj (congrArg Subtype.val h))
    have h2 : Cardinal.mk (ℕ → ℕ) = Cardinal.mk (ℕ → Bool) := by
      simp [Cardinal.power_self_eq le_rfl]
    rw [h2]; exact h1
