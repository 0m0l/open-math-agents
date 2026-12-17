import OMAStatements.S_mo_483168

open OMA.S_mo_483168

namespace OMA.P_mo_483168

def S : Finset ℤ := {-1, 0, 1}

noncomputable def A (k n : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => S).filter fun v => ∑ i, v i ^ 2 = (n : ℤ)

def g : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => g k 0
  | k + 1, n + 1 => g k (n + 1) + 2 * g k n

lemma r_eq_card_A (k n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) : r k n = (A k n).card := by
  unfold r A
  congr 1
  ext v
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, S,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsum⟩
    refine ⟨fun i => ?_, hsum⟩
    have hle : v i ^ 2 ≤ ∑ j : Fin k, v j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have h3 : v i ^ 2 ≤ 3 := by omega
    have hlo : -1 ≤ v i := by nlinarith
    have hhi : v i ≤ 1 := by nlinarith
    omega
  · rintro ⟨hv, hsum⟩
    refine ⟨fun i => ?_, hsum⟩
    rcases hv i with h | h | h <;> omega

lemma card_filter_head (k n m : ℕ) (c : ℤ) (hc : c ∈ S) (hcm : c ^ 2 + (m : ℤ) = (n : ℤ)) :
    ((A (k + 1) n).filter fun v => v 0 = c).card = (A k m).card := by
  refine Finset.card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, A, Fintype.mem_piFinset] at hv ⊢
    rcases hv with ⟨⟨hvS, hsum⟩, hv0⟩
    refine ⟨fun i => hvS i.succ, ?_⟩
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.tail]
    rw [hv0] at hsum
    omega
  · intro v₁ hv₁ v₂ hv₂ htail
    simp only [Finset.mem_filter] at hv₁ hv₂
    funext i
    refine Fin.cases ?_ (fun j => congr_fun htail j) i
    rw [hv₁.2, hv₂.2]
  · intro w hw
    simp only [A, Finset.mem_filter, Fintype.mem_piFinset] at hw
    refine ⟨Fin.cons c w, ?_, by simp⟩
    simp only [Finset.mem_filter, A, Fintype.mem_piFinset, Fin.cons_zero, and_true]
    refine ⟨fun i => Fin.cases hc (fun j => hw.1 j) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

lemma card_A_zero (n : ℕ) : (A 0 n).card = g 0 n := by
  cases n with
  | zero =>
    have hA : A 0 0 = Finset.univ := by
      ext v
      simp [A]
    rw [hA, Finset.card_univ, Fintype.card_unique]
    rfl
  | succ n =>
    have hA : A 0 (n + 1) = ∅ := by
      ext v
      simp only [A, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      omega
    rw [hA, Finset.card_empty]
    rfl

lemma card_A_succ_zero (k : ℕ) : (A (k + 1) 0).card = (A k 0).card := by
  have hfilt : A (k + 1) 0 = (A (k + 1) 0).filter fun v => v 0 = 0 := by
    ext v
    simp only [Finset.mem_filter, iff_self_and]
    intro hv
    simp only [A, Finset.mem_filter] at hv
    have hsum := hv.2
    rw [Fin.sum_univ_succ] at hsum
    have hrest : 0 ≤ ∑ i : Fin k, v i.succ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0 : v 0 ^ 2 = 0 := by have := sq_nonneg (v 0); omega
    exact sq_eq_zero_iff.mp h0
  rw [hfilt]
  exact card_filter_head k 0 0 0 (by simp [S]) (by norm_num)

lemma card_A_succ_succ (k n : ℕ) : (A (k + 1) (n + 1)).card = (A k (n + 1)).card + 2 * (A k n).card := by
  have hpart : A (k + 1) (n + 1) =
      ((A (k + 1) (n + 1)).filter fun v => v 0 = 0) ∪
      (((A (k + 1) (n + 1)).filter fun v => v 0 = 1) ∪
       ((A (k + 1) (n + 1)).filter fun v => v 0 = -1)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hv0 : v 0 ∈ S := by
        simp only [A, Finset.mem_filter, Fintype.mem_piFinset] at hv
        exact hv.1 0
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv0
      rcases hv0 with h | h | h
      · exact Or.inr (Or.inr ⟨hv, h⟩)
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr (Or.inl ⟨hv, h⟩)
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hd1 : Disjoint ((A (k + 1) (n + 1)).filter fun v => v 0 = 1)
      ((A (k + 1) (n + 1)).filter fun v => v 0 = -1) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  have hd0 : Disjoint ((A (k + 1) (n + 1)).filter fun v => v 0 = 0)
      (((A (k + 1) (n + 1)).filter fun v => v 0 = 1) ∪
       ((A (k + 1) (n + 1)).filter fun v => v 0 = -1)) := by
    rw [Finset.disjoint_union_right]
    constructor <;> (rw [Finset.disjoint_filter]; intro v _ h1 h2; omega)
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1]
  rw [card_filter_head k (n + 1) (n + 1) 0 (by simp [S]) (by norm_num)]
  rw [card_filter_head k (n + 1) n 1 (by simp [S]) (by push_cast; ring)]
  rw [card_filter_head k (n + 1) n (-1) (by simp [S]) (by push_cast; ring)]
  ring

lemma card_A_eq_g (k n : ℕ) : (A k n).card = g k n := by
  induction k generalizing n with
  | zero => exact card_A_zero n
  | succ k ih =>
    cases n with
    | zero =>
      rw [card_A_succ_zero, ih 0]
      rfl
    | succ n =>
      rw [card_A_succ_succ, ih (n + 1), ih n]
      rfl

end OMA.P_mo_483168

theorem OMA.solution : type_of% @OMA.S_mo_483168.main := by
  intro h
  have h3 := h 3 (by omega) 3 (by omega)
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide)] at h3
  have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hm3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have hr3 : r 12 3 = 1760 := by
    rw [OMA.P_mo_483168.r_eq_card_A 12 3 (by omega) (by omega), OMA.P_mo_483168.card_A_eq_g]
    rfl
  have hr1 : r 12 1 = 24 := by
    rw [OMA.P_mo_483168.r_eq_card_A 12 1 (by omega) (by omega), OMA.P_mo_483168.card_A_eq_g]
    rfl
  norm_num [hm1, hm3, hr3, hr1] at h3
