import OMAStatements.S_mo_176798
import Mathlib
-- Credit: @pankajarm

namespace OMA.X176w2A

def succE : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

noncomputable def tl (s : Finset ℕ) : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)

lemma mem_tl (s : Finset ℕ) (i : ℕ) : i ∈ tl s ↔ i + 1 ∈ s := by
  simp [tl]

lemma decomp (s : Finset ℕ) :
    s = if 0 ∈ s then insert 0 ((tl s).map succE) else (tl s).map succE := by
  ext i
  split_ifs with h
  · rcases i with _ | i
    · simp [h]
    · simp [succE, mem_tl]
  · rcases i with _ | i
    · simp [h, succE]
    · simp [succE, mem_tl]

lemma sum_map_succ {R : Type*} [Ring R] (x : R) (t : Finset ℕ) :
    ∑ i ∈ t.map succE, x ^ i = x * ∑ i ∈ t, x ^ i := by
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [succE, pow_succ']

lemma zero_nmem (t : Finset ℕ) : (0 : ℕ) ∉ t.map succE := by
  simp [succE]

lemma F_decomp {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    ∑ i ∈ s, x ^ i = (if 0 ∈ s then 1 else 0) + x * ∑ i ∈ tl s, x ^ i := by
  conv_lhs => rw [decomp s]
  split_ifs with h
  · rw [Finset.sum_insert (zero_nmem _), sum_map_succ, pow_zero]
  · rw [sum_map_succ, zero_add]

lemma tl_sub (s : Finset ℕ) (N : ℕ) (h : s ⊆ Finset.range (N + 1)) :
    tl s ⊆ Finset.range N := by
  intro i hi
  rw [mem_tl] at hi
  have := h hi
  simp at this ⊢; omega

lemma ext_tl (s t : Finset ℕ) (h0 : (0 ∈ s ↔ 0 ∈ t)) (h1 : tl s = tl t) : s = t := by
  rw [decomp s, decomp t, h1]
  by_cases hs : 0 ∈ s
  · have ht : 0 ∈ t := h0.mp hs
    simp [hs, ht]
  · have ht : 0 ∉ t := fun ht => hs (h0.mpr ht)
    simp [hs, ht]

lemma inj_aux : ∀ N : ℕ, ∀ s t : Finset ℕ, s ⊆ Finset.range N → t ⊆ Finset.range N →
    ∑ i ∈ s, (-2 : ℤ) ^ i = ∑ i ∈ t, (-2 : ℤ) ^ i → s = t := by
  intro N
  induction N with
  | zero =>
    intro s t hs ht _
    have h1 : s = ∅ := by
      ext i; constructor
      · intro hi; have := hs hi; simp at this
      · simp
    have h2 : t = ∅ := by
      ext i; constructor
      · intro hi; have := ht hi; simp at this
      · simp
    rw [h1, h2]
  | succ N ih =>
    intro s t hs ht hst
    rw [F_decomp, F_decomp (s := t)] at hst
    have h0 : (0 ∈ s ↔ 0 ∈ t) := by
      by_cases a : 0 ∈ s <;> by_cases b : 0 ∈ t <;> simp only [a, b, if_true, if_false] at hst ⊢
      · omega
      · omega
    apply ext_tl s t h0
    apply ih _ _ (tl_sub s N hs) (tl_sub t N ht)
    have h0' : (if 0 ∈ s then (1 : ℤ) else 0) = if 0 ∈ t then 1 else 0 := by
      by_cases a : 0 ∈ s
      · simp [a, h0.mp a]
      · have b : 0 ∉ t := fun b => a (h0.mpr b)
        simp [a, b]
    rw [h0'] at hst
    have := add_left_cancel hst
    linarith

lemma sub_range (s : Finset ℕ) : ∃ N, s ⊆ Finset.range N := by
  refine ⟨s.sup id + 1, fun i hi => ?_⟩
  have : i ≤ s.sup id := Finset.le_sup (f := id) hi
  simp; omega

lemma inj_neg2 : Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, (-2 : ℤ) ^ i) := by
  intro s t h
  obtain ⟨N1, h1⟩ := sub_range s
  obtain ⟨N2, h2⟩ := sub_range t
  refine inj_aux (N1 + N2) s t (fun i hi => ?_) (fun i hi => ?_) h
  · have := h1 hi; simp at this ⊢; omega
  · have := h2 hi; simp at this ⊢; omega

lemma surj_aux : ∀ k : ℕ, ∀ n : ℤ, -(k : ℤ) ≤ n → n ≤ k →
    ∃ s : Finset ℕ, ∑ i ∈ s, (-2 : ℤ) ^ i = n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hn1 hn2
    by_cases hsmall : -1 ≤ n ∧ n ≤ 1
    · have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      rcases this with h | h | h
      · refine ⟨{0, 1}, ?_⟩; subst h; decide
      · exact ⟨∅, by simp [h]⟩
      · exact ⟨{0}, by simp [h]⟩
    · have hk : 2 ≤ k := by omega
      obtain ⟨t, ht⟩ := ih (k - 1) (by omega) ((n % 2 - n) / 2) (by omega) (by omega)
      by_cases hr : n % 2 = 1
      · refine ⟨insert 0 (t.map succE), ?_⟩
        rw [Finset.sum_insert (zero_nmem _), sum_map_succ, ht]
        omega
      · refine ⟨t.map succE, ?_⟩
        rw [sum_map_succ, ht]
        omega

lemma bij_neg2 : OMA.S_mo_176798.IsSGenerator (-2 : ℤ) := by
  refine ⟨inj_neg2, fun n => ?_⟩
  exact surj_aux n.natAbs n (by omega) (by omega)

/-- c i = sum of (-2)^j for j < i. -/
def cc (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, (-2 : ℤ) ^ j

lemma three_cc (i : ℕ) : 3 * cc i = 1 - (-2) ^ i := by
  induction i with
  | zero => simp [cc]
  | succ i ih =>
    simp only [cc, Finset.sum_range_succ] at ih ⊢
    rw [pow_succ]; linarith

lemma key_comm {R : Type*} [CommRing R] (x : R)
    (hb : Function.Bijective (fun s : Finset ℕ => ∑ i ∈ s, x ^ i))
    (h : 1 + 1 = x + x ^ 2) : x = -2 := by
  have hpow0 : ∀ i : ℕ, x ^ i = (((-2 : ℤ) ^ i : ℤ) : R) + ((cc i : ℤ) : R) * (x + 2) := by
    intro i
    induction i with
    | zero => simp [cc]
    | succ i ih =>
      rw [pow_succ, ih]
      have hc : cc (i + 1) = cc i + (-2) ^ i := by simp only [cc, Finset.sum_range_succ]
      rw [hc]
      push_cast
      linear_combination (-((cc i : ℤ) : R)) * h
  obtain ⟨y, hy⟩ : ∃ y : R, y = x + 2 := ⟨_, rfl⟩
  have hyy : y * y = 3 * y := by rw [hy]; linear_combination -h
  have hpow : ∀ i : ℕ, x ^ i = (((-2 : ℤ) ^ i : ℤ) : R) + ((cc i : ℤ) : R) * y := by
    intro i; rw [hy]; exact hpow0 i
  have hF : ∀ s : Finset ℕ, ∑ i ∈ s, x ^ i =
      (((∑ i ∈ s, (-2 : ℤ) ^ i) : ℤ) : R) + (((∑ i ∈ s, cc i) : ℤ) : R) * y := by
    intro s
    rw [Finset.sum_congr rfl (fun i _ => hpow i)]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hAC : ∀ s : Finset ℕ, (∑ i ∈ s, (-2 : ℤ) ^ i) + 3 * (∑ i ∈ s, cc i) = s.card := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [three_cc]; ring
  obtain ⟨s, hs⟩ := hb.2 (-y)
  simp only at hs
  by_cases hse : s = ∅
  · rw [hse] at hs
    simp at hs
    rw [hy] at hs
    linear_combination hs
  · exfalso
    set A := ∑ i ∈ s, (-2 : ℤ) ^ i with hA
    set C := ∑ i ∈ s, cc i with hC
    have hA0 : A ≠ 0 := by
      intro hA0
      apply hse
      apply inj_neg2
      simp only
      rw [← hA, hA0]; simp
    have e1 : (A : R) + ((C : R) + 1) * y = 0 := by
      rw [hF] at hs; push_cast; linear_combination hs
    set m : ℤ := s.card + 3 with hm
    have hm0 : 0 < m := by rw [hm]; positivity
    have e2 : (m : R) * y = 0 := by
      have : (m : ℤ) = A + 3 * (C + 1) := by rw [hm, ← hAC s]; ring
      rw [this]; push_cast
      linear_combination y * e1 - ((C : R) + 1) * hyy
    set N : ℤ := A * m with hN
    have hN0 : N ≠ 0 := mul_ne_zero hA0 hm0.ne'
    have e3 : (N : R) = 0 := by
      rw [hN]; push_cast
      linear_combination (m : R) * e1 - ((C : R) + 1) * e2
    -- R is finite
    have hcast : ∀ (a M : ℤ), (M : R) = 0 → (a : R) = ((a % M : ℤ) : R) := by
      intro a M hM
      conv_lhs => rw [← Int.emod_add_mul_ediv a M]
      push_cast; rw [hM]; ring
    have hfin : (Set.univ : Set R) ⊆
        (fun p : ℤ × ℤ => (p.1 : R) + (p.2 : R) * y) '' (Set.Ico 0 |N| ×ˢ Set.Ico 0 m) := by
      intro r _
      obtain ⟨t, ht⟩ := hb.2 r
      simp only at ht
      refine ⟨((∑ i ∈ t, (-2 : ℤ) ^ i) % N, (∑ i ∈ t, cc i) % m), ?_, ?_⟩
      · refine ⟨⟨Int.emod_nonneg _ hN0, Int.emod_lt_abs _ hN0⟩,
          ⟨Int.emod_nonneg _ hm0.ne', ?_⟩⟩
        have := Int.emod_lt_abs (∑ i ∈ t, cc i) hm0.ne'
        rwa [abs_of_pos hm0] at this
      · simp only
        rw [← hcast _ _ e3, ← ht, hF]
        congr 1
        conv_rhs => rw [← Int.emod_add_mul_ediv (∑ i ∈ t, cc i) m]
        push_cast
        linear_combination (-(((∑ i ∈ t, cc i) / m : ℤ) : R)) * e2
    have hfinite : (Set.univ : Set R).Finite :=
      Set.Finite.subset (Set.Finite.image _ ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _))) hfin
    have : Finite R := Set.finite_univ_iff.mp hfinite
    have : Infinite R := Infinite.of_injective _ hb.1
    exact not_finite R

lemma comm_of {R : Type*} [Ring R] (x : R)
    (hb : Function.Bijective (fun s : Finset ℕ => ∑ i ∈ s, x ^ i)) :
    ∀ a b : R, a * b = b * a := by
  intro a b
  obtain ⟨s, rfl⟩ := hb.2 a
  obtain ⟨t, rfl⟩ := hb.2 b
  simp only
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact (Commute.pow_pow_self x j i).eq

lemma part3 (R : Type*) [Ring R] (x : R) (hb : OMA.S_mo_176798.IsSGenerator x)
    (h : 1 + 1 = x + x ^ 2) : ∃ e : ℤ ≃+* R, e (-2) = x := by
  have hc := comm_of x hb
  have hx : x = -2 := by
    letI : CommRing R := { (inferInstance : Ring R) with mul_comm := hc }
    exact key_comm x hb h
  have hcastF : ∀ s : Finset ℕ, (((∑ i ∈ s, (-2 : ℤ) ^ i) : ℤ) : R) = ∑ i ∈ s, x ^ i := by
    intro s; rw [hx]; push_cast; rfl
  have hbij : Function.Bijective (Int.castRingHom R) := by
    constructor
    · intro a b hab
      obtain ⟨s, rfl⟩ := bij_neg2.2 a
      obtain ⟨t, rfl⟩ := bij_neg2.2 b
      simp only [eq_intCast] at hab
      rw [hcastF, hcastF] at hab
      rw [hb.1 hab]
    · intro r
      obtain ⟨s, rfl⟩ := hb.2 r
      exact ⟨_, by simp only [eq_intCast]; exact hcastF s⟩
  refine ⟨RingEquiv.ofBijective _ hbij, ?_⟩
  simp [hx]

end OMA.X176w2A

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  refine ⟨OMA.X176w2A.bij_neg2, by norm_num, ?_⟩
  intro R _ x hb h
  exact OMA.X176w2A.part3 R x hb h
