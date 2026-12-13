import OMAStatements.S_oeis_a085800
import Mathlib.LinearAlgebra.Vandermonde

-- Reduction of OEIS A085800.
-- Credit: @nixhound

namespace OMA.R_oeis_a085800_R2
open Finset MvPolynomial OMA.S_oeis_a085800
theorem Vdet (n : ℕ) :
    (∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) = (Matrix.vandermonde (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))).det := by
  rw [Matrix.det_vandermonde]
  simp only [neg_sub_neg]
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  simp only [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]

theorem Vswap {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    rename (Equiv.swap i j) ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2))) = - (∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) := by
  rw [Vdet, AlgHom.map_det]
  let M := Matrix.vandermonde (fun t : Fin n => -(X t : MvPolynomial (Fin n) ℤ))
  have he : M.map (rename (Equiv.swap i j)) = M.submatrix (Equiv.swap i j) id := by
    ext a b
    simp [M, Matrix.vandermonde, Matrix.map_apply]
  change (M.map (rename (Equiv.swap i j))).det = -M.det
  rw [he, Matrix.det_permute]
  simp [Equiv.Perm.sign_swap h]

theorem powersPerm {n : ℕ} (c : Multiset ℕ) (e : Equiv.Perm (Fin n)) :
    rename e ((c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sum,
      map_pow, rename_X] at *
    rw [ih, Equiv.sum_comp e (fun t => (X t : MvPolynomial (Fin n) ℤ)^r)]

theorem collision {n : ℕ} (c : Multiset ℕ) (d : Fin n →₀ ℕ)
    (i j : Fin n) (h : i ≠ j) (he : d i = d j) :
    coeff d ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0 := by
  let e := Equiv.swap i j
  have stable : d.embDomain e.toEmbedding = d := by
    ext k
    obtain ⟨k,rfl⟩ := e.surjective k
    change (d.embDomain e.toEmbedding) (e.toEmbedding k) = d (e k)
    rw [Finsupp.embDomain_apply_self]
    by_cases hki : k = i
    · subst k; simpa [e] using he
    by_cases hkj : k = j
    · subst k; simpa [e] using he.symm
    simp [e, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have H := coeff_rename_embDomain e.toEmbedding ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) d
  rw [stable] at H
  change coeff d (rename e ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod)) = _ at H
  rw [map_mul, powersPerm, show rename e ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2))) = - (∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) from Vswap i j h,
    neg_mul, coeff_neg] at H
  omega
theorem remove_cycle {n : ℕ} (d : Fin n →₀ ℕ) (r : ℕ) (c : Multiset ℕ)
    (h : ∀ i, r ≤ d i → coeff (d-Finsupp.single i r) ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0) :
    coeff d ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        ((r ::ₘ c).map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0 := by
  have he : (∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        ((r ::ₘ c).map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod = ∑ i : Fin n, ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) * X i^r := by
    simp [Finset.mul_sum,Finset.sum_mul,mul_comm,mul_assoc]
  rw [he,coeff_sum]
  apply sum_eq_zero
  intro i _
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  split_ifs with hs
  · have hi := hs i
    simp at hi
    simp [h i hi]
  · rfl

theorem collide_shift {n : ℕ} (d : Fin n →₀ ℕ) (r : ℕ) (c : Multiset ℕ)
    (i j : Fin n) (hj : i ≠ j) (hij : d i-r = d j) :
    coeff (d-Finsupp.single i r) ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0 := by
  apply collision c _ i j hj
  simpa [Finsupp.single_apply, hj, Ne.symm hj] using hij

theorem blocked {n : ℕ} (d : Fin n →₀ ℕ) (r : ℕ) (c : Multiset ℕ)
    (h : ∀ i, r ≤ d i → ∃ j, i ≠ j ∧ d i-r = d j) :
    coeff d ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
        ((r ::ₘ c).map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0 := by
  apply remove_cycle
  intro i hi
  obtain ⟨j,hj,hij⟩ := h i hi
  exact collide_shift d r c i j hj hij


theorem beta_block {n k t : ℕ} (hk0 : 0 < k) (hk : k < n) (ht : 0 < t) (i : Fin n) (hfirst : i.val ≠ 0 ∨ 2 ≤ t)
    (hi : 2*t ≤ (extendedStaircase k i.val + (n-1-i.val))) :
    ∃ j : Fin n, i ≠ j ∧ (extendedStaircase k i.val + (n-1-i.val)) - 2*t = (extendedStaircase k j.val + (n-1-j.val)) := by
  have hil := i.isLt
  by_cases tail : (extendedStaircase k i.val + (n-1-i.val)) - 2*t < n-k
  · let a := n-1-((extendedStaircase k i.val + (n-1-i.val)) - 2*t)
    have ha : a < n := by dsimp [a]; omega
    have hka : k ≤ a := by dsimp [a]; omega
    have hab : (extendedStaircase k a + (n-1-a)) = n-1-a := by
      simp [extendedStaircase, show a ≠ 0 by omega, Nat.sub_eq_zero_of_le hka]
    have heq : (extendedStaircase k i.val + (n-1-i.val)) - 2*t = (extendedStaircase k a + (n-1-a)) := by rw [hab]; dsimp [a]; omega
    refine ⟨⟨a,ha⟩, ?_, heq⟩
    intro he
    have hia : i.val = a := congrArg Fin.val he
    rw [← hia] at heq
    omega
  · by_cases h0 : i.val = 0
    · have htk : t-1 < k := by unfold extendedStaircase at tail; simp [h0] at tail; omega
      refine ⟨⟨t-1,by omega⟩, ?_, ?_⟩
      · intro he; have hh := congrArg Fin.val he; change i.val = t-1 at hh; omega
      · simp [extendedStaircase,h0,show t-1 ≠ 0 by omega]
        omega
    · have hik : i.val+t < k := by
        unfold extendedStaircase at tail hi
        simp [h0] at tail hi
        omega
      refine ⟨⟨i.val+t,by omega⟩, ?_, ?_⟩
      · intro he; have hh := congrArg Fin.val he; change i.val = i.val+t at hh; omega
      · simp [extendedStaircase,h0]
        omega

theorem extended_zero {n k t : ℕ} (hk0 : 0 < k) (hk : k < n) (ht : 2 ≤ t)
    (shape cycleType : Nat.Partition n)
    (hs : ∀ i : Fin n, rowLength shape i.val = extendedStaircase k i.val)
    (hc : 2*t ∈ cycleType.parts) : characterValue shape cycleType = 0 := by
  classical
  obtain ⟨c,he⟩ := Multiset.exists_cons_of_mem hc
  change coeff (Finsupp.equivFunOnFinite.symm _) ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) * (cycleType.parts.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0
  rw [he]
  apply blocked
  intro i hi
  change 2*t ≤ rowLength shape i.val + (n-1-i.val) at hi
  rw [hs] at hi
  obtain ⟨j,hj,heq⟩ := beta_block hk0 hk (by omega) i (Or.inr ht) hi
  refine ⟨j,hj,?_⟩
  change rowLength shape i.val + (n-1-i.val) - 2*t = rowLength shape j.val + (n-1-j.val)
  simpa only [hs] using heq

theorem ordinary_block {n k : ℕ} (i : Fin n) (hk : k < n)
    (hi : 2 ≤ k-i.val+(n-1-i.val)) :
    ∃ j : Fin n, i ≠ j ∧ k-i.val+(n-1-i.val)-2 = k-j.val+(n-1-j.val) := by
  have hil := i.isLt
  by_cases h : i.val < k
  · refine ⟨⟨i.val+1,by omega⟩, ?_, ?_⟩
    · intro he; have hh := congrArg Fin.val he; change i.val = i.val+1 at hh; omega
    · change _ = k-(i.val+1)+(n-1-(i.val+1)); omega
  · refine ⟨⟨i.val+2,by omega⟩, ?_, ?_⟩
    · intro he; have hh := congrArg Fin.val he; change i.val = i.val+2 at hh; omega
    · change _ = k-(i.val+2)+(n-1-(i.val+2)); omega

theorem two_twos {n k : ℕ} (hk0 : 0 < k) (hk : k < n)
    (shape cycleType : Nat.Partition n)
    (hs : ∀ i : Fin n, rowLength shape i.val = extendedStaircase k i.val)
    (c : Multiset ℕ) (hc : cycleType.parts = 2 ::ₘ 2 ::ₘ c) :
    characterValue shape cycleType = 0 := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => rowLength shape i.val+(n-1-i.val))
  have hd (i : Fin n) : d i = (extendedStaircase k i.val + (n-1-i.val)) := by change rowLength _ _ + _ = _; rw [hs]
  change coeff d ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2), 
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) * (cycleType.parts.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r)).prod) = 0
  rw [hc]
  apply remove_cycle
  intro i hi
  by_cases h0 : i.val = 0
  · have hv (j : Fin n) : (d-Finsupp.single i 2 : Fin n →₀ ℕ) j = k-j.val+(n-1-j.val) := by
      by_cases hj : i = j
      · subst j; simp [hd,extendedStaircase,h0]; omega
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (h0.trans h.symm))
        simp [hd,extendedStaircase,hj,hj0]
    apply blocked
    intro j hj
    rw [hv] at hj
    obtain ⟨a,ha,he⟩ := ordinary_block j hk hj
    exact ⟨a,ha,by simpa only [hv] using he⟩
  · obtain ⟨j,hj,he⟩ := beta_block (t:=1) hk0 hk (by decide) i (Or.inl h0) (by simpa [hd] using hi)
    exact collide_shift _ _ _ i j hj (by simpa [hd] using he)

open scoped Classical

/-- Construct the proposed row and identify the zero pattern of its transpose. -/
def H1 : Prop := ∀ k : ℕ, 6 ≤ k →
  let n := k*(k+1)/2+2
  ∃ base : Nat.Partition n,
    (∀ i : Fin n, rowLength base i.val = extendedStaircase k i.val) ∧
    ∀ dual : Nat.Partition n,
      (∀ i : Fin n, rowLength dual i.val =
        ((range k).filter (fun j => i.val < extendedStaircase k j)).card) →
      ∀ c : Nat.Partition n, characterValue dual c = 0 ↔ characterValue base c = 0

/-- Compare other rows to the restricted support. Only odd cycle types and
odd types with one added two can contribute on the left. -/
def H2 : Prop := ∀ k : ℕ, 6 ≤ k →
  let n := k*(k+1)/2+2
  ∀ base other : Nat.Partition n,
    (∀ i : Fin n, rowLength base i.val = extendedStaircase k i.val) →
    ¬ (∀ i : Fin n, rowLength other i.val = extendedStaircase k i.val) →
    ¬ (∀ i : Fin n, rowLength other i.val =
      ((range k).filter (fun j => i.val < extendedStaircase k j)).card) →
    (univ.filter (fun c : Nat.Partition n =>
      (∀ t : ℕ, 2 ≤ t → 2*t ∉ c.parts) ∧
      (∀ rest : Multiset ℕ, c.parts ≠ 2 ::ₘ 2 ::ₘ rest) ∧
      characterValue base c ≠ 0)).card <
      (univ.filter (fun c : Nat.Partition n => characterValue other c ≠ 0)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085800.main := by
  classical
  intro h1 h2 k hk
  let n := k*(k+1)/2+2
  change ∀ shape : Nat.Partition n, _
  obtain ⟨base,hb,hd⟩ := h1 k hk
  have hkn : k < n := by
    dsimp [n]
    have : 2*k ≤ k*(k+1) := by nlinarith
    omega
  let good (s : Nat.Partition n) :=
    (∀ i : Fin n, rowLength s i.val = extendedStaircase k i.val) ∨
    (∀ i : Fin n, rowLength s i.val = ((range k).filter (fun j => i.val < extendedStaircase k j)).card)
  have equal (s : Nat.Partition n) (hg : good s) : zeroCount s = zeroCount base := by
    unfold zeroCount
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    rcases hg with h | h
    · have he (i : Fin n) : rowLength s i.val = rowLength base i.val := (h i).trans (hb i).symm
      simp only [characterValue,he]
      rfl
    · exact hd s h c
  have strict (s : Nat.Partition n) (hg : ¬good s) : zeroCount s < zeroCount base := by
    have H := h2 k hk base s hb (fun h => hg (Or.inl h)) (fun h => hg (Or.inr h))
    have same : (univ.filter (fun c : Nat.Partition n =>
      (∀ t : ℕ, 2 ≤ t → 2*t ∉ c.parts) ∧
      (∀ rest : Multiset ℕ, c.parts ≠ 2 ::ₘ 2 ::ₘ rest) ∧
      characterValue base c ≠ 0)) = univ.filter (fun c => characterValue base c ≠ 0) := by
      ext c
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2.2
      · intro hc
        exact ⟨fun t ht hm => hc (extended_zero (by omega) hkn ht base c hb hm),
          fun rest he => hc (two_twos (by omega) hkn base c hb rest he), hc⟩
    rw [same] at H
    have total (u : Nat.Partition n) := (univ : Finset (Nat.Partition n)).card_filter_add_card_filter_not
      (fun c => characterValue u c = 0)
    have hS := total s
    have hB := total base
    let nz (u : Nat.Partition n) := (univ.filter (fun c => characterValue u c ≠ 0)).card
    change zeroCount s + nz s = _ at hS
    change zeroCount base + nz base = _ at hB
    change nz base < nz s at H
    exact Nat.lt_of_not_ge (fun hh => (Nat.add_lt_add_of_le_of_lt hh H).ne (hB.trans hS.symm))
  intro shape
  change (∀ other : Nat.Partition n, zeroCount other ≤ zeroCount shape) ↔ good shape
  constructor
  · intro hm
    by_contra hg
    exact (strict shape hg).not_ge (hm base)
  · intro hg other
    rw [equal shape hg]
    by_cases ho : good other
    · exact (equal other ho).le
    · exact (strict other ho).le

end OMA.R_oeis_a085800_R2
