import OMAStatements.S_mo_214827

open OMA.S_mo_214827

namespace OMA.P_mo_214827

lemma cancel_powers {R : Type} [CommRing R] {s r : R} (hsr : s*r = 1)
    (j k : ℕ) : (∃ l, s^j*r^k = s^l) ∨ (∃ l, s^j*r^k = r^l) := by
  induction j generalizing k with
  | zero => exact Or.inr ⟨k, by simp⟩
  | succ j ih =>
    cases k with
    | zero => exact Or.inl ⟨j+1, by simp⟩
    | succ k =>
      have he : s^(j+1)*r^(k+1) = s^j*r^k := by
        rw [pow_succ, pow_succ]
        calc
          s^j*s*(r^k*r) = s^j*r^k*(s*r) := by ring
          _ = s^j*r^k := by rw [hsr, mul_one]
      rw [he]
      exact ih k

end OMA.P_mo_214827

theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    constructor
    · constructor
      · rintro ⟨_, ht, hv⟩
        simp only [mul_one] at ht hv
        exact ⟨ht, ht ▸ hv⟩
      · rintro ⟨rfl, rfl⟩
        unfold incidence
        exact ⟨by ring, by ring, by ring⟩
    · constructor
      · rintro ⟨_, hu, hv⟩
        simp only [mul_one] at hu hv
        have ht : t = v*r+2 := by linear_combination -hv
        exact ⟨ht, by rw [← ht, hu]⟩
      · rintro ⟨rfl, rfl⟩
        unfold incidence
        exact ⟨by ring, by ring, by ring⟩
  · intro R _ u v t h hh huv
    refine ⟨by linear_combination hh, ?_, ?_, ?_⟩
    · intro k hk
      refine ⟨huv, ?_, ?_⟩
      · linear_combination u * hk
      · linear_combination k * huv + (t-2) * hk
    · intro k hk
      refine ⟨huv, ?_, ?_⟩
      · linear_combination -(k * huv + t * hk)
      · linear_combination -v * hk
    · intro a b c d ha hc
      have ht : t*(a*d-b*c) = 0 := by
        linear_combination d * ha.2.1 - b * hc.2.1
      have hv : (t-2)*(a*d-b*c) = 0 := by
        linear_combination c * ha.2.2 - a * hc.2.2
      linear_combination h * ht - h * hv - (a*d-b*c) * hh
  · intro R _ u v t s r hs hsr c
    classical
    let A := Subring.closure ({u,s} : Set R)
    let B := Subring.closure ({v,r} : Set R)
    have hu : u ∈ A := Subring.subset_closure (by simp)
    have hsA : s ∈ A := Subring.subset_closure (by simp)
    have hv : v ∈ B := Subring.subset_closure (by simp)
    have hr : r ∈ B := Subring.subset_closure (by simp)
    have ht : t = u*s := by simpa using hs.2.1
    have htr : t*r = u := by linear_combination r * ht + u * hsr
    have ht' : t = v*r+2 := by
      have he : v = (t-2)*s := by simpa using hs.2.2
      linear_combination -r * he - (t-2) * hsr
    have huB : u ∈ B := by
      rw [← htr, ht']
      exact B.mul_mem (B.add_mem (B.mul_mem hv hr) (by simpa using intCast_mem B 2)) hr
    let m (n : ℕ × ℕ × ℕ) := (c n : R)*u^n.1*s^n.2.1*r^n.2.2
    have hm (n) : m n ∈ A ∨ m n ∈ B := by
      have he : m n = (c n : R)*u^n.1*(s^n.2.1*r^n.2.2) := by dsimp [m]; ring
      rw [he]
      rcases OMA.P_mo_214827.cancel_powers hsr n.2.1 n.2.2 with ⟨l, hl⟩ | ⟨l, hl⟩
      · rw [hl]
        exact Or.inl (A.mul_mem (A.mul_mem (intCast_mem A (c n)) (A.pow_mem hu _))
          (A.pow_mem hsA _))
      · rw [hl]
        exact Or.inr (B.mul_mem (B.mul_mem (intCast_mem B (c n)) (B.pow_mem huB _))
          (B.pow_mem hr _))
    let x (n) := if m n ∈ A then m n else 0
    let y (n) := if m n ∈ A then 0 else -m n
    refine ⟨∑ n ∈ c.support, x n, A.sum_mem ?_, ∑ n ∈ c.support, y n, B.sum_mem ?_, ?_⟩
    · intro n _
      by_cases hn : m n ∈ A
      · simpa [x, hn] using hn
      · simpa [x, hn] using A.zero_mem
    · intro n _
      by_cases hn : m n ∈ A
      · simpa [y, hn] using B.zero_mem
      · simpa [y, hn] using B.neg_mem ((hm n).resolve_left hn)
    · change (∑ n ∈ c.support, m n) = (∑ n ∈ c.support, x n) - ∑ n ∈ c.support, y n
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : m n ∈ A <;> simp [x, y, hn]
  · intro R _ _ a b
    have h : (2 : R) = 0 := CharP.cast_eq_zero R 2
    simp [incidence, h]
  · refine ⟨Finsupp.single 0 1, ?_, ?_⟩
    · intro i hi
      simp [Finsupp.single_apply, show (0 : ℤ) ≠ i by omega]
    · intro h
      have he := congrArg (fun f : L => f 0) h
      simp at he
  · intro f
    classical
    refine ⟨f.filter (fun i => 0 ≤ i), -(f.filter (fun i => i < 0)), ?_, ?_, ?_⟩
    · intro i hi
      simp [Finsupp.filter_apply, show ¬0 ≤ i by omega]
    · intro i hi
      simp [Finsupp.filter_apply, show ¬i < 0 by omega]
    · ext i
      by_cases hi : 0 ≤ i
      · simp [Finsupp.filter_apply, hi, show ¬i < 0 by omega]
      · simp [Finsupp.filter_apply, hi, show i < 0 by omega]
  · intro x y hx hy hxy
    have h : x = y := sub_eq_zero.mp hxy
    have hz : x = 0 := by
      ext i
      change x i = 0
      by_cases hi : i < 0
      · exact hx i hi
      · rw [h]
        exact hy i (by omega)
    exact ⟨hz, h.symm.trans hz⟩
