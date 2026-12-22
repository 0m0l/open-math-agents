import OMAReductions.R_oeis_a081237_R1

-- Reduction oeis-a081237.R1.H2.R2 of step oeis-a081237.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a081237_R1_H2_R2

open Finset ArithmeticFunction

/-- An upper bound for the odd Mertens sum. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → Squarefree n → moebius n = -1 →
  200 * (∑ i ∈ range n, moebius (2*i+1)) ≤ (n:ℤ)

/-- A lower bound for the additive self-convolution on odd arguments. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → Squarefree n → moebius n = -1 →
  -3 * (n:ℤ) ≤ 40 * (∑ i ∈ range n, moebius (2*i+1)*moebius (2*(n-1-i)+1))

/-- The sum over odd primes only needs ten explicit terms. -/
lemma recip (N : ℕ) (hn : 10 ≤ N) :
    (∑ i ∈ range N, if (2*i+3).Prime then 1/(((2*i+3:ℕ):ℚ)^2) else 0)
      + 1/(4*((N:ℚ)+1)) ≤ 215/1000 := by
  induction N,hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [sum_range_succ,add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    have upper : 1/(2*(n:ℚ)+3)^2 + 1/(4*((n:ℚ)+1+1)) ≤ 1/(4*((n:ℚ)+1)) := by
      field_simp
      <;> nlinarith
    push_cast
    split
    · exact upper
    · exact le_trans (add_le_add_left (by positivity) _) upper

lemma mult_count (n p : ℕ) (h : Odd p) :
    (((range n).filter (fun i => p^2 ∣ 2*i+1)).card : ℚ) ≤ n*(1/(p:ℚ)^2)+1/2 := by
  have hp : 0 < p := h.pos
  let m := (2*n+p^2)/(2*p^2)
  let f := fun j => (p^2*(2*j+1))/2
  have sub : (range n).filter (fun i => p^2 ∣ 2*i+1) ⊆ (range m).image f := by
    intro i hi
    obtain ⟨hi,k,hk⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    have ho : Odd k := by
      have hk' : Odd (p^2*k) := hk ▸ (show Odd (2*i+1) from ⟨i,rfl⟩)
      exact (Nat.odd_mul.mp hk').2
    obtain ⟨j,rfl⟩ := ho
    refine mem_image.mpr ⟨j,mem_range.mpr ?_,by dsimp [f]; omega⟩
    unfold m
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*p^2)).mpr
    nlinarith only [hk,hin]
  have hle : ((range n).filter (fun i => p^2 ∣ 2*i+1)).card ≤ m :=
    (card_le_card sub).trans (card_image_le.trans_eq (card_range m))
  apply le_trans (Nat.cast_le (α:=ℚ) |>.mpr hle)
  have hh : 2*(p:ℚ)^2*m ≤ 2*n+(p:ℚ)^2 := by
    exact_mod_cast Nat.mul_div_le (2*n+p^2) (2*p^2)
  field_simp
  linarith

lemma sparse (n : ℕ) (hn : 1024 ≤ n) :
    (#{i ∈ range n | moebius (2*i+1) = 0} : ℚ) ≤ (227/1000)*n := by
  let R := (2*n).sqrt/2
  have hr : 10 ≤ R := by
    have : 20 ≤ (2*n).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold R; omega
  have hl : 44*R ≤ n := by
    have h1 : 2*R ≤ (2*n).sqrt := by unfold R; omega
    have h2 := (Nat.mul_self_le_mul_self h1).trans (Nat.sqrt_le (2*n))
    by_cases h : R ≤ 23
    · omega
    nlinarith
  let F := fun i => if (2*i+3).Prime then (range n).filter (fun j => (2*i+3)^2 ∣ 2*j+1) else ∅
  have sub : (range n).filter (fun j => moebius (2*j+1) = 0) ⊆ (range R).biUnion F := by
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hj
    have hns : ¬ Squarefree (2*j+1) := fun h => moebius_ne_zero_iff_squarefree.mpr h hz
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hd⟩ := hns
    have hne : p ≠ 2 := by intro h; subst p; omega
    have hs := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0 < 2*j+1) hd).trans (by omega : 2*j+1 ≤ 2*n))
    obtain ⟨a,he⟩ := hp.odd_of_ne_two hne
    have ht := hp.two_le
    have hpa : 2*(a-1)+3=p := by omega
    refine mem_biUnion.mpr ⟨a-1,mem_range.mpr (by unfold R; omega),?_⟩
    dsimp [F]
    rw [hpa,if_pos hp,sq]
    exact mem_filter.mpr ⟨hj,hd⟩
  have hsize := (card_le_card sub).trans card_biUnion_le
  have hq : (44:ℚ)*R ≤ n := by exact_mod_cast hl
  have he := recip R hr
  calc
    _ ≤ ∑ i ∈ range R, ((F i).card : ℚ) := by exact_mod_cast hsize
    _ ≤ ∑ i ∈ range R, ((n:ℚ)*(if (2*i+3).Prime then 1/(((2*i+3:ℕ):ℚ)^2) else 0)+1/2) := by
      apply sum_le_sum
      intro i hi
      dsimp [F]
      split
      · exact mult_count n _ ⟨i+1,by omega⟩
      · simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ n)
      nlinarith only [hh,hq,show (0:ℚ) ≤ (n:ℚ)*(1/(4*(R+1:ℚ))) by positivity,Nat.cast_nonneg (α:=ℚ) n]

lemma testPrime (p : ℕ) (hp : 2 ≤ p) (hl : p < 2048)
    (h : ∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) : Nat.Prime p := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,?_⟩
  intro d hd hle hdv
  have h46 := Nat.sqrt_lt.mpr (by omega : p < 46*46)
  exact h ⟨d,by omega⟩ hd (hle.trans_lt (Nat.sqrt_lt_self (by omega))) (Nat.mod_eq_zero_of_dvd hdv)

set_option maxHeartbeats 1000000 in
lemma pair0 (i : Fin 64) (h : 21 < 0 + i.val) :
    ∃ p : ℕ, p < 0+i.val ∧ p.Prime ∧ (2*(0+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 0 + j.val →
      let n := 0+j.val
      let p := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair1 (i : Fin 64) (h : 21 < 64 + i.val) :
    ∃ p : ℕ, p < 64+i.val ∧ p.Prime ∧ (2*(64+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 64 + j.val →
      let n := 64+j.val
      let p := ([19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair2 (i : Fin 64) (h : 21 < 128 + i.val) :
    ∃ p : ℕ, p < 128+i.val ∧ p.Prime ∧ (2*(128+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 128 + j.val →
      let n := 128+j.val
      let p := ([5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair3 (i : Fin 64) (h : 21 < 192 + i.val) :
    ∃ p : ℕ, p < 192+i.val ∧ p.Prime ∧ (2*(192+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 192 + j.val →
      let n := 192+j.val
      let p := ([5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair4 (i : Fin 64) (h : 21 < 256 + i.val) :
    ∃ p : ℕ, p < 256+i.val ∧ p.Prime ∧ (2*(256+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 256 + j.val →
      let n := 256+j.val
      let p := ([3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair5 (i : Fin 64) (h : 21 < 320 + i.val) :
    ∃ p : ℕ, p < 320+i.val ∧ p.Prime ∧ (2*(320+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 320 + j.val →
      let n := 320+j.val
      let p := ([23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair6 (i : Fin 64) (h : 21 < 384 + i.val) :
    ∃ p : ℕ, p < 384+i.val ∧ p.Prime ∧ (2*(384+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 384 + j.val →
      let n := 384+j.val
      let p := ([7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair7 (i : Fin 64) (h : 21 < 448 + i.val) :
    ∃ p : ℕ, p < 448+i.val ∧ p.Prime ∧ (2*(448+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 448 + j.val →
      let n := 448+j.val
      let p := ([13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair8 (i : Fin 64) (h : 21 < 512 + i.val) :
    ∃ p : ℕ, p < 512+i.val ∧ p.Prime ∧ (2*(512+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 512 + j.val →
      let n := 512+j.val
      let p := ([3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair9 (i : Fin 64) (h : 21 < 576 + i.val) :
    ∃ p : ℕ, p < 576+i.val ∧ p.Prime ∧ (2*(576+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 576 + j.val →
      let n := 576+j.val
      let p := ([23, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair10 (i : Fin 64) (h : 21 < 640 + i.val) :
    ∃ p : ℕ, p < 640+i.val ∧ p.Prime ∧ (2*(640+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 640 + j.val →
      let n := 640+j.val
      let p := ([3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair11 (i : Fin 64) (h : 21 < 704 + i.val) :
    ∃ p : ℕ, p < 704+i.val ∧ p.Prime ∧ (2*(704+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 704 + j.val →
      let n := 704+j.val
      let p := ([41, 11, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 3, 5, 7, 43, 3] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair12 (i : Fin 64) (h : 21 < 768 + i.val) :
    ∃ p : ℕ, p < 768+i.val ∧ p.Prime ∧ (2*(768+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 768 + j.val →
      let n := 768+j.val
      let p := ([5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair13 (i : Fin 64) (h : 21 < 832 + i.val) :
    ∃ p : ℕ, p < 832+i.val ∧ p.Prime ∧ (2*(832+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 832 + j.val →
      let n := 832+j.val
      let p := ([7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair14 (i : Fin 64) (h : 21 < 896 + i.val) :
    ∃ p : ℕ, p < 896+i.val ∧ p.Prime ∧ (2*(896+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 896 + j.val →
      let n := 896+j.val
      let p := ([3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

set_option maxHeartbeats 1000000 in
lemma pair15 (i : Fin 64) (h : 21 < 960 + i.val) :
    ∃ p : ℕ, p < 960+i.val ∧ p.Prime ∧ (2*(960+i.val)-p).Prime := by
  have cert : ∀ j : Fin 64, 21 < 960 + j.val →
      let n := 960+j.val
      let p := ([7, 43, 11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7] : List ℕ).getD j.val 0
      p < n ∧ 2 ≤ p ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < p → p%d.val ≠ 0) ∧
      (∀ d : Fin 46, 2 ≤ d.val → d.val < 2*n-p → (2*n-p)%d.val ≠ 0) := by decide +kernel
  obtain ⟨hp,hl,h₁,h₂⟩ := cert i h
  exact ⟨_,hp,testPrime _ hl (by omega) h₁,testPrime _ (by omega) (by omega) h₂⟩

lemma small (n : ℕ) (hn : 21 < n) (ht : n < 1024) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1 := by
  have aux : ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime := by
    have hx : n = n/64*64+(⟨n%64,by omega⟩ : Fin 64).val := by simp; omega
    rw [hx] at hn ⊢
    generalize (⟨n%64,by omega⟩ : Fin 64) = i at hn ⊢
    have hq : n/64 < 16 := by omega
    generalize n/64 = q at hn hq ⊢
    interval_cases q
    · exact pair0 i hn
    · exact pair1 i hn
    · exact pair2 i hn
    · exact pair3 i hn
    · exact pair4 i hn
    · exact pair5 i hn
    · exact pair6 i hn
    · exact pair7 i hn
    · exact pair8 i hn
    · exact pair9 i hn
    · exact pair10 i hn
    · exact pair11 i hn
    · exact pair12 i hn
    · exact pair13 i hn
    · exact pair14 i hn
    · exact pair15 i hn
  obtain ⟨p,hl,hp,hpr⟩ := aux
  have pp := hp.pos
  refine ⟨n-p,by omega,by omega,?_,?_⟩
  · rw [show n-(n-p)=p by omega,moebius_apply_prime hp]
  · rw [show n+(n-p)=2*n-p by omega,moebius_apply_prime hpr]

lemma point (x y : ℤ) (i n : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : x = -1 → y = -1 → i = n/2) :
    1+x*y-x-y ≤ 2*(if x=0 then (1:ℤ) else 0) +
    2*(if y=0 then (1:ℤ) else 0)+4*(if i=n/2 then (1:ℤ) else 0) := by
  rw [abs_le] at hx hy
  obtain ⟨hxl,hxu⟩ := hx
  obtain ⟨hyl,hyu⟩ := hy
  interval_cases x <;> interval_cases y <;> split_ifs <;> norm_num at * <;> omega

lemma big (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1024 ≤ n)
    (hs : Squarefree n) (hm : moebius n = -1) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1 := by
  by_contra none
  let m := fun i : ℕ => moebius (2*i+1)
  let z := fun i : ℕ => if m i = 0 then (1:ℤ) else 0
  have hh : (∑ i ∈ range n, (1+m i*m (n-1-i)-m i-m (n-1-i))) ≤
      ∑ i ∈ range n, (2*z i+2*z (n-1-i)+4*(if i=n/2 then (1:ℤ) else 0)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    apply point _ _ _ _ abs_moebius_le_one abs_moebius_le_one
    intro ha hb
    by_cases ht : 2*i+1 < n
    · exfalso
      apply none
      refine ⟨n-(2*i+1),by omega,by omega,?_,?_⟩
      · rwa [show n-(n-(2*i+1))=2*i+1 by omega]
      · rwa [show n+(n-(2*i+1))=2*(n-1-i)+1 by omega]
    by_cases hu : n < 2*i+1
    · exfalso
      apply none
      refine ⟨2*i+1-n,by omega,by omega,?_,?_⟩
      · rwa [show n-(2*i+1-n)=2*(n-1-i)+1 by omega]
      · rwa [show n+(2*i+1-n)=2*i+1 by omega]
    omega
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    mul_one,sum_range_reflect m n,sum_range_reflect z n,sum_ite_eq',mem_range,
    if_pos (show n/2 < n by omega)] at hh
  have he : 1000 * #{i ∈ range n | moebius (2*i+1) = 0} ≤ 227*n := by
    exact_mod_cast (show (1000:ℚ) * #{i ∈ range n | moebius (2*i+1) = 0} ≤ 227*n by
      linarith [sparse n hn])
  dsimp [z,m] at hh
  simp only [sum_boole] at hh
  specialize h₁ n hn hs hm
  specialize h₂ n hn hs hm
  omega

theorem main : H1 → H2 → OMA.R_oeis_a081237_R1.H2 := by
  intro h₁ h₂ n hn hs hm
  rcases lt_or_ge n 1024 with h|h
  · exact small n hn h
  · exact big h₁ h₂ n h hs hm

end OMA.R_oeis_a081237_R1_H2_R2
