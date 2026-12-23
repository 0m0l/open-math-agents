import OMAReductions.R_oeis_a209315_R1

-- Reduction oeis-a209315.R1.H2.R1 of step oeis-a209315.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a209315_R1_H2_R1

open Finset OMA.S_oeis_a209315

/-- If every amount strictly below any one coin is representable, the entire
interval up to the sum of all coins is representable. -/
lemma fill (S : Finset ℕ)
    (h : ∀ d ∈ S, ∀ k < d, ∃ T ⊆ S, ∑ t ∈ T, t = k) :
    ∀ k ≤ ∑ d ∈ S, d, ∃ T ⊆ S, ∑ t ∈ T, t = k := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro k hk
    exact ⟨∅,empty_subset _,by simp at hk ⊢; omega⟩
  | insert d S hs ih =>
    have hd : d ∉ S := fun ha => lt_irrefl d (hs d ha)
    have h' : ∀ e ∈ S, ∀ k < e, ∃ T ⊆ S, ∑ t ∈ T, t = k := by
      intro e he k hk
      obtain ⟨T,hT,ht⟩ := h e (mem_insert_of_mem he) k hk
      refine ⟨T,?_,ht⟩
      intro t htm
      rcases mem_insert.mp (hT htm) with rfl|hmem
      · have hle : t ≤ ∑ i ∈ T, i := single_le_sum (f:=fun i => i) (by intros;omega) htm
        have := hs e he
        omega
      · exact hmem
    intro k hk
    by_cases hkd : k < d
    · exact h d (mem_insert_self _ _) k hkd
    rw [sum_insert hd] at hk
    obtain ⟨T,hT,ht⟩ := ih h' (k-d) (by omega)
    refine ⟨insert d T,insert_subset_insert d hT,?_⟩
    rw [sum_insert (fun hm => hd (hT hm)),ht];omega

/- The quotient and remainder construction below is adapted from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a373613.R2.lean
(PracticalDecagonal.practical_mul, based on @timzbinden08-afk).
Here we propagate coverage up to twice the modulus, without computing sigma. -/
lemma extend {M t : ℕ} (hm : 0 < M) (ht : 0 < t) (hle : t ≤ 2*M)
    (h : ∀ k < 2*M, ∃ T ⊆ M.divisors, ∑ x ∈ T, x = k) :
    ∀ k < 2*(M*t), ∃ T ⊆ (M*t).divisors, ∑ x ∈ T, x = k := by
  intro k hk
  have hr := Nat.mod_lt k ht
  have hq : k/t < 2*M := (Nat.div_lt_iff_lt_mul ht).mpr (by rwa [mul_assoc])
  obtain ⟨R,hR,hs⟩ := h (k%t) (by omega)
  obtain ⟨Q,hQ,hu⟩ := h (k/t) hq
  refine ⟨R ∪ Q.image (t*·),?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact Nat.divisors_subset_of_dvd (by positivity : M*t ≠ 0) (dvd_mul_right M t) (hR hx)
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [mul_comm M t]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hQ hd)),by positivity⟩
  · have hd : Disjoint R (Q.image (t*·)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx'
      have h₁ : t*d ≤ ∑ i ∈ R, i := single_le_sum (f:=fun i => i) (by intros;omega) hx
      have h₂ := Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors (hQ hd))
      omega
    rw [sum_union hd,sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_left ht he),
      ← mul_sum,hs,hu,Nat.mod_add_div]

lemma binary (e : ℕ) :
    ∀ k < 2*2^e, ∃ T ⊆ (2^e : ℕ).divisors, ∑ x ∈ T, x = k := by
  induction e with
  | zero =>
    intro k hk
    norm_num at hk
    interval_cases k
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ e ih =>
    rw [pow_succ]
    exact extend (by positivity) (by decide) (Nat.le_mul_of_pos_right _ (by positivity)) ih

lemma practical {e s t : ℕ} (hs : 0 < s) (hs' : s ≤ 2*2^e)
    (ht : 0 < t) (ht' : t ≤ 2*(2^e*s)) : Practical (2^e*s*t) := by
  have hi := extend (by positivity) ht ht' (extend (by positivity) hs hs' (binary e))
  refine ⟨by positivity,fill _ ?_⟩
  intro d hd k hk
  exact hi k (by have := Nat.divisor_le hd; omega)

/-- A restricted Lemoine problem for odd multiples of 3. The power of 2
dividing p+r need only reach the square-root scale. -/
def H1 : Prop := ∀ N : ℕ, 6000 < N → Odd N → 3 ∣ N → N ≠ 9111 → N ≠ 21369 →
  ∃ p r e : ℕ, p.Prime ∧ r.Prime ∧ 2*p+r=N ∧ 2^e ∣ p+r ∧ p+r ≤ 2*(2^e)^2

/-- Away from multiples of 3 we allow the modulus to have a factor of 3.
In either case the two linear prime tests are locally admissible. -/
def H2 : Prop := ∀ N : ℕ, 6000 < N → Odd N → ¬ 3 ∣ N → N ≠ 10561 →
  ∃ p r e s : ℕ, p.Prime ∧ r.Prime ∧ 2*p+r=N ∧ 1 ≤ e ∧
    (s=1 ∨ s=3) ∧ 2^e*s ∣ p+r ∧ p+r ≤ 2*(2^e*s)^2

-- Adapted from @pRizz, task notes 1190824 and 1190826.
lemma witness {n p q : ℕ} (hs : p+q+1=2*n) (hq : Practical q)
    (hp : p.Prime) (hr : (q-p).Prime) : 0 < a n := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro t ht
    have h := (show P n t.1 t.2 from ht).1
    exact ⟨show t.1 ≤ 2*n by omega,show t.2 ≤ 2*n by omega⟩
  exact (Set.ncard_pos hf).mpr ⟨(p,q),hs,hq,hp,hr⟩

lemma convert_pair {n p r e s : ℕ} (hp : p.Prime) (hr : r.Prime) (he : 2*p+r+1=2*n)
    (hs : 0 < s) (hS : s ≤ 2*2^e) (hd : 2^e*s ∣ p+r) (hl : p+r ≤ 2*(2^e*s)^2) :
    0 < a n := by
  apply witness (p:=p) (q:=p+r) (by omega) _ hp (by simpa using hr)
  obtain ⟨t,ht⟩ := hd
  have hm : 0 < 2^e*s := by positivity
  have ht' : 0 < t := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at ht; have := hp.pos;omega)
  rw [ht] at hl ⊢
  exact practical hs hS ht' (le_of_mul_le_mul_left (hl.trans_eq (by ring)) hm)

theorem main : H1 → H2 → OMA.R_oeis_a209315_R1.H2 := by
  intro ha hb n hn
  by_cases h : n = 4556
  · subst n
    exact witness (p:=3911) (q:=5200) rfl
      (practical (e:=4) (s:=5) (t:=65) (by decide) (by decide) (by decide) (by decide))
      (by norm_num) (by norm_num)
  by_cases h' : n = 5281
  · subst n
    exact witness (p:=4561) (q:=6000) rfl
      (practical (e:=4) (s:=5) (t:=75) (by decide) (by decide) (by decide) (by decide))
      (by norm_num) (by norm_num)
  by_cases h'' : n = 10685
  · subst n
    exact witness (p:=10169) (q:=11200) rfl
      (practical (e:=4) (s:=5) (t:=140) (by decide) (by decide) (by decide) (by decide))
      (by norm_num) (by norm_num)
  have ho : Odd (2*n-1) := ⟨n-1,by omega⟩
  by_cases hd : 3 ∣ 2*n-1
  · obtain ⟨p,r,e,hp,hr,he,hm,hl⟩ := ha _ (by omega) ho hd (by omega) (by omega)
    exact convert_pair (e:=e) (s:=1) hp hr (by omega) (by decide) (by have hx : 0 < (2:ℕ)^e := (by positivity); omega)
      (by simpa using hm) (by simpa using hl)
  · obtain ⟨p,r,e,s,hp,hr,he,he',hs,hm,hl⟩ := hb _ (by omega) ho hd (by omega)
    have hl₂ : 2 ≤ (2:ℕ)^e := Nat.le_self_pow (by omega) _
    exact convert_pair hp hr (by omega) (by omega) (by omega) hm hl

end OMA.R_oeis_a209315_R1_H2_R1
