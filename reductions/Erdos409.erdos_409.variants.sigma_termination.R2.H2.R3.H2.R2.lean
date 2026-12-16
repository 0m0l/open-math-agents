import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2
-- Credit: @SeokhunEom

/-!
Reduce the prime chain hitting problem to concentration of its starting
pairs and a separate theorem on integral points on fixed plane curves.
The polynomial in H1 must work at every large scale. It can encode a
finite union by taking the product. If a starting pair is exceptional,
unique factorization determines its next difference. Otherwise apply H1
to consecutive tails until there are enough rows on the curve to use H2.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2

open Finset Polynomial
open scoped Classical

/-- For some fixed length the admissible starting pairs are concentrated
on one fixed algebraic curve apart from a small set. -/
def H1 : Prop :=
  ∃ P : Polynomial (ℤ[X]), P ≠ 0 ∧ ∃ m d T : ℕ, 0 < m ∧ 0 < d ∧
    ∀ N ≥ T, ∃ B : Finset (ℕ × ℕ), B.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ m, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < m, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      P.evalEval (q 0:ℤ) (a 0:ℤ) = 0 ∨ (q 0,a 0) ∈ B

/-- A common list of differences for chains visiting a fixed curve
for sufficiently many consecutive rows. No residue conditions are needed. -/
def H2 : Prop :=
  ∀ P : Polynomial (ℤ[X]), P ≠ 0 →
    ∃ k T : ℕ, 0 < k ∧ ∀ N ≥ T, ∃ S : Finset (ℤ × ℤ), S.card^13 ≤ N^12 ∧
      ∀ L : ℕ, ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (q i).Prime ∧ (a i).Prime ∧ N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5) →
      (∀ i < L, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∃ j : ℕ, j+k < L ∧ ∀ i ≤ k, P.evalEval (q (j+i):ℤ) (a (j+i):ℤ)=0) →
      ∃ i < L, ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S

lemma unique_pair {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (g : x.Prime)
    (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  have v : x^2 ∣ a*q^2 := w ▸ dvd_mul_left _ _
  have e : x ∣ q := by
    have d := g.dvd_mul.mp (dvd_trans (dvd_pow_self x (by decide : 2≠0)) v)
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two x] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w⟩

lemma exceptional (B : Finset (ℕ × ℕ)) :
    ∃ E : Finset (ℤ × ℤ), E.card ≤ B.card ∧
      ∀ q a v b : ℕ, (q,a) ∈ B → v.Prime → b.Prime → b*v^2+1=(a+1)*(q^2+q+1) →
        ((v:ℤ)-q,(b:ℤ)-a) ∈ E := by
  let nextPair (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let f (z : ℕ × ℕ) : ℤ × ℤ :=
    if h : ∃ y, nextPair z y then ((h.choose.1:ℤ)-z.1,(h.choose.2:ℤ)-z.2) else (0,0)
  refine ⟨B.image f,card_image_le,?_⟩
  intro q a v b u p r t
  refine mem_image.mpr ⟨(q,a),u,?_⟩
  unfold f
  split
  · rename_i h
    obtain ⟨l,m⟩ := unique_pair p r h.choose_spec.1
      (Nat.add_right_cancel (h.choose_spec.2.trans t.symm))
    rw [l,m]
  · rename_i h
    exact (h ⟨(v,b),p,t⟩).elim

lemma join_bounds {d t N v s : ℕ} (ht : t=(d+1)*13) (n : 2^(2*t) ≤ N)
    (b : v^(d+1) ≤ N^d) (c : s^13 ≤ N^12) :
    (v+s)^((2*t-1)+1) ≤ N^(2*t-1) := by
  have pos : 0 < N := lt_of_lt_of_le (by positivity) n
  have p : max v s ^ t ≤ N^(t-1) := by
    rcases le_total v s with l|l
    · rw [max_eq_right l,show t=13*(d+1) by omega,pow_mul]
      apply (Nat.pow_le_pow_left c (d+1)).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right pos (by omega)
    rw [max_eq_left l,ht,pow_mul]
    apply (Nat.pow_le_pow_left b 13).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  rw [show 2*t-1+1=2*t by omega]
  apply (Nat.pow_le_pow_left (show v+s ≤ 2*max v s by omega) _).trans
  rw [mul_pow,show (max v s)^(2*t)=((max v s)^t)^2 by rw [← pow_mul,Nat.mul_comm]]
  apply (Nat.mul_le_mul n (Nat.pow_le_pow_left p 2)).trans
  rw [← pow_mul,← pow_succ',show (t-1)*2+1=2*t-1 by omega]

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 := by
  rintro ⟨P,np,m,d,T,hm,_,start⟩ curves
  obtain ⟨k,U,_,cover⟩ := curves P np
  let t := (d+1)*13
  refine ⟨k+m,2*t-1,max (max T U) (2^(2*t)),by omega,by unfold t;omega,?_⟩
  intro N hn
  obtain ⟨B,b,h⟩ := start N (by omega)
  obtain ⟨E,c,f⟩ := exceptional B
  obtain ⟨S,r,g⟩ := cover N (by omega)
  refine ⟨E ∪ S,?_,?_⟩
  · apply (Nat.pow_le_pow_left ((card_union_le E S).trans (Nat.add_le_add c le_rfl)) _).trans
    exact join_bounds rfl (by omega) b r
  intro a q box step
  by_cases exc : ∃ i ≤ k, (q i,a i) ∈ B
  · obtain ⟨i,e,w⟩ := exc
    obtain ⟨pa,pq,_⟩ := box (i+1) (by omega)
    exact ⟨i,by omega,mem_union_left _ (f _ _ _ _ w pq pa (step i (by omega)))⟩
  have marked : ∀ i ≤ k, P.evalEval (q i:ℤ) (a i:ℤ) = 0 := by
    intro i l
    have u := h (fun j => a (i+j)) (fun j => q (i+j))
      (fun j e => box (i+j) (by omega)) (fun j e => step (i+j) (by omega))
    exact u.resolve_right (fun w => exc ⟨i,l,w⟩)
  obtain ⟨i,l,w⟩ := g (k+m) a q (by
    intro i hi
    obtain ⟨pa,pq,_,_,_,ba,bq,x⟩ := box i hi
    exact ⟨pq,pa,bq,ba,x⟩) step ⟨0,by omega,by simpa using marked⟩
  exact ⟨i,l,mem_union_right _ w⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2
