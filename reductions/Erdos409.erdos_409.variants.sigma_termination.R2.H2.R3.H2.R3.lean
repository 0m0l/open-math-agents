import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2
-- Credit: @SeokhunEom

/-!
Observe just the smaller prime in each state of the quintic box.
H1 asks for a short common list of consecutive triples of these observations.
H2 is a uniform inverse bound for one prescribed triple. It loses arbitrarily
little in the exponent. In particular it does not assume which primes occur
as the minima. Unique factorization converts a recovered state to its next
signed difference.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3

open Finset
open scoped Classical

/-- A common list that hits every sufficiently long chain in three consecutive minima. -/
def H1 : Prop :=
  ∃ L d T : ℕ, 2 ≤ L ∧ 0 < d ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i, i+2 ≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2))) ∈ U

/-- Three consecutive minima allow a subpolynomial number of initial states. -/
def H2 : Prop :=
  ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y z : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → min s c=z → (q,a) ∈ S

-- Unique factorization and the image bound are also used in our fixed-curve reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287683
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

lemma union_bound {N d : ℕ} {U : Finset (ℕ × ℕ × ℕ)}
    (f : ℕ × ℕ × ℕ → Finset (ℕ × ℕ)) (small : U.card^(d+1) ≤ N^d)
    (inv : ∀ z, (f z).card^(2*(d+1)) ≤ N) :
    (U.biUnion f).card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases U.eq_empty_or_nonempty with e|l
  · simp [e]
  obtain ⟨w,_,h⟩ := exists_mem_eq_sup U l (fun z => (f z).card)
  have r : (U.biUnion f).card ≤ U.card*(f w).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ U, (f w).card := by
        apply sum_le_sum
        intro z t
        exact (le_sup (f:=fun z => (f z).card) t).trans h.le
      _ = _ := by simp
  apply (Nat.pow_le_pow_left r _).trans
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  have g : U.card^(2*(d+1)) ≤ N^(2*d) := by
    rw [Nat.mul_comm 2 (d+1),Nat.mul_comm 2 d,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left small _
  rw [pow_succ N]
  exact Nat.mul_le_mul g (inv w)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 := by
  rintro ⟨L,d,T,l,_,m⟩ inv
  obtain ⟨V,u⟩ := inv (2*(d+1)) (by omega)
  refine ⟨L,2*d+1,max T V,by omega,by omega,?_⟩
  intro N n
  obtain ⟨U,b,h⟩ := m N (by omega)
  choose f s g using fun z : ℕ × ℕ × ℕ => u N (by omega) z.1 z.2.1 z.2.2
  obtain ⟨E,c,v⟩ := exceptional (U.biUnion f)
  refine ⟨E,(Nat.pow_le_pow_left c _).trans (union_bound f b s),?_⟩
  intro a q box step
  obtain ⟨i,r,t⟩ := h a q box step
  obtain ⟨pa,pq,_,_,_,na,nq,w⟩ := box i (by omega)
  obtain ⟨pb,pr,_,_,tr,nb,nr,w'⟩ := box (i+1) (by omega)
  obtain ⟨pc,ps,_,_,ts,nc,ns,w''⟩ := box (i+2) r
  have e := step i (by omega)
  refine ⟨i,by omega,v _ _ _ _ (mem_biUnion.mpr ⟨_,t,?_⟩) pr pb e⟩
  exact g _ _ _ _ _ _ _ pq pa pr pb ps pc nq na nr nb ns nc w w' w'' tr ts
    e (step (i+1) (by omega)) rfl rfl rfl

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3
