import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2
-- Credit: @SeokhunEom

/-!
A reduction of the sublinear hitting problem for chains of primes.
Use the first k pairs of signed differences of a chain of k+1 transitions.
H1 is an algebraic constraint on these vectors. H2 concerns arbitrary
integer vectors in a box and does not involve primes or the recurrence.

H2 allows the ambient dimension and polynomial to be chosen after the
subspace dimension bound. Consequently we may ask H3 for a length
depending on this bound, and solve a separate hitting problem on each
linear space. Each selection of R coordinates on one space already
satisfies a fixed nontrivial linear relation with small coefficients.
Taking the union loses half of the exponent saving in H3.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1

open Finset
open scoped Classical

/-- A single polynomial works for all six observations in a fixed length. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 ∧
    ∀ N : ℕ, 256 ≤ N → ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∀ e : Fin 6 → Fin k × Bool,
        MvPolynomial.eval ((fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∘ e) P = 0

/-- Cover integer vectors satisfying a polynomial relation on every six coordinates.
The rank bound must be uniform in both the length and the polynomial. -/
def H2 : Prop :=
  ∀ u : ℕ, 0 < u → ∃ R : ℕ, 0 < R ∧
    ∀ k : ℕ, ∀ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 →
    ∃ T : ℕ, ∀ N ≥ T, ∃ S : Finset (Submodule ℚ (Fin k × Bool → ℚ)),
      S.card^u ≤ N ∧
      (∀ V ∈ S, Module.finrank ℚ V < R ∧
        (∃ p : ℕ, 1 < p ∧ p^u ≤ N ∧
          ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0)) ∧
      ∀ x : Fin k × Bool → ℤ, (∀ i, |x i| ≤ ((N^5:ℕ):ℤ)) →
        (∀ e : Fin 6 → Fin k × Bool, MvPolynomial.eval (fun i => (x (e i):ℚ)) P = 0) →
        ∃ V ∈ S, (fun i => (x i:ℚ)) ∈ V

/-- Find a short list for chains constrained to one rational linear space.
The length and threshold may depend on the dimension bound.
The saving in the exponent must be independent of it. -/
def H3 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ R : ℕ, 0 < R →
    ∃ k T : ℕ, 0 < k ∧ ∀ N ≥ T, ∀ V : Submodule ℚ (Fin k × Bool → ℚ),
      Module.finrank ℚ V < R →
      (∃ p : ℕ, 1 < p ∧ p^(2*(d+1)) ≤ N ∧
          ∀ e : Fin R → Fin k × Bool, ∃ c b : Fin R → Fin p, c ≠ b ∧
          ∀ v ∈ V, ∑ i, (((c i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i) = 0) →
      ∃ S : Finset (ℤ × ℤ), S.card^(d+1) ≤ N^d ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
        (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V →
        ∃ i < k, ((q (i+1):ℤ)-q i, (a (i+1):ℤ)-a i) ∈ S

lemma unite {ι : Type} {d N : ℕ} (s : Finset ι) (f : ι → Finset (ℤ × ℤ))
    (h : s.card^(2*(d+1)) ≤ N) (g : ∀ V ∈ s, (f V).card^(d+1) ≤ N^d) :
    (s.biUnion f).card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i,hi,b⟩ := exists_max_image s (fun j => (f j).card) hs
  have c : (s.biUnion f).card ≤ s.card*(f i).card := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using sum_le_sum b
  apply (Nat.pow_le_pow_left c _).trans
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  calc
    _ = s.card^(2*(d+1))*((f i).card^(d+1))^2 := by rw [←pow_mul,mul_comm (d+1)]
    _ ≤ N*(N^d)^2 := Nat.mul_le_mul h (Nat.pow_le_pow_left (g i hi) 2)
    _ = _ := by rw [←pow_mul,mul_comm d 2,pow_succ,mul_comm]

lemma sizes {a q : ℕ → ℕ} {N k : ℕ}
    (g : ∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
      a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) :
    ∀ j : Fin k × Bool,
      |(if j.2 then (a (j.1.val+1):ℤ)-a j.1 else (q (j.1.val+1):ℤ)-q j.1 : ℤ)| ≤
        ((N^5:ℕ):ℤ) := by
  have u (i) (t : i ≤ k+1) : a i ≤ N^5 ∧ q i ≤ N^5 := by
    obtain ⟨pa,pq,_,_,_,_,_,v⟩ := g i t
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos pq.pos 2)).trans v,
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ pa.pos).trans v)⟩
  intro j
  have m := u j.1.val (by omega)
  have n := u (j.1.val+1) (by omega)
  rw [abs_le]
  split <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H2 := by
  intro alg cov per
  obtain ⟨d,hd,each⟩ := per
  obtain ⟨R,r,all⟩ := cov (2*(d+1)) (by omega)
  obtain ⟨k,T,_,v⟩ := each R r
  obtain ⟨P,np,rel⟩ := alg k
  obtain ⟨M,w⟩ := all k P np
  refine ⟨k+1,2*d+1,max 256 (max T M),by omega,by omega,?_⟩
  intro N hn
  obtain ⟨S,c,b,y⟩ := w N (by omega)
  choose! f hf hit using fun V (g : V ∈ S) => v N (by omega) V (b V g).1 (b V g).2
  refine ⟨S.biUnion f,unite S f c hf,?_⟩
  intro a q box step
  let x : Fin k × Bool → ℤ := fun j =>
    if j.2 then (a (j.1.val+1):ℤ)-a j.1 else (q (j.1.val+1):ℤ)-q j.1
  obtain ⟨V,mem,ok⟩ := y x (sizes box) (rel N (by omega) a q box step)
  obtain ⟨i,l,p⟩ := hit V mem a q box step ok
  exact ⟨i,by omega,mem_biUnion.mpr ⟨V,mem,p⟩⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1
