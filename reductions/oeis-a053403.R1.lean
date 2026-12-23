import OMAStatements.S_oeis_a053403

namespace PairCofiniteness

/-- Choose a common eventual bound over finitely many cofactors. -/
private theorem uniform {P : ℕ → ℕ → Prop} (d : ℕ)
    (h : ∀ i ≤ d, ∃ N : ℕ, ∀ x ≥ N, P i x) :
    ∃ N : ℕ, ∀ i ≤ d, ∀ x ≥ N, P i x := by
  induction d with
  | zero => simpa using h 0 (by omega)
  | succ d ih =>
    obtain ⟨M,hm⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨T,ht⟩ := h (d+1) (by omega)
    refine ⟨max M T,?_⟩
    intro i hi x hx
    by_cases e : i=d+1
    · exact e ▸ ht x (by omega)
    · exact hm i (by omega) x (by omega)

/-- Prime multiples with a variable prime and powers of each fixed prime
together control all sufficiently large prime powers at a fixed cofactor. -/
private theorem large_blocks (A : Submonoid ℕ)
    (h₁ : ∀ c : ℕ, 0<c → ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p → c*p∈A)
    (h₂ : ∀ c : ℕ, 0<c → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, c*p^k∈A)
    (c : ℕ) (hc : 0<c) : ∃ N : ℕ, ∀ p k : ℕ, p.Prime → 0<k → N ≤ p^k → c*p^k∈A := by
  obtain ⟨T,ht⟩ := h₁ c hc
  obtain ⟨U,hu⟩ := h₁ 1 (by decide)
  let B := max T U
  obtain ⟨K,hK⟩ := uniform (P:=fun p k => p.Prime → c*p^k∈A) B (by
    intro p _
    by_cases prime : p.Prime
    · obtain ⟨e,he⟩ := h₂ c hc p prime
      exact ⟨e,fun k hk _ => he k hk⟩
    · exact ⟨0,fun _ _ hp => (prime hp).elim⟩)
  refine ⟨(B+1)^(K+1)+1,?_⟩
  intro p k hp hk hq
  by_cases pbig : B≤p
  · have t : T≤p := le_trans (le_max_left _ _) pbig
    have u : U≤p := le_trans (le_max_right _ _) pbig
    have pA : p∈A := by simpa using hu p u hp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have := A.mul_mem (ht p t hp) (A.pow_mem pA k)
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using this
  · apply hK p (by omega) k _ hp
    by_contra! low
    have bound : p^k ≤ (B+1)^(K+1) :=
      (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega

private theorem bounded_product (T : Finset ℕ) (f : ℕ → ℕ) (B : ℕ)
    (h : ∀ p ∈ T, p ≤ f p ∧ f p ≤ B) : ∏ p ∈ T,f p ≤ (B+1)^(B+1) := by
  have sub : T ⊆ Finset.range (B+1) := fun p hp => Finset.mem_range.mpr (by have := h p hp; omega)
  have card : T.card ≤ B+1 := by simpa using Finset.card_le_card sub
  exact (Finset.prod_le_pow_card T f (B+1) (fun p hp => by have := h p hp; omega)).trans
    (Nat.pow_le_pow_right (by omega) card)

/-- A sufficiently large integer has a large prime-power block. All other
small blocks make a bounded cofactor, which can be absorbed into that block. -/
theorem eventual (A : Submonoid ℕ)
    (h₁ : ∀ c : ℕ, 0<c → ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p → c*p∈A)
    (h₂ : ∀ c : ℕ, 0<c → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, c*p^k∈A) :
    ∃ N : ℕ, ∀ n ≥ N, n∈A := by
  classical
  obtain ⟨B,hB⟩ := large_blocks A h₁ h₂ 1 (by decide)
  let C := (B+1)^(B+1)
  obtain ⟨M,hM⟩ := uniform (P:=fun c q =>
      0<c → ∀ p k : ℕ, p.Prime → 0<k → q=p^k → c*q∈A) C (by
    intro c _
    by_cases hc : 0<c
    · obtain ⟨N,hN⟩ := large_blocks A h₁ h₂ c hc
      exact ⟨N,fun q hq _ p k hp hk e => e ▸ hN p k hp hk (e ▸ hq)⟩
    · exact ⟨0,fun _ _ pos => (hc pos).elim⟩)
  refine ⟨(M+1)^(M+1)+1,?_⟩
  intro n hn
  have nz : n ≠ 0 := by omega
  let f (p : ℕ) := p^(n.factorization p)
  have expPos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
  have selfLe {p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ f p := Nat.le_self_pow (expPos hp).ne' p
  have full : n = ∏ p ∈ n.primeFactors,f p := Nat.prod_primeFactors_pow_factorization nz
  obtain ⟨s,hs,large⟩ : ∃ s ∈ n.primeFactors, M ≤ f s := by
    by_contra! small
    have le := bounded_product n.primeFactors f M (fun p hp => ⟨selfLe hp,(small p hp).le⟩)
    omega
  let R := n.primeFactors.erase s
  let small := R.filter fun p => f p < B
  let rest := R.filter fun p => ¬f p < B
  let c := ∏ p ∈ small,f p
  have rc {p : ℕ} (h : p∈R) : p ∈ n.primeFactors := (Finset.mem_erase.mp h).2
  have bound : c≤C := bounded_product small f B (fun p hp =>
    ⟨selfLe (rc (Finset.mem_filter.mp hp).1),(Finset.mem_filter.mp hp).2.le⟩)
  have pos : 0<c := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (rc (Finset.mem_filter.mp hp).1)).pos _)
  have absorb : c * f s ∈ A := hM c bound (f s) large pos s _ (Nat.prime_of_mem_primeFactors hs) (expPos hs) rfl
  have prodA : (∏ p ∈ rest, f p) ∈ A := by
    apply A.prod_mem
    intro p hp
    obtain ⟨hr,hu⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors (rc hr)
    simpa using hB p _ prime (expPos (rc hr)) (by exact Nat.le_of_not_gt hu)
  have partition : c*(∏ p ∈ rest,f p) = ∏ p ∈ R,f p :=
    Finset.prod_filter_mul_prod_filter_not R (fun p => f p<B) f
  have all : n=(c*f s)*(∏ p ∈ rest,f p) := calc
    n = _ := full
    _ = (∏ p ∈ R,f p)*f s := (Finset.prod_erase_mul _ _ hs).symm
    _ = _ := by rw [← partition]; ac_rfl
  rw [all]; exact A.mul_mem absorb prodA

end PairCofiniteness

namespace OMA.R_oeis_a053403_R1
open OMA.S_oeis_a053403

/-- With each fixed positive multiplier, all sufficiently large primes give
an attainable second coordinate. -/
def H1 : Prop := ∀ c : ℕ, 0<c → ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p → ∃ x, InP (x,c*p)

/-- With both multiplier and prime fixed, all sufficiently high exponents
give an attainable second coordinate. -/
def H2 : Prop := ∀ c : ℕ, 0<c → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053403.main := by
  intro h₁ h₂
  let A : Submonoid ℕ := {
    carrier := {n | ∃ x, InP (x,n)}
    one_mem' := ⟨1,InP.base⟩
    mul_mem' := by rintro a b ⟨u,hu⟩ ⟨v,hv⟩; exact ⟨u*v,InP.mul hu hv⟩ }
  obtain ⟨N,bound⟩ := PairCofiniteness.eventual A h₁ h₂
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra! large
  obtain ⟨x,hx⟩ := bound n large
  exact hn.2 ⟨(x,n),hx,Or.inr rfl⟩

end OMA.R_oeis_a053403_R1
