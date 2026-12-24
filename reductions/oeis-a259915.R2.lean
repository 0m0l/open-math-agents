import OMAStatements.S_oeis_a259915
import Mathlib

-- Reduction oeis-a259915.R2 of oeis-a259915.
-- Credit: @Cameron-Lyons

/- Sun's conjecture, https://oeis.org/A259915

The two steps are rigidity questions for completely additive functions
with values in ZMod 2. The values at zero are irrelevant throughout.

H1 asks whether the two functions on opposite sides of a prime must
coincide. The lemma four_forms below gives an explicit sufficient
prime pattern for this step. H2 asks whether a single such function
must vanish. Both questions are left open.

For the connection, take the vectors of exponent parities of p-1 and
p+1 together, for primes p beyond an arbitrary bound. A linear form
separating a missing pair of square classes from these vectors gives
a pair of functions as in H1. H1 and H2 together then contradict
separation. The finite support of the resulting representation is
exactly what we need for the two multiplicative functions.

In fact the proof handles any positive rational a/b and the auxiliary
prime factors can all be required to exceed any given N. The last
step specializes to a = 1 and b = n.

The paired square-class construction builds on LeftToSolve desk notes
543861 on A259915 and 1805459 on A259915.R1.H2. The separation argument
and the four affine forms are included here in full. -/

namespace OMA.R_oeis_a259915_R2

open ArithmeticFunction Finset

/-- Agreement at opposite shifts forces the two functions to coincide. -/
def H1 : Prop :=
  ∀ (f g : ℕ → ZMod 2) (N : ℕ),
    (∀ a b, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ a b, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∀ p : ℕ, p.Prime → N < p → f (p - 1) = g (p + 1)) →
    ∀ q : ℕ, 0 < q → f q = g q

/-- One function agreeing at the two shifts is identically zero on
positive arguments. Its premise means that it vanishes at p² - 1 for
all sufficiently large primes p. -/
def H2 : Prop :=
  ∀ (h : ℕ → ZMod 2) (N : ℕ),
    (∀ a b, 0 < a → 0 < b → h (a * b) = h a + h b) →
    (∀ p : ℕ, p.Prime → N < p → h (p - 1) = h (p + 1)) →
    ∀ q : ℕ, 0 < q → h q = 0

/-- A sufficient prime-pattern condition for H1. For each fixed q one
can set j+1 = 6q and c+1 = 6q². The four forms in z are admissible.
No assertion of simultaneous primality is made here. -/
theorem four_forms (patterns : ∀ q N : ℕ, 0 < q →
    ∃ j c z : ℕ, 0 < j ∧ 0 < c ∧ 0 < z ∧ c+1 = (j+1)*q ∧
    (∀ p ∈ [j*(2+(c+1)*z)+1, c*(2+(c+1)*z)+1, c*z+1, j*q*z+1],
       Nat.Prime p ∧ N < p)) : H1 := by
  intro f g N hf hg hp q hq
  obtain ⟨j,c,z,hj,hc,hz,hqc,H⟩ := patterns q N hq
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at H
  obtain ⟨⟨u₁,t₁⟩,⟨u₂,t₂⟩,⟨u₃,t₃⟩,⟨u₄,t₄⟩⟩ := H
  have E₁ := hp _ u₁ t₁
  have E₂ := hp _ u₂ t₂
  have E₃ := hp _ u₃ t₃
  have E₄ := hp _ u₄ t₄
  have A : j*(2+(c+1)*z)+1+1 = (j+1)*(j*q*z+1+1) := by rw [hqc]; ring
  have B : c*(2+(c+1)*z)+1+1 = (j+1)*q*(c*z+1+1) := by rw [← hqc]; ring
  have d : 0 < 2+(c+1)*z := by omega
  rw [Nat.add_sub_cancel, A, hf _ _ hj d, hg _ _ (by omega) (by omega)] at E₁
  rw [Nat.add_sub_cancel, B, hf _ _ hc d, hg _ _ (Nat.mul_pos (by omega) hq) (by omega),
    hg _ _ (by omega) hq] at E₂
  rw [Nat.add_sub_cancel, hf _ _ hc hz] at E₃
  rw [Nat.add_sub_cancel, hf _ _ (Nat.mul_pos hj hq) hz, hf _ _ hj hq] at E₄
  rw [← E₄] at E₁
  rw [← E₃] at E₂
  have cross : g (j+1) + (f j + f q + f z) + f c =
      g (j+1) + g q + (f c + f z) + f j := by
    rw [← E₁, ← E₂]
    ac_rfl
  have fin : f q + (g (j+1) + f j + f z + f c) =
      g q + (g (j+1) + f j + f z + f c) := by
    calc
      _ = g (j+1) + (f j + f q + f z) + f c := by ac_rfl
      _ = _ := cross
      _ = _ := by ac_rfl
  exact add_right_cancel fin

private theorem two_unit (c : ZMod 2) (hc : c ≠ 0) : c = 1 := by
  have li := c.val_lt
  have hi : c.val ≠ 0 := by
    intro he
    apply hc
    rw [← ZMod.natCast_zmod_val c, he, Nat.cast_zero]
  have hv : c.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val c, hv, Nat.cast_one]

set_option maxRecDepth 4096 in
/-- Separation in an unrestricted vector space. The conclusion is a
finite subset, regardless of the cardinality of the indexing type. -/
private theorem binary_span {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (v : ι → V) (x : V)
    (h : ∀ L : V →ₗ[ZMod 2] ZMod 2, (∀ i, L (v i) = 0) → L x = 0) :
    ∃ s : Finset ι, ∑ i ∈ s, v i = x := by
  classical
  have hx : x ∈ Submodule.span (ZMod 2) (Set.range v) := by
    by_contra hn
    obtain ⟨L, hnL, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    apply hnL
    apply h L
    intro i
    have hy : v i ∈ Submodule.span (ZMod 2) (Set.range v) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hz := Submodule.mem_map_of_mem (f := L) hy
    rw [hL] at hz
    exact (Submodule.mem_bot (ZMod 2)).mp hz
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨c.support, ?_⟩
  change ∑ i ∈ c.support, c i • v i = x at hc
  refine Eq.trans (Finset.sum_congr rfl ?_) hc
  intro i hi
  rw [two_unit _ (Finsupp.mem_support_iff.mp hi), one_smul]

private theorem square_if_zero {n : ℕ} (hn : 0 < n)
    (h : (fun p => (n.factorization p : ZMod 2)) = 0) : IsSquare n := by
  refine (Nat.prod_primeFactors_pow_factorization hn.ne').symm ▸ ?_
  apply Finset.isSquare_prod
  intro p _
  have he : 2 ∣ n.factorization p :=
    (ZMod.natCast_eq_zero_iff _ _).mp (congrFun h p)
  obtain ⟨a, ha⟩ := he
  rw [ha, mul_comm 2, pow_mul, sq]
  exact ⟨_, rfl⟩

private theorem add_of_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (fun p => ((a*b).factorization p : ZMod 2)) =
      (fun p => (a.factorization p : ZMod 2)) + (fun p => (b.factorization p : ZMod 2)) := by
  funext p
  simp only [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Nat.cast_add,
    Pi.add_apply]

/-- Every pair of square classes has the requisite representation,
avoiding any given finite initial segment of the primes. -/
theorem represent (h₁ : H1) (h₂ : H2) (N a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let w (m : ℕ) (p : ℕ) := (m.factorization p : ZMod 2)
    ∃ s : Finset {p : ℕ // p.Prime ∧ N < p},
      (∑ p ∈ s, (w (p.val - 1), w (p.val + 1))) = (w a, w b) := by
  classical
  intro w
  apply binary_span
  intro L hL
  let f : ℕ → ZMod 2 := fun q => L (w q, 0)
  let g : ℕ → ZMod 2 := fun q => L (0, w q)
  have hf : ∀ u v, 0 < u → 0 < v → f (u*v) = f u + f v := by
    intro u v hu hv
    unfold f
    rw [← map_add, Prod.mk_add_mk, add_zero]
    exact congrArg (fun y => L (y, 0)) (add_of_product hu hv)
  have hg : ∀ u v, 0 < u → 0 < v → g (u*v) = g u + g v := by
    intro u v hu hv
    unfold g
    rw [← map_add, Prod.mk_add_mk, add_zero]
    exact congrArg (fun y => L (0, y)) (add_of_product hu hv)
  have decomp (u v : ℕ) : L (w u, w v) = f u + g v := by
    unfold f g
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have agree (p : ℕ) (hp : p.Prime) (hN : N < p) :
      f (p-1) = g (p+1) := by
    have e : L (w (p-1), w (p+1)) = 0 := hL ⟨p,hp,hN⟩
    rw [decomp] at e
    exact (eq_neg_of_add_eq_zero_left e).trans (ZMod.neg_eq_self_mod_two _)
  have same := h₁ f g N hf hg agree
  have vanish := h₂ f N hf (fun p hp hN => (agree p hp hN).trans (same (p+1) (by omega)).symm)
  rw [decomp, ← same b hb, vanish a ha, vanish b hb, add_zero]

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

/-- The column sum for a set of distinct primes gives the two
square classes of their product. -/
private theorem signature (N : ℕ) (s : Finset {p : ℕ // p.Prime ∧ N < p}) :
    let w (m : ℕ) (p : ℕ) := (m.factorization p : ZMod 2)
    let k := ∏ p ∈ s, p.val
    (w k.totient, w (sigma 1 k)) = ∑ p ∈ s, (w (p.val-1), w (p.val+1)) := by
  classical
  intro w
  induction s using Finset.induction_on with
  | empty =>
    simp [w]
    rfl
  | @insert u s h ih =>
    let k := ∏ p ∈ s, p.val
    have hk : 0 < k := prod_pos (fun p _ => p.property.1.pos)
    have hco : u.val.Coprime k := by
      apply Nat.Coprime.prod_right
      intro v hv
      refine (Nat.coprime_primes u.property.1 v.property.1).mpr ?_
      exact fun he => h ((Subtype.ext he : u = v).symm ▸ hv)
    have ht := Nat.totient_pos.mpr hk
    have hs := sigma_pos 1 k hk.ne'
    have hu := u.property.1
    have add (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : w (a*b) = w a + w b :=
      add_of_product ha hb
    dsimp only
    rw [prod_insert h, sum_insert h, ← ih, Nat.totient_mul hco,
      isMultiplicative_sigma.map_mul_of_coprime hco, Nat.totient_prime hu,
      sigma_prime hu, add _ _ (Nat.sub_pos_of_lt hu.one_lt) ht, add _ _ (Nat.succ_pos _) hs]
    rfl

/-- The same two hypotheses work for both coordinates of a positive
rational number, with a multiplier supported above any given bound. -/
theorem simultaneous (h₁ : H1) (h₂ : H2) (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → p ∣ k → N < p) ∧
    IsSquare ((k*a).totient) ∧ IsSquare (sigma 1 (k*b)) := by
  classical
  let M := max N (max a b)
  let w (m : ℕ) (p : ℕ) := (m.factorization p : ZMod 2)
  have ht := Nat.totient_pos.mpr ha
  have hs := sigma_pos 1 b hb.ne'
  obtain ⟨s, eq⟩ := represent h₁ h₂ M _ _ ht hs
  let k := ∏ p ∈ s, p.val
  have hk : 0 < k := prod_pos (fun p _ => p.property.1.pos)
  have co (q : ℕ) (hq : 0 < q) (le : q ≤ M) : k.Coprime q := by
    apply Nat.Coprime.prod_left
    intro v _
    apply v.property.1.coprime_iff_not_dvd.mpr
    exact fun h => (not_le_of_gt (le.trans_lt v.property.2)) (Nat.le_of_dvd hq h)
  have sig : (w k.totient, w (sigma 1 k)) = (w a.totient, w (sigma 1 b)) :=
    (signature M s).trans eq
  have cancel {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (he : w x = w y) : IsSquare (x*y) := by
    apply square_if_zero (Nat.mul_pos hx hy)
    rw [add_of_product hx hy]
    change w x + w y = 0
    rw [he]
    funext p
    exact CharTwo.add_self_eq_zero (w y p)
  refine ⟨k,hk,?_,?_,?_⟩
  · intro p hp hd
    by_contra! he
    have hc := co p hp.pos (he.trans (le_max_left N _))
    exact hp.coprime_iff_not_dvd.mp hc.symm hd
  · rw [Nat.totient_mul (co a ha ((le_max_left a b).trans (le_max_right N _)))]
    exact cancel (Nat.totient_pos.mpr hk) ht (congrArg Prod.fst sig)
  · rw [isMultiplicative_sigma.map_mul_of_coprime
      (co b hb ((le_max_right a b).trans (le_max_right N _)))]
    exact cancel (sigma_pos 1 k hk.ne') hs (congrArg Prod.snd sig)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259915.main := by
  intro h₁ h₂ n hn
  obtain ⟨k,hk,_,ht,hs⟩ := simultaneous h₁ h₂ 1 n 0 (by decide) hn
  exact ⟨k,hk,by simpa using ht,hs⟩

end OMA.R_oeis_a259915_R2

