import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime

-- Credit: @PiggeryStudio
/-!
# The fixed-prime tower bound in the repeated-11 branch of Erdős 1052.

Every prime in the simple set can have at most one supplier. The new prime
factors at successive depths thus generate disjoint regions. A region with
no factor of 11 has a contribution given by a quotient of a power of two
by the product of its new roots. At positive even depths, the Mersenne
endpoints are too large to make that contribution. Such a depth spends
a factor of 11. If the prime base is 1 modulo 3, every positive depth
spends a factor of 11.
-/

private theorem forcedMember {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11)
    (hright : r ∣ 2^(a+1)*11^e*(∏ p ∈ P, p)) : r ∈ P := by
    rcases hr.dvd_mul.mp hright with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
      · exact (h11 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))).elim
    · obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
      exact (Nat.prime_dvd_prime_iff_eq hr (hP q hq).1).mp hdiv ▸ hq

private theorem layer_dvd {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a/2) :
    2^(2*d)+1 ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (d*k) := by rw [← hk]; exact ⟨a/4, by omega⟩
  have hko := (Nat.odd_mul.mp hodd).2
  have he : a = (2*d)*k := by rw [Nat.mul_assoc, ← hk]; omega
  simpa only [he, pow_mul, one_pow] using hko.nat_add_dvd_pow_add_pow (2^(2*d)) 1

private theorem seedMember {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*11^e*(∏ p ∈ P, p))
    (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11) (hd : r ∣ 2^a+1) : r ∈ P := by
  apply forcedMember hP hr h2 h11
  rw [← bal]
  exact hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))

private theorem simplePrimeSquareImpossible {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11)
    (h : r^2 ∣ 2^(a+1)*11^e*(∏ x ∈ P, x)) : False := by
  have hd : r ∣ 2^(a+1)*11^e*(∏ x ∈ P, x) :=
    by simpa only [pow_one] using (pow_dvd_pow r (by decide : 1 ≤ 2)).trans h
  have hmem := forcedMember hP hr h2 h11 hd
  have split : (∏ x ∈ P, x) = (∏ x ∈ P.erase r, x) * r :=
    (Finset.prod_erase_mul _ _ hmem).symm
  rw [split, ← Nat.mul_assoc, pow_two] at h
  have hr' := Nat.dvd_of_mul_dvd_mul_right hr.pos h
  exact (Finset.notMem_erase r P) (forcedMember (fun x hx => hP x (Finset.mem_of_mem_erase hx)) hr h2 h11 hr')

private theorem noElevenOfEven {a : ℕ} (ha : a % 4 = 2) : ¬ 11 ∣ 2 ^ a + 1 := by
  intro h
  have ha2 : a = a/2 + a/2 := by omega
  have d := Nat.mod_eq_zero_of_dvd h
  conv at d => lhs; lhs; lhs; rw [ha2, pow_add]
  rw [Nat.add_mod, Nat.mul_mod] at d
  have check : ∀ u : Fin 11, (u.val * u.val % 11 + 1 % 11) % 11 ≠ 0 := by decide
  exact check ⟨2 ^ (a/2) % 11, Nat.mod_lt _ (by decide)⟩ d

private theorem squareComponent {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*11^e*(∏ p ∈ P, p)) :
    Squarefree (2^a+1) := by
  have h2 : Nat.Coprime (2^a+1) 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    have po : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
    have := (Nat.dvd_add_right po).mp hd
    omega
  have h11 : Nat.Coprime (2^a+1) 11 :=
    (((by decide : Nat.Prime 11).coprime_iff_not_dvd).mpr (noElevenOfEven ha)).symm
  have co : Nat.Coprime (2^a+1) (2^(a+1)*11^e) :=
    Nat.coprime_mul_iff_right.mpr ⟨h2.pow_right _, h11.pow_right _⟩
  have hd : (2^a+1) ∣ (∏ p ∈ P, p) := by
    apply co.dvd_of_dvd_mul_left
    rw [← bal]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  apply Squarefree.squarefree_of_dvd hd
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (hP _ hp).1.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP _ hp).1 (hP _ hq).1).mpr hpq)


namespace Erdos1052PrimeChains

open Finset Relation

private def Edge (P : Finset ℕ) (source target : ℕ) : Prop :=
  source ∈ P ∧ target ∈ P ∧ target ∣ source + 1

private def Endpoint (P : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ P ∧ ∀ t, ¬ Edge P r t

private theorem decreases {P : Finset ℕ} (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    {r t : ℕ} (edge : Edge P r t) : t < r := by
  obtain ⟨hr, ht, hd⟩ := edge
  have rp := (hP r hr).1
  have hlt := rp.one_lt
  have tp := (hP t ht).1
  obtain ⟨k, hk⟩ := (hP r hr).1.odd_of_ne_two (hP r hr).2
  have even : 2 ∣ r+1 := ⟨k+1, by omega⟩
  have cop := (tp.odd_of_ne_two (hP t ht).2).coprime_two_right
  have dt := Nat.le_of_dvd (by omega : 0 < r+1) (cop.mul_dvd_of_dvd_of_dvd hd even)
  omega

private theorem noSharedParent {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x))
    {r t u : ℕ} (h1 : Edge P r u) (h2 : Edge P t u) : r=t := by
  by_contra ne
  have sub : ({r,t} : Finset ℕ) ⊆ P := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h1.1
    · exact h2.1
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  have hprod : (r+1)*(t+1) ∣ ∏ x ∈ P, (x+1) := by simpa [ne] using both
  have sq : u^2 ∣ ∏ x ∈ P, (x+1) := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul h1.2.2 h2.2.2).trans hprod
  have whole := sq.trans (dvd_mul_left _ ((2^a+1)*(1+11^e)))
  rw [bal] at whole
  exact simplePrimeSquareImpossible hP (hP u h1.2.1).1 (hP u h1.2.1).2
    (fun h => h11 (h ▸ h1.2.1)) whole

private theorem noParentOfRoot {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x))
    {r u : ℕ} (hu : u ∣ 2^a+1) (edge : Edge P r u) : False := by
  have first : u ∣ (2^a+1)*(1+11^e) := hu.trans (dvd_mul_right _ _)
  have last : u ∣ ∏ x ∈ P, (x+1) :=
    edge.2.2.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) edge.1)
  have sq : u^2 ∣ (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul first last
  rw [bal] at sq
  exact simplePrimeSquareImpossible hP (hP u edge.2.1).1 (hP u edge.2.1).2
    (fun h => h11 (h ▸ edge.2.1)) sq

private theorem rootPathUnique {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x))
    {r t : ℕ} (hr : r ∣ 2^a+1) (path : ReflTransGen (Edge P) r t) :
    ∀ {r'}, r' ∣ 2^a+1 → ReflTransGen (Edge P) r' t → r = r' := by
  induction path with
  | refl =>
      intro r' hr' path'
      rcases ReflTransGen.cases_tail path' with h | ⟨_, _, edge⟩
      · exact h
      · exact (noParentOfRoot hP h11 bal hr edge).elim
  | @tail predecessor target pre edge ih =>
      intro r' hr' path'
      rcases ReflTransGen.cases_tail path' with h | ⟨q, prev, last⟩
      · cases h
        exact (noParentOfRoot hP h11 bal hr' edge).elim
      · have eq := noSharedParent hP h11 bal edge last
        exact ih hr' (eq.symm ▸ prev)

/-- The simple odd primes whose successor is a power of two are Mersenne primes. -/
def mersenneMembers (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun t => (t+1).primeFactors ⊆ {2})

theorem mem_mersenneMembers {P : Finset ℕ} {t : ℕ} (mem : t ∈ mersenneMembers P) :
    ∃ l : ℕ, t+1 = 2^l := by
  have subset : (t+1).primeFactors ⊆ {2} := (Finset.mem_filter.mp mem).2
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero t) ?_⟩
  intro q prime hd
  exact Finset.mem_singleton.mp (subset (Nat.mem_primeFactors.mpr ⟨prime, hd, Nat.succ_ne_zero t⟩))

private theorem terminalType {a e t : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x))
    (endpoint : Endpoint P t) :
    11 ∣ t+1 ∨ t ∈ mersenneMembers P := by
  by_cases h11 : 11 ∣ t+1
  · exact Or.inl h11
  · right
    refine Finset.mem_filter.mpr ⟨endpoint.1, ?_⟩
    intro q hq
    by_contra h
    have q2 : q ≠ 2 := fun eq => h (Finset.mem_singleton.mpr eq)
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have q11 : q ≠ 11 := fun eq => h11 (eq ▸ hd)
    have hwhole : q ∣ 2^(a+1)*11^e*(∏ x ∈ P, x) := by
      rw [← bal]
      exact (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) endpoint.1)).trans
        (dvd_mul_left _ _)
    exact endpoint.2 q ⟨endpoint.1, forcedMember hP prime q2 q11 hwhole, hd⟩

private theorem countElevenTerminals {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x)) :
    (P.filter (fun t => 11 ∣ t+1)).card ≤ e := by
  let T := P.filter (fun t => 11 ∣ t+1)
  have dvdT : 11^T.card ∣ ∏ x ∈ T, (x+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (fun _ => 11) (fun x => x+1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have dvdP := dvdT.trans (Finset.prod_dvd_prod_of_subset T P (fun x : ℕ => x+1)
    (Finset.filter_subset _ _))
  have whole := dvdP.trans (dvd_mul_left _ ((2^a+1)*(1+11^e)))
  rw [bal] at whole
  have p11 : Nat.Prime 11 := by decide
  have coP : Nat.Coprime 11 (∏ x ∈ P, x) := by
    apply p11.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨q, hq, hdq⟩ := (p11.prime.dvd_finsetProd_iff _).mp hd
    exact h11 ((Nat.prime_dvd_prime_iff_eq p11 (hP q hq).1).mp hdq ▸ hq)
  have co2 : Nat.Coprime 11 (2^(a+1)) := (by decide : Nat.Coprime 11 2).pow_right _
  have co : Nat.Coprime (11^T.card) (2^(a+1)*(∏ x ∈ P, x)) :=
    (co2.mul_right coP).pow_left _
  have arranged : 11^T.card ∣ (2^(a+1)*(∏ x ∈ P, x))*11^e := by
    rwa [Nat.mul_right_comm]
  exact (Nat.pow_dvd_pow_iff_le_right p11.one_lt).mp (co.dvd_of_dvd_mul_left arranged)

private theorem forcedSuccessor {a e r t : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ x ∈ P, (x+1)) = 2^(a+1)*11^e*(∏ x ∈ P, x))
    (hr : r ∈ P) (tp : t.Prime) (t2 : t ≠ 2) (t11 : t ≠ 11)
    (div : t ∣ r+1) : t ∈ P := by
  apply forcedMember hP tp t2 t11
  rw [← bal]
  exact (div.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hr)).trans (dvd_mul_left _ _)

section PrimePowerDepth

private def Balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+11^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*11^e*(∏ q ∈ P, q)

private def layer (p k : ℕ) : ℕ := 2^(2*p^k)+1

private def freshRoots (p k : ℕ) : Finset ℕ :=
  (layer p (k+1)).primeFactors \ (layer p k).primeFactors

private noncomputable def region (P : Finset ℕ) (p k : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun t => ∃ r ∈ freshRoots p k, ReflTransGen (Edge P) r t)

private theorem mem_region {P : Finset ℕ} {p k t : ℕ} :
    t ∈ region P p k ↔ t ∈ P ∧ ∃ r ∈ freshRoots p k, ReflTransGen (Edge P) r t := by
  classical
  exact Finset.mem_filter

private theorem layer_step_dvd {p : ℕ} (hp : Odd p) (k : ℕ) :
    layer p k ∣ layer p (k+1) := by
  simpa [layer, pow_succ, Nat.mul_assoc, pow_mul] using
    hp.nat_add_dvd_pow_add_pow (2^(2*p^k)) 1

private theorem layer_mono {p k l : ℕ} (hp : Odd p) (h : k ≤ l) :
    (layer p k).primeFactors ⊆ (layer p l).primeFactors := by
  induction l, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ l _ ih =>
      exact ih.trans (Nat.primeFactors_mono (layer_step_dvd hp l) (by unfold layer; positivity))

private theorem root_dvd {a p j k r : ℕ} (ha : a % 4 = 2) (hd : p^j ∣ a/2) (hk : k < j)
    (hr : r ∈ freshRoots p k) : r ∣ 2^a+1 :=
  (Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).trans
    (layer_dvd ha ((pow_dvd_pow p (show k+1 ≤ j by omega)).trans hd))

private theorem root_mem {a e p j k r : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (bal : Balance a e P)
    (hd : p^j ∣ a/2) (hk : k < j) (hr : r ∈ freshRoots p k) : r ∈ P := by
  have div := root_dvd ha hd hk hr
  have r2 : r ≠ 2 := by
    intro eq
    subst r
    have even : 2 ∣ 2^a := dvd_pow_self _ (by omega)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right even).mp div)
  have r11 : r ≠ 11 := fun eq => noElevenOfEven ha (eq ▸ div)
  exact seedMember hP bal
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) r2 r11 div

private theorem region_closed {P : Finset ℕ} {p k r t : ℕ}
    (hr : r ∈ region P p k) (edge : Edge P r t) : t ∈ region P p k := by
  obtain ⟨_, seed, hseed, path⟩ := mem_region.mp hr
  exact mem_region.mpr ⟨edge.2.1, seed, hseed, path.tail edge⟩

private theorem region_has_parent {P : Finset ℕ} {p k t : ℕ}
    (ht : t ∈ region P p k) (hroot : t ∉ freshRoots p k) :
    ∃ r ∈ region P p k, Edge P r t := by
  obtain ⟨_, seed, hseed, path⟩ := mem_region.mp ht
  rcases ReflTransGen.cases_tail path with equal | ⟨r, before, edge⟩
  · exact (hroot (equal ▸ hseed)).elim
  · exact ⟨r, mem_region.mpr ⟨edge.1, seed, hseed, before⟩, edge⟩

private theorem regions_disjoint {a e p j k l : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : Balance a e P) (hp : Odd p) (hd : p^j ∣ a/2)
    (hkl : k < l) (hl : l < j) :
    Disjoint (region P p k) (region P p l) := by
  refine Finset.disjoint_left.mpr ?_
  intro t htk htl
  obtain ⟨_, r, hr, pk⟩ := mem_region.mp htk
  obtain ⟨_, s, hs, pl⟩ := mem_region.mp htl
  have eq := rootPathUnique hP h11 bal (root_dvd ha hd (hkl.trans hl) hr) pk
    (root_dvd ha hd hl hs) pl
  subst s
  exact (Finset.mem_sdiff.mp hs).2
    (layer_mono hp (show k+1 ≤ l by omega) (Finset.mem_sdiff.mp hr).1)

private theorem freshRoots_product {a e p j k : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (bal : Balance a e P)
    (hp : Odd p) (hd : p^j ∣ a/2) (hk : k < j) :
    (∏ q ∈ freshRoots p k, q) * layer p k = layer p (k+1) := by
  have hupper : layer p (k+1) ∣ 2^a+1 :=
    layer_dvd ha ((pow_dvd_pow p (show k+1 ≤ j by omega)).trans hd)
  have sq := squareComponent ha hP bal
  have sf1 := sq.squarefree_of_dvd ((layer_step_dvd hp k).trans hupper)
  have sf2 := sq.squarefree_of_dvd hupper
  have prod := Finset.prod_sdiff
    (f := fun q : ℕ => q) (layer_mono (p := p) hp (Nat.le_succ k))
  rw [Nat.prod_primeFactors_of_squarefree sf1, Nat.prod_primeFactors_of_squarefree sf2] at prod
  exact prod

private theorem freshRoots_nonempty {a e p j k : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (bal : Balance a e P)
    (hp : Odd p) (hp1 : 1 < p) (hd : p^j ∣ a/2) (hk : k < j) :
    (freshRoots p k).Nonempty := by
  by_contra! empty
  have prod := freshRoots_product ha hP bal hp hd hk
  rw [empty, Finset.prod_empty, one_mul] at prod
  have lt : layer p k < layer p (k+1) := Nat.add_lt_add_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self k)) (by decide))) 1
  exact lt.ne prod


-- Cancel the simple primes with an incoming edge.
private theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (r : ℕ) :
    (∏ q ∈ S, q).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => (hS q hq).ne_zero)]
  have zero (q : ℕ) (hq : q ∈ S) (ne : q ≠ r) : q.factorization r = 0 := by
    by_cases rp : r.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd
        (fun div => ne ((Nat.prime_dvd_prime_iff_eq rp (hS q hq)).mp div).symm)
    · exact Nat.factorization_eq_zero_of_not_prime q rp
  by_cases h : r ∈ S
  · rw [if_pos h, Finset.sum_eq_single r (fun q hq ne => zero q hq ne)
      (fun notMem => (notMem h).elim)]
    exact (hS r h).factorization_self
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun q hq => zero q hq (fun eq => h (eq ▸ hq)))

private theorem region_numerator {a e p j k : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : Balance a e P) (hd : p^j ∣ a/2) (hk : k < j)
    (clean : ∀ q ∈ region P p k, ¬11 ∣ q+1) :
    ∃ u : ℕ, (∏ q ∈ region P p k, (q+1)) = 2^u * ∏ q ∈ region P p k \ freshRoots p k, q := by
  let F := region P p k
  let T := F \ freshRoots p k
  let V := ∏ q ∈ F, (q+1)
  have hV : V ≠ 0 := by dsimp [V]; positivity
  have subset : T ⊆ P := fun _ hr => (mem_region.mp (Finset.mem_sdiff.mp hr).1).1
  have hT : (∏ q ∈ T, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q (subset hq)).1.ne_zero)
  have vDvd : V ∣ 2^(a+1)*11^e*(∏ q ∈ P, q) := by
    unfold Balance at bal
    rw [← bal]
    exact (Finset.prod_dvd_prod_of_subset F P _ (fun _ hq => (mem_region.mp hq).1)).trans
      (dvd_mul_left _ _)
  refine ⟨V.factorization 2, Nat.eq_of_factorization_eq hV
    (mul_ne_zero (pow_ne_zero _ (by decide)) hT) ?_⟩
  intro r
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hT, Finsupp.add_apply,
    factorization_prime_product (fun q hq => (hP q (subset hq)).1)]
  by_cases r2 : r = 2
  · subst r
    rw [if_neg (fun hr => (hP 2 (subset hr)).2 rfl), Nat.factorization_pow_self Nat.prime_two,
      add_zero]
  · have noPower : (2^V.factorization 2).factorization r = 0 := by
      by_cases rp : r.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun div =>
          r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow div)))
      · exact Nat.factorization_eq_zero_of_not_prime _ rp
    rw [noPower, zero_add]
    by_cases rT : r ∈ T
    · rw [if_pos rT]
      obtain ⟨q, hq, edge⟩ := region_has_parent (Finset.mem_sdiff.mp rT).1
        (Finset.mem_sdiff.mp rT).2
      have rP := (hP r (subset rT)).1
      have dvd : r ∣ V := edge.2.2.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hq)
      have low := (rP.dvd_iff_one_le_factorization hV).mp dvd
      have high : ¬2 ≤ V.factorization r := by
        intro two
        exact simplePrimeSquareImpossible hP rP r2 (fun eq => h11 (eq ▸ subset rT))
          (((rP.pow_dvd_iff_le_factorization hV).mpr two).trans vDvd)
      change V.factorization r = 1
      exact le_antisymm (by omega) low
    · rw [if_neg rT]
      by_cases rp : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro div
        obtain ⟨q, hq, qdiv⟩ := (rp.prime.dvd_finsetProd_iff _).mp div
        have r11 : r ≠ 11 := fun eq => clean q hq (eq ▸ qdiv)
        have edge : Edge P q r :=
          ⟨(mem_region.mp hq).1, forcedSuccessor hP bal (mem_region.mp hq).1 rp r2 r11 qdiv, qdiv⟩
        have notRoot : r ∉ freshRoots p k := fun hr =>
          noParentOfRoot hP h11 bal (root_dvd ha hd hk hr) edge
        exact rT (Finset.mem_sdiff.mpr ⟨region_closed hq edge, notRoot⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ rp

private def ratio (F : Finset ℕ) : ℚ := ∏ q ∈ F, (1+1/(q : ℚ))

private theorem ratio_quotient {F : Finset ℕ} (pos : ∀ q ∈ F, 0 < q) :
    ratio F = (∏ q ∈ F, ((q : ℚ)+1)) / ∏ q ∈ F, (q : ℚ) := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have qp : (0 : ℚ) < q := by exact_mod_cast pos q hq
  field_simp

private theorem ratio_lt_two {a e : ℕ} {P F : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (bal : Balance a e P) (sub : F ⊆ P) :
    ratio F < 2 := by
  have mult (q : ℕ) : (1 : ℚ) ≤ 1+1/(q : ℚ) := le_add_of_nonneg_right (by positivity)
  have le : ratio F ≤ ratio P :=
    Finset.prod_le_prod_of_subset_of_one_le sub (fun q _ => by positivity) (fun q _ _ => mult q)
  apply lt_of_le_of_lt le
  unfold Balance at bal
  have cast := congrArg (fun n : ℕ => (n : ℚ)) bal
  simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at cast
  rw [ratio_quotient (fun q hq => (hP q hq).1.pos)]
  have denomPos : 0 < ∏ q ∈ P, (q : ℚ) :=
    Finset.prod_pos (fun q hq => by exact_mod_cast (hP q hq).1.pos)
  have numPos : 0 < ∏ q ∈ P, ((q : ℚ)+1) :=
    Finset.prod_pos (fun q _ => by positivity)
  have grow : (2 : ℚ)^a * 11^e < (2^a+1)*(1+11^e) := by
    have pa : 0 < (2 : ℚ)^a := by positivity
    have pe : 0 < (11 : ℚ)^e := by positivity
    ring_nf
    linarith
  have compare := mul_lt_mul_of_pos_right grow numPos
  have scale : 0 < (2 : ℚ)^a * 11^e := by positivity
  apply (div_lt_iff₀ denomPos).mpr
  apply (mul_lt_mul_iff_right₀ scale).mp
  rw [cast] at compare
  convert compare using 1
  rw [pow_succ]
  ring


private theorem ratio_factor_le {F : Finset ℕ} {q : ℕ} (hq : q ∈ F) :
    1+1/(q : ℚ) ≤ ratio F := by
  simpa only [ratio, Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le
      (f := fun t : ℕ => 1+1/(t : ℚ)) (Finset.singleton_subset_iff.mpr hq)
      (fun t _ => by positivity) (fun t _ _ => le_add_of_nonneg_right (by positivity)))

private theorem region_ratio {a e p j k : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : Balance a e P) (hp : Odd p) (hd : p^j ∣ a/2) (hk : k < j)
    (clean : ∀ q ∈ region P p k, ¬11 ∣ q+1) :
    ∃ u : ℕ, ratio (region P p k) =
      (2 : ℚ)^u / ((layer p (k+1) : ℚ)/(layer p k : ℚ)) := by
  let F := region P p k
  let S := freshRoots p k
  have sub : S ⊆ F := fun q hq =>
    mem_region.mpr ⟨root_mem ha hP bal hd hk hq, q, hq, .refl⟩
  have fpos (q : ℕ) (hq : q ∈ F) : 0 < q := (hP q (mem_region.mp hq).1).1.pos
  obtain ⟨u, hu⟩ := region_numerator ha hP h11 bal hd hk clean
  have num :
      (∏ q ∈ F, ((q : ℚ)+1)) = (2 : ℚ)^u * ∏ q ∈ F \ S, (q : ℚ) := by
    have cast := congrArg (fun n : ℕ => (n : ℚ)) hu
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using cast
  have roots :
      (∏ q ∈ S, (q : ℚ)) * (layer p k : ℚ) = (layer p (k+1) : ℚ) := by
    have cast := congrArg (fun n : ℕ => (n : ℚ)) (freshRoots_product ha hP bal hp hd hk)
    simpa only [Nat.cast_prod, Nat.cast_mul] using cast
  have split := Finset.prod_sdiff (f := fun q : ℕ => (q : ℚ)) sub
  have nz : (∏ q ∈ F \ S, (q : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun q hq => by exact_mod_cast (fpos q (Finset.mem_sdiff.mp hq).1).ne')
  have nk : (layer p k : ℚ) ≠ 0 := by unfold layer; push_cast; positivity
  have nl : (layer p (k+1) : ℚ) ≠ 0 := by unfold layer; push_cast; positivity
  have ns : (∏ q ∈ S, (q : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun q hq => by exact_mod_cast (fpos q (sub hq)).ne')
  refine ⟨u, ?_⟩
  change ratio F = _
  rw [ratio_quotient fpos, num, ← split, ← roots, mul_div_cancel_right₀ _ nk]
  rw [mul_comm ((2 : ℚ)^u)]
  exact mul_div_mul_left _ _ nz

private theorem layerCast {p k : ℕ} :
    ((layer p (k+1) : ℚ)/(layer p k : ℚ)) =
      (((2 : ℚ)^(2*p^k))^p+1)/((2 : ℚ)^(2*p^k)+1) := by
  unfold layer
  push_cast
  rw [pow_succ p k, ← Nat.mul_assoc, pow_mul]

-- The quotient fixes the only possible power of two.
private theorem clean_ratio_estimate {B D R : ℚ} {n u p : ℕ}
    (hb : B = (2 : ℚ)^n) (big : 4 ≤ B) (hp : 3 ≤ p)
    (hD : D = (B^p+1)/(B+1)) (hR : R = (2 : ℚ)^u/D)
    (oneR : 1 < R) (twoR : R < 2) :
    R < 1+1/B ∧ 2/(3*B) < 1-1/R := by
  let T := B^(p-1)
  have Bpos : 0 < B := by linarith
  have B1 : 1 ≤ B := by linarith
  have hBp : B^p = T*B := by
    change B^p = B^(p-1)*B
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have tLower : 4*B ≤ T := by
    calc
      4*B ≤ B^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right big Bpos.le
      _ ≤ T := pow_le_pow_right₀ B1 (by omega)
  have Tpos : 0 < T := by dsimp [T]; positivity
  have T1 : 1 < T := by linarith
  have plus : 0 < B+1 := by positivity
  have hDmul : D*(B+1) = T*B+1 := by
    rw [hD, hBp, div_mul_cancel₀ _ plus.ne']
  have dLow : T/2 < D := by
    apply (mul_lt_mul_iff_left₀ plus).mp
    rw [hDmul]
    nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) Tpos.le]
  have dHigh : D < T := by
    apply (mul_lt_mul_iff_left₀ plus).mp
    rw [hDmul]
    linarith
  have Dpos : 0 < D := lt_trans (by positivity) dLow
  have powLow : D < (2 : ℚ)^u := by
    rw [hR] at oneR
    simpa only [one_mul] using (lt_div_iff₀ Dpos).mp oneR
  have powHigh : (2 : ℚ)^u < 2*D := by
    rw [hR] at twoR
    exact (div_lt_iff₀ Dpos).mp twoR
  let v := n*(p-1)
  have tPow : T = (2 : ℚ)^v := by simp only [T, v, hb, pow_mul]
  have same : u = v := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lower | upper
    · have powLe : (2 : ℚ)^(u+1) ≤ (2 : ℚ)^v :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [← tPow, pow_succ] at powLe
      linarith
    · have powLe : (2 : ℚ)^(v+1) ≤ (2 : ℚ)^u :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ← tPow] at powLe
      linarith
  rw [same, ← tPow] at hR
  constructor
  · have upper : T/D < (B+1)/B := by
      apply (div_lt_div_iff₀ Dpos Bpos).mpr
      linarith only [hDmul]
    rw [hR]
    convert upper using 1
    field_simp
  · have hInv : 1/R = D/T := by rw [hR, one_div_div]
    have eq : 1-D/T = (T-1)/(T*(B+1)) := by
      rw [hD, hBp]
      field_simp
      ring
    rw [hInv, eq]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ B-3 by linarith) Tpos.le]


private def weight (q : ℕ) : ℚ := 1/((q : ℚ)-1)

private theorem ratio_complement_le_sum (F : Finset ℕ) :
    1-1/ratio F ≤ ∑ q ∈ F, 1/(q : ℚ) := by
  classical
  induction F using Finset.induction_on with
  | empty => norm_num [ratio]
  | insert q T qT IH =>
      simp only [ratio, Finset.prod_insert qT, one_div, mul_inv_rev, Finset.sum_insert qT] at *
      let x := (q : ℚ)⁻¹
      let y := (1+x)⁻¹
      let S := ∑ t ∈ T, (t : ℚ)⁻¹
      let I := (∏ t ∈ T, (1+(t : ℚ)⁻¹))⁻¹
      change 1-I*y ≤ x+S
      change 1-I ≤ S at IH
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hx1 : 0 < 1+x := by positivity
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hy1 : y ≤ 1 := by
        dsimp [y]
        rw [← one_div]
        apply (div_le_iff₀ hx1).mpr
        linarith
      have hS : 0 ≤ S := Finset.sum_nonneg (fun t _ => by positivity)
      have low : 1-y ≤ x := by
        have he : y*(1+x) = 1 := inv_mul_cancel₀ hx1.ne'
        apply (mul_le_mul_iff_left₀ hx1).mp
        rw [sub_mul, he]
        nlinarith [sq_nonneg x]
      calc
        1-I*y = (1-y)+(1-I)*y := by ring
        _ ≤ x+S := add_le_add low
          ((mul_le_mul_of_nonneg_right IH hy).trans (mul_le_of_le_one_right hS hy1))

private theorem edge_weight {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {q t : ℕ} (edge : Edge P q t) : weight q ≤ weight t / 2 := by
  have qp := (hP q edge.1).1.one_lt
  have tp := (hP t edge.2.1).1.one_lt
  obtain ⟨k, hk⟩ := (hP q edge.1).1.odd_of_ne_two (hP q edge.1).2
  have even : 2 ∣ q+1 := ⟨k+1, by omega⟩
  have cop := ((hP t edge.2.1).1.odd_of_ne_two (hP t edge.2.1).2).coprime_two_right
  have le := Nat.le_of_dvd (Nat.succ_pos q)
    (cop.mul_dvd_of_dvd_of_dvd edge.2.2 even)
  have rle : (2 : ℚ)*(t : ℚ) ≤ (q : ℚ)+1 := by
    exact_mod_cast (show 2*t ≤ q+1 by omega)
  have pq : (0 : ℚ) < (q : ℚ)-1 := sub_pos.mpr (by exact_mod_cast qp)
  have pt : (0 : ℚ) < 2*((t : ℚ)-1) :=
    mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast tp))
  unfold weight
  rw [show 1/((t : ℚ)-1)/2 = 1/(2*((t : ℚ)-1)) by
    rw [div_div, mul_comm ((t : ℚ)-1) 2]]
  apply (div_le_div_iff₀ pq pt).mpr
  linarith

private noncomputable def regionEndpoints (P : Finset ℕ) (p k : ℕ) : Finset ℕ := by
  classical
  exact (region P p k).filter (Endpoint P)

-- Charge each nonendpoint to one child. Distinct parents charge distinct children.
private theorem region_weight {a e p k : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P) (bal : Balance a e P) :
    (∑ q ∈ region P p k, 1/(q : ℚ)) ≤
      2*∑ q ∈ regionEndpoints P p k, weight q := by
  classical
  let F := region P p k
  let E := regionEndpoints P p k
  let I := F \ E
  have esub : E ⊆ F := Finset.filter_subset _ _
  have isub : I ⊆ F := Finset.sdiff_subset
  have haveChild (q : ℕ) (hq : q ∈ I) : ∃ t ∈ F, Edge P q t := by
    have hqF := isub hq
    have hqP := (mem_region.mp hqF).1
    by_contra! empty
    apply (Finset.mem_sdiff.mp hq).2
    exact Finset.mem_filter.mpr ⟨hqF, hqP, fun t edge => empty t (region_closed hqF edge) edge⟩
  let child (q : ℕ) := if hq : q ∈ I then Classical.choose (haveChild q hq) else 0
  have child_spec (q : ℕ) (hq : q ∈ I) : child q ∈ F ∧ Edge P q (child q) := by
    simpa only [child, dif_pos hq] using Classical.choose_spec (haveChild q hq)
  have inj : Set.InjOn child I := by
    intro q hq r hr eq
    exact noSharedParent hP h11 bal (child_spec q hq).2 (eq ▸ (child_spec r hr).2)
  have nonnegative (q : ℕ) (hq : q ∈ F) : 0 ≤ weight q := by
    have qp := (hP q (mem_region.mp hq).1).1.one_lt
    unfold weight
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast qp.le))
  have childBudget : (∑ q ∈ I, weight q) ≤ (∑ q ∈ F, weight q)/2 := by
    calc
      (∑ q ∈ I, weight q) ≤ ∑ q ∈ I, weight (child q)/2 :=
        Finset.sum_le_sum (fun q hq => edge_weight hP (child_spec q hq).2)
      _ = (∑ t ∈ I.image child, weight t)/2 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_image inj]
      _ ≤ (∑ q ∈ F, weight q)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
            exact (child_spec q hq).1)
          (fun t ht _ => nonnegative t ht)
  have spread : (∑ q ∈ I, weight q) + (∑ q ∈ E, weight q) = ∑ q ∈ F, weight q :=
    Finset.sum_sdiff esub
  have pointwise : (∑ q ∈ F, 1/(q : ℚ)) ≤ ∑ q ∈ F, weight q := by
    apply Finset.sum_le_sum
    intro q hq
    have qp := (hP q (mem_region.mp hq).1).1.one_lt
    have cast : (1 : ℚ) < q := by exact_mod_cast qp
    unfold weight
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  change (∑ q ∈ F, 1/(q : ℚ)) ≤ 2*∑ q ∈ E, weight q
  linarith

private theorem half_geom_bound (n : ℕ) : (∑ i ∈ Finset.range n, (1/2 : ℚ)^i) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← Finset.sum_mul]
      linarith

private theorem mersenne_weight {U : Finset ℕ} {L : ℕ} (hL : 3 ≤ L)
    (form : ∀ t ∈ U, ∃ l : ℕ, L ≤ l ∧ t+1 = 2^l) :
    (∑ t ∈ U, weight t) ≤ 8/(3*(2 : ℚ)^L) := by
  classical
  let exponent (t : ℕ) := if ht : t ∈ U then Classical.choose (form t ht) else 0
  have hex (t : ℕ) (ht : t ∈ U) : L ≤ exponent t ∧ t+1 = 2^exponent t := by
    simpa only [exponent, dif_pos ht] using Classical.choose_spec (form t ht)
  let offset (t : ℕ) := exponent t - L
  have decomp (t : ℕ) (ht : t ∈ U) : exponent t = L + offset t := by
    have := (hex t ht).1
    dsimp [offset]
    omega
  have inj : Set.InjOn offset U := by
    intro t ht s hs equal
    have same : exponent t = exponent s := by rw [decomp t ht, decomp s hs, equal]
    have et := (hex t ht).2
    have es := (hex s hs).2
    rw [same, ← es] at et
    omega
  have each (t : ℕ) (ht : t ∈ U) :
      weight t ≤ (4/3)/(2 : ℚ)^L * (1/2 : ℚ)^(offset t) := by
    have big : (8 : ℚ) ≤ 2^exponent t := by
      have low : 3 ≤ exponent t := hL.trans (hex t ht).1
      calc
        (8 : ℚ) = (2 : ℚ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) low
    have eq : (t : ℚ)+1 = (2 : ℚ)^exponent t := by exact_mod_cast (hex t ht).2
    have w : weight t = 1/((2 : ℚ)^exponent t-2) := by
      unfold weight
      congr 1
      linarith
    have compare : 1/((2 : ℚ)^exponent t-2) ≤ (4/3)/(2 : ℚ)^exponent t := by
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      linarith
    rw [w]
    refine compare.trans_eq ?_
    rw [decomp t ht, pow_add, div_pow, one_pow]
    field_simp
  let I := U.image offset
  let n := I.sup id + 1
  have sub : I ⊆ Finset.range n := by
    intro i hi
    apply Finset.mem_range.mpr
    have le := Finset.le_sup (f := id) hi
    exact Nat.lt_succ_of_le le
  have geo : (∑ i ∈ I, (1/2 : ℚ)^i) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
      (half_geom_bound n)
  calc
    (∑ t ∈ U, weight t) ≤ ∑ t ∈ U, (4/3)/(2 : ℚ)^L * (1/2 : ℚ)^(offset t) :=
      Finset.sum_le_sum each
    _ = (4/3)/(2 : ℚ)^L * (∑ i ∈ I, (1/2 : ℚ)^i) := by
      rw [Finset.mul_sum, Finset.sum_image inj]
    _ ≤ 8/(3*(2 : ℚ)^L) := by
      calc
        _ ≤ (4/3)/(2 : ℚ)^L * 2 := mul_le_mul_of_nonneg_left geo (by positivity)
        _ = _ := by ring


-- The first two candidate exponents give multiples of 7 and 3.
private theorem mersenne_exponent_lower {m l t : ℕ} (hm : 2 ≤ m) (mod : m % 3 = 1)
    (tBig : 2^(2*m) < t) (prime : t.Prime) (form : t+1 = 2^l) :
    2*m+3 ≤ l := by
  have expBig : 2*m < l := by
    by_contra! small
    have le : 2^l ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  have sixteen : 16 ≤ 2^(2*m) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2*m by omega)
  by_contra! small
  have eq : l = 2*m+1 ∨ l = 2*m+2 := by omega
  rcases eq with eq | eq
  · have d : 3 ∣ l := by omega
    have seven : 7 ∣ t := by
      simpa [← form] using Nat.pow_sub_one_dvd_pow_sub_one 2 d
    rcases prime.eq_one_or_self_of_dvd 7 seven with bad | bad <;> omega
  · have d : 2 ∣ l := by omega
    have three : 3 ∣ t := by
      simpa [← form] using Nat.pow_sub_one_dvd_pow_sub_one 2 d
    rcases prime.eq_one_or_self_of_dvd 3 three with bad | bad <;> omega

private theorem layer_uses_eleven {a e p j k : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : Balance a e P) (prime : p.Prime) (hp : 5 ≤ p) (hd : p^j ∣ a/2)
    (hk : k < j) (k1 : 1 ≤ k) (mMod : p^k % 3 = 1) :
    ∃ q ∈ region P p k, 11 ∣ q+1 := by
  by_contra! clean
  have hpOdd := prime.odd_of_ne_two (by omega)
  let m := p^k
  have hm : 2 ≤ m := by
    have le : p^1 ≤ p^k := Nat.pow_le_pow_right prime.pos (by omega)
    rw [pow_one] at le
    exact (show 2 ≤ p by omega).trans le
  let B := (2 : ℚ)^(2*m)
  have B4 : 4 ≤ B := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 2 ≤ 2*m by omega)
  obtain ⟨r, hr⟩ := freshRoots_nonempty ha hP bal hpOdd prime.one_lt hd hk
  have rP := root_mem ha hP bal hd hk hr
  have hrF : r ∈ region P p k := mem_region.mpr ⟨rP, r, hr, .refl⟩
  have factor : (1 : ℚ) < 1+1/(r : ℚ) := by
    have ppos : (0 : ℚ) < r := by exact_mod_cast (hP r rP).1.pos
    have inv : 0 < (1 : ℚ)/(r : ℚ) := by positivity
    linarith
  have oneR := factor.trans_le (ratio_factor_le hrF)
  have twoR := ratio_lt_two (F := region P p k) hP bal (fun _ qF => (mem_region.mp qF).1)
  obtain ⟨u, hu⟩ := region_ratio ha hP h11 bal hpOdd hd hk clean
  have estimates := clean_ratio_estimate (B := B) (n := 2*m) rfl B4
    (show 3 ≤ p by omega) (layerCast (p := p) (k := k)) hu oneR twoR
  have large (q : ℕ) (qF : q ∈ region P p k) : 2^(2*m) < q := by
    by_contra! small
    have cast : (q : ℚ) ≤ B := by
      change (q : ℚ) ≤ (2 : ℚ)^(2*m)
      exact_mod_cast small
    have qpos : (0 : ℚ) < q := by exact_mod_cast (hP q (mem_region.mp qF).1).1.pos
    have inv : 1/B ≤ 1/(q : ℚ) := by
      apply (div_le_div_iff₀ (by positivity) qpos).mpr
      simpa only [one_mul] using cast
    linarith [ratio_factor_le qF, estimates.1]
  classical
  have leaves (t : ℕ) (ht : t ∈ regionEndpoints P p k) :
      ∃ l : ℕ, 2*m+3 ≤ l ∧ t+1 = 2^l := by
    obtain ⟨tF, endpoint⟩ := Finset.mem_filter.mp ht
    rcases terminalType hP bal endpoint with dvd | mer
    · exact (clean t tF dvd).elim
    · obtain ⟨l, hl⟩ := mem_mersenneMembers mer
      exact ⟨l, mersenne_exponent_lower hm mMod (large t tF) (hP t endpoint.1).1 hl, hl⟩
  have tooSmall : (∑ q ∈ region P p k, 1/(q : ℚ)) ≤ 2/(3*B) := by
    calc
      (∑ q ∈ region P p k, 1/(q : ℚ)) ≤
          2*∑ q ∈ regionEndpoints P p k, weight q :=
        region_weight hP h11 bal
      _ ≤ 2*(8/(3*(2 : ℚ)^(2*m+3))) :=
        mul_le_mul_of_nonneg_left (mersenne_weight (by omega) leaves) (by norm_num)
      _ = 2/(3*B) := by
        rw [pow_add]
        change (2 : ℚ)*(8/(3*(B*2^3))) = 2/(3*B)
        norm_num
        ring
  exact (not_lt_of_ge ((ratio_complement_le_sum _).trans tooSmall)) estimates.2

private theorem even_index_mod_one {p : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (i : ℕ) :
    p^(2*i) % 3 = 1 := by
  have hpMod : p % 3 = 1 ∨ p % 3 = 2 := by
    have notDvd : ¬3 ∣ p := fun d =>
      (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
    omega
  have sq : p^2 ≡ 1 [MOD 3] := by
    change p^2 % 3 = 1
    rw [pow_two, Nat.mul_mod]
    rcases hpMod with res | res <;> rw [res]
  rw [pow_mul]
  simpa [Nat.ModEq] using sq.pow i

private theorem depth_le_with_stride {a e p j stride : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : Balance a e P) (prime : p.Prime) (hp : 5 ≤ p) (hd : p^j ∣ a/2)
    (stridePos : 0 < stride) (indexMod : ∀ i : ℕ, p^(stride*(i+1)) % 3 = 1) :
    j ≤ stride*(e+1) := by
  classical
  by_contra! large
  let I := Finset.range (e+1)
  let k (i : ℕ) := stride*(i+1)
  have klt (i : ℕ) (hi : i ∈ I) : k i < j := by
    have idx := Finset.mem_range.mp hi
    exact (Nat.mul_le_mul_left stride (show i+1 ≤ e+1 by omega)).trans_lt large
  have exists_q (i : ℕ) (hi : i ∈ I) : ∃ q ∈ region P p (k i), 11 ∣ q+1 :=
    layer_uses_eleven ha hP h11 bal prime hp hd (klt i hi)
      (Nat.mul_pos stridePos (Nat.succ_pos i)) (indexMod i)
  let sample (i : ℕ) := if hi : i ∈ I then Classical.choose (exists_q i hi) else 0
  have spec (i : ℕ) (hi : i ∈ I) : sample i ∈ region P p (k i) ∧ 11 ∣ sample i+1 := by
    simpa only [sample, dif_pos hi] using Classical.choose_spec (exists_q i hi)
  have inj : Set.InjOn sample I := by
    intro i hi l hl eq
    rcases lt_trichotomy i l with lt | same | gt
    · have kl : k i < k l :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right lt 1) stridePos
      have dis := regions_disjoint ha hP h11 bal (prime.odd_of_ne_two (by omega)) hd kl (klt l hl)
      exact (Finset.disjoint_left.mp dis (spec i hi).1 (eq ▸ (spec l hl).1)).elim
    · exact same
    · have kl : k l < k i :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right gt 1) stridePos
      have dis := regions_disjoint ha hP h11 bal (prime.odd_of_ne_two (by omega)) hd kl (klt i hi)
      exact (Finset.disjoint_left.mp dis (spec l hl).1 (eq.symm ▸ (spec i hi).1)).elim
  have card : I.card ≤ (P.filter (fun q => 11 ∣ q+1)).card :=
    Finset.card_le_card_of_injOn sample
      (fun i hi => Finset.mem_filter.mpr ⟨(mem_region.mp (spec i hi).1).1, (spec i hi).2⟩) inj
  have cap := card.trans (countElevenTerminals hP h11 bal)
  have contra : e+1 ≤ e := by simpa only [I, Finset.card_range] using cap
  omega

/-- For fixed exponent of 11, every prime-power tower has bounded depth. -/
theorem primePowerDepthBound {a e p j : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*11^e*(∏ q ∈ P, q))
    (prime : p.Prime) (hd : p^j ∣ a/2) :
    j ≤ 2*e+2 := by
  by_cases big : 5 ≤ p
  · have h := depth_le_with_stride ha hP h11 bal prime big hd
      (stride := 2) (by decide) (fun i => even_index_mod_one prime big (i+1))
    omega
  by_cases j0 : j = 0
  · omega
  have d : p ∣ a/2 :=
    (show p ∣ p^j from dvd_pow_self p (by omega)).trans hd
  have p23 : p = 2 ∨ p = 3 := by
    have p2 := prime.two_le
    have p4 : p ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ prime)
    omega
  rcases p23 with rfl | rfl
  · omega
  · have dvd : 13 ∣ 2^a+1 := (by decide : 13 ∣ 2^(2*3)+1).trans (layer_dvd ha d)
    exact (h13 (seedMember hP bal (by decide) (by decide) (by decide) dvd)).elim

/-- Bases congruent to 1 modulo 3 need a factor of 11 at every positive depth. -/
theorem primePowerDepthBoundModOne {a e p j : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*11^e*(∏ q ∈ P, q))
    (prime : p.Prime) (pmod : p % 3 = 1) (hd : p^j ∣ a/2) :
    j ≤ e+1 := by
  have hp : 5 ≤ p := by
    have p2 := prime.two_le
    have p4 : p ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ prime)
    omega
  have modEq : p ≡ 1 [MOD 3] := pmod
  have perIndex (i : ℕ) : p^(1*(i+1)) % 3 = 1 := by
    simpa only [Nat.ModEq, one_pow, Nat.reduceMod] using modEq.pow (1*(i+1))
  simpa only [one_mul] using depth_le_with_stride ha hP h11 bal prime hp hd
    (stride := 1) (by decide) perIndex

/-- The depth limit uses every layer when the base is 1 modulo 3. -/
def primePowerDepthLimit (p e : ℕ) : ℕ :=
  if p % 3 = 1 then e+1 else 2*e+2

/-- Uniform bound for all prime factors in the fixed-p fixed-e step. -/
theorem primePowerFactorBound {a e p j q : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*11^e*(∏ r ∈ P, r))
    (prime : p.Prime) (hd : p^j ∣ a/2) (hq : q ∣ 2^(2*p^j)+1) :
    q ≤ 2^(2*p^(primePowerDepthLimit p e))+1 := by
  have h : j ≤ primePowerDepthLimit p e := by
    unfold primePowerDepthLimit
    split
    · exact primePowerDepthBoundModOne ha hP h11 bal prime (by assumption) hd
    · exact primePowerDepthBound ha hP h11 h13 bal prime hd
  have hpow := Nat.pow_le_pow_right prime.pos h
  have hexp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hpow)
  exact (Nat.le_of_dvd (Nat.succ_pos _) hq).trans (Nat.add_le_add_right hexp 1)


/-- Mersenne primes reachable from the prime factors of a given layer. -/
noncomputable def towerReachableMersenne (P : Finset ℕ) (p j : ℕ) : Finset ℕ := by
  classical
  exact (mersenneMembers P).filter
    (fun t => ∃ r ∈ (layer p j).primeFactors, ReflTransGen (Edge P) r t)

private theorem path_le {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {r t : ℕ} (path : ReflTransGen (Edge P) r t) : t ≤ r := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact (decreases hP edge).le.trans ih

/-- A single finite set of Mersenne candidates for all balances with parameters p and e. -/
def possibleMersenneEndpoints (p e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*p^(primePowerDepthLimit p e))).image (fun l => 2^l-1)

/-- Every reachable Mersenne prime belongs to the same candidate set,
independently of a, P, and the feasible depth j. -/
theorem towerReachableMersenneSubset {a e p j : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*11^e*(∏ r ∈ P, r))
    (prime : p.Prime) (hd : p^j ∣ a/2) :
    towerReachableMersenne P p j ⊆ possibleMersenneEndpoints p e := by
  classical
  let N := 2*p^(primePowerDepthLimit p e)
  intro t ht
  obtain ⟨mer, r, hr, path⟩ := Finset.mem_filter.mp ht
  obtain ⟨l, form⟩ := mem_mersenneMembers mer
  have rootLe := primePowerFactorBound ha hP h11 h13 bal prime hd
    (Nat.dvd_of_mem_primeFactors hr)
  have tLe := (path_le hP path).trans rootLe
  have N2 : 2 ≤ N := Nat.mul_le_mul_left 2 (Nat.one_le_pow _ _ prime.pos)
  have pow4 : 4 ≤ 2^N :=
    Nat.pow_le_pow_right (by decide : 0 < 2) N2
  have strict : t+1 < 2^(N+1) := by
    change t ≤ 2^N+1 at tLe
    rw [pow_succ]
    omega
  have le : l ≤ N := by
    by_contra! h
    have lower : 2^(N+1) ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have l1 : 1 ≤ l := by
    by_contra! h
    have lt : 1 < t := (hP t (Finset.mem_filter.mp mer).1).1.one_lt
    have l0 : l = 0 := by omega
    rw [l0, pow_zero] at form
    omega
  exact Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨l1, le⟩, by omega⟩

theorem possibleMersenneEndpoints_card (p e : ℕ) :
    (possibleMersenneEndpoints p e).card ≤ 2*p^(primePowerDepthLimit p e) := by
  unfold possibleMersenneEndpoints
  exact Finset.card_image_le.trans (by simp)

/-- The number of reachable Mersenne primes is bounded for fixed p and e. -/
theorem towerReachableMersenneBound {a e p j : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*11^e*(∏ r ∈ P, r))
    (prime : p.Prime) (hd : p^j ∣ a/2) :
    (towerReachableMersenne P p j).card ≤ 2*p^(primePowerDepthLimit p e) :=
  (Finset.card_le_card (towerReachableMersenneSubset ha hP h11 h13 bal prime hd)).trans
    (possibleMersenneEndpoints_card p e)

end PrimePowerDepth
end Erdos1052PrimeChains


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro e _ _ p
  refine ⟨2^(2*p^(Erdos1052PrimeChains.primePowerDepthLimit p e))+1, ?_⟩
  intro a P _ ha hP h11 _ h13 bal prime _ _ j hd q _ hq
  exact Erdos1052PrimeChains.primePowerFactorBound ha hP h11 h13 bal prime hd hq

