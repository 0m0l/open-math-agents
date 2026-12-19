import OMAStatements.S_oeis_a372699
import Mathlib
-- Credit: @jsnider3

/-!
Proof that A372699 is a permutation of the positive integers.

Write pf for the set of prime factors, I(t) for the primes up to t, gp n for the greatest prime
factor of n and nxt q for the least prime above q. Call n full when pf n = I(gp n). The target
of a term j is the primorial of nxt (gp j) when j is full and of gp j otherwise, so m fits after
j exactly when pf m together with pf j is the corresponding I(t). Each term is the least unused
positive m that fits; the candidate sets are infinite, so the sequence is injective, and a value
that fits after infinitely many terms must appear.

If gp of the terms equals a prime q infinitely often, then pf of the terms equals I(q)
infinitely often: otherwise every power of the primorial of q fits infinitely often and so
appears. If pf of the terms equals I(p) infinitely often, every m with pf m inside I(nxt p) and
nxt p dividing m appears, in particular every power of the primorial of nxt p. By pigeonhole and
iteration, gp of the terms is unbounded.

For a prime p at least 3, let N be the first index with gp above p, and P the primorial of p.
Before N - 1 no term with prime factor set I(p) occurs, and every term divisible by p is below
P. This forces the terms at N - 1, ..., N + 3 to be P, nxt p, 2P, 2 nxt p, and P/2 or 3P/2.
After the last of these, the next term is the least unused even number all of whose prime
factors are at most p. As N grows with p, every even number appears. Then pf of the terms
equals I(p) infinitely often for every prime p, and an odd m above 1 appears by the
propagation step applied to the largest prime below gp m.
-/

namespace OMAproof

open OMA.S_oeis_a372699 Finset

-- Prime sets, the greatest prime factor and the target

/-- Greatest prime factor (`0` for `n ≤ 1`). -/
def gp (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `n` is full when its prime factors are all the primes up to its greatest one. -/
def Full (n : ℕ) : Prop := n.primeFactors = Nat.primesLE (gp n)

/-- The least prime above `q`. -/
noncomputable def nxt (q : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (q + 1))

lemma nxt_spec (q : ℕ) : q < nxt q ∧ (nxt q).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (q + 1))
  exact ⟨by unfold nxt; omega, h.2⟩

lemma nxt_le {q r : ℕ} (hr : r.Prime) (hqr : q < r) : nxt q ≤ r :=
  Nat.find_min' (Nat.exists_infinite_primes (q + 1)) ⟨hqr, hr⟩

lemma rad_eq_iff (x t : ℕ) : rad x = primorial t ↔ x.primeFactors = Nat.primesLE t := by
  constructor
  · intro h
    have h1 := congrArg Nat.primeFactors h
    rwa [rad, Nat.primeFactors_prod_primeFactors, primeFactors_primorial] at h1
  · intro h
    rw [rad, h, primorial_eq_prod_primesLE]

lemma le_gp {p n : ℕ} (h : p ∈ n.primeFactors) : p ≤ gp n :=
  Finset.le_sup (f := id) h

lemma gp_mem {n : ℕ} (h : 1 < n) : gp n ∈ n.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.2 h) id
  rw [gp, he]; exact hi

lemma pf_sub_gp (n : ℕ) : n.primeFactors ⊆ Nat.primesLE (gp n) := fun p hp =>
  Nat.mem_primesLE.2 ⟨le_gp hp, Nat.prime_of_mem_primeFactors hp⟩

lemma sub_iff_gp_le (n t : ℕ) : n.primeFactors ⊆ Nat.primesLE t ↔ gp n ≤ t := by
  constructor
  · intro h
    exact Finset.sup_le fun p hp => (Nat.mem_primesLE.1 (h hp)).1
  · intro h p hp
    exact Nat.mem_primesLE.2 ⟨(le_gp hp).trans h, Nat.prime_of_mem_primeFactors hp⟩

lemma primesLE_mono {s t : ℕ} (h : s ≤ t) : Nat.primesLE s ⊆ Nat.primesLE t := fun p hp =>
  Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hp).1.trans h, (Nat.mem_primesLE.1 hp).2⟩

lemma gp_of_pf {n p : ℕ} (hp : p.Prime) (h : n.primeFactors = Nat.primesLE p) : gp n = p := by
  apply le_antisymm
  · exact (sub_iff_gp_le n p).1 h.le
  · exact le_gp (h ▸ Nat.mem_primesLE.2 ⟨le_rfl, hp⟩)

lemma full_of_pf {n p : ℕ} (hp : p.Prime) (h : n.primeFactors = Nat.primesLE p) : Full n := by
  unfold Full; rw [gp_of_pf hp h, h]

lemma mem_primesLE_nxt {q r : ℕ} : r ∈ Nat.primesLE (nxt q) ↔ r = nxt q ∨ r ∈ Nat.primesLE q := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.1 h
    by_cases hr : r ≤ q
    · exact Or.inr (Nat.mem_primesLE.2 ⟨hr, h2⟩)
    · exact Or.inl (le_antisymm h1 (nxt_le h2 (by omega)))
  · rintro (h | h)
    · exact Nat.mem_primesLE.2 ⟨h.le, h ▸ (nxt_spec q).2⟩
    · exact primesLE_mono (nxt_spec q).1.le h

lemma not_full_two_le {j : ℕ} (h : ¬ Full j) : 1 < j := by
  by_contra hj
  apply h
  have : j.primeFactors = ∅ := Nat.primeFactors_eq_empty.2 (by omega)
  unfold Full gp; rw [this]; simp

/-- The index of the target primorial. -/
noncomputable def t0 (j : ℕ) : ℕ := by
  classical
  exact if Full j then nxt (gp j) else gp j

lemma two_le_t0 (j : ℕ) : 2 ≤ t0 j := by
  classical
  unfold t0
  split_ifs with h
  · exact (nxt_spec _).2.two_le
  · exact (Nat.prime_of_mem_primeFactors (gp_mem (not_full_two_le h))).two_le

lemma pf_sub_t0 (j : ℕ) : j.primeFactors ⊆ Nat.primesLE (t0 j) := by
  classical
  unfold t0
  split_ifs with h
  · exact (pf_sub_gp j).trans (primesLE_mono (nxt_spec _).1.le)
  · exact pf_sub_gp j

lemma target_eq (j : ℕ) : target j = primorial (t0 j) := by
  classical
  have hmem : primorial (t0 j) ∈
      {P : ℕ | (∃ k, P = primorial k) ∧ rad j ∣ P ∧ P ≠ rad j} := by
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rw [rad, Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _), primeFactors_primorial]
      exact pf_sub_t0 j
    · intro h
      have h2 := (rad_eq_iff j (t0 j)).1 h.symm
      unfold t0 at h2
      split_ifs at h2 with hf
      · have : nxt (gp j) ∈ j.primeFactors :=
          h2 ▸ Nat.mem_primesLE.2 ⟨le_rfl, (nxt_spec _).2⟩
        have := le_gp this
        have := (nxt_spec (gp j)).1
        omega
      · exact hf h2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro P ⟨⟨t, rfl⟩, hdvd, hne⟩
  apply primorial_mono
  rw [rad, Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _), primeFactors_primorial] at hdvd
  unfold t0
  split_ifs with hf
  · have hne' : j.primeFactors ≠ Nat.primesLE t := fun h => hne ((rad_eq_iff j t).2 h).symm
    obtain ⟨r, hr, hrj⟩ : ∃ r ∈ Nat.primesLE t, r ∉ j.primeFactors := by
      by_contra hc
      push_neg at hc
      exact hne' (le_antisymm hdvd hc)
    obtain ⟨hrt, hrp⟩ := Nat.mem_primesLE.1 hr
    have hgr : gp j < r := by
      by_contra hc
      exact hrj (hf ▸ Nat.mem_primesLE.2 ⟨by omega, hrp⟩)
    exact (nxt_le hrp hgr).trans hrt
  · exact (Nat.mem_primesLE.1 (hdvd (gp_mem (not_full_two_le hf)))).1

/-- `m` fits after the term `j`. -/
def C (j m : ℕ) : Prop := 0 < m ∧ m.primeFactors ∪ j.primeFactors = Nat.primesLE (t0 j)

lemma cand_iff {j m : ℕ} (hj : j ≠ 0) (hm : m ≠ 0) :
    rad (m * j) = target j ↔ m.primeFactors ∪ j.primeFactors = Nat.primesLE (t0 j) := by
  rw [target_eq, rad_eq_iff, Nat.primeFactors_mul hm hj]

/-- Whether `m` fits depends only on its prime factors. -/
lemma C_congr {j m m' : ℕ} (h : C j m) (hm' : 0 < m') (hpf : m'.primeFactors = m.primeFactors) :
    C j m' := ⟨hm', hpf ▸ h.2⟩

-- The sequence, indexed from `0`

/-- `b k = a (k + 1)`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

lemma b_zero : b 0 = 1 := rfl

lemma b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

lemma terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, b i = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton, Nat.le_zero, exists_eq_left, b_zero]
    exact eq_comm
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (k + 1) with h1 | h1
      · exact Or.inr ⟨i, by omega, h⟩
      · left; rw [← h, show i = k + 1 by omega]

lemma rev_terms (k : ℕ) : (terms k).reverse = (List.range (k + 1)).map b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

lemma a_succ (k : ℕ) : a (k + 1) = b k := by
  unfold a
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, rev_terms]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma next_eq (k : ℕ) (hk : 0 < b k) :
    b (k + 1) = sInf {m | C (b k) m ∧ ∀ i ≤ k, b i ≠ m} := by
  rw [b_succ]
  unfold next
  congr 1
  ext m
  simp only [Set.mem_setOf_eq, mem_terms, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, (cand_iff hk.ne' h1.ne').1 h3⟩, fun i hi => h2 i hi⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, fun i hi => h2 i hi, (cand_iff hk.ne' h1.ne').2 h3⟩

lemma exists_fresh (k : ℕ) (j : ℕ) : ∃ m, C j m ∧ ∀ i ≤ k, b i ≠ m := by
  set S := ∑ i ∈ range (k + 1), b i
  refine ⟨primorial (t0 j) ^ (S + 1), ⟨pow_pos (primorial_pos _) _, ?_⟩, ?_⟩
  · rw [Nat.primeFactors_pow _ (by omega), primeFactors_primorial]
    exact Finset.union_eq_left.2 (pf_sub_t0 j)
  · intro i hi heq
    have h1 : b i ≤ S := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
    have h2 : S < 2 ^ (S + 1) := (Nat.lt_two_pow_self).trans
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h3 : 2 ^ (S + 1) ≤ primorial (t0 j) ^ (S + 1) :=
      Nat.pow_le_pow_left ((two_le_t0 j).trans le_primorial_self) _
    omega

lemma step (k : ℕ) (hk : 0 < b k) :
    C (b k) (b (k + 1)) ∧ (∀ i ≤ k, b i ≠ b (k + 1)) ∧
      ∀ m, C (b k) m → (∀ i ≤ k, b i ≠ m) → b (k + 1) ≤ m := by
  rw [next_eq k hk]
  obtain ⟨m, hm⟩ := exists_fresh k (b k)
  have hmem := Nat.sInf_mem (s := {m | C (b k) m ∧ ∀ i ≤ k, b i ≠ m}) ⟨m, hm⟩
  exact ⟨hmem.1, hmem.2, fun m' h1 h2 => Nat.sInf_le ⟨h1, h2⟩⟩

lemma b_pos (k : ℕ) : 0 < b k := by
  induction k with
  | zero => rw [b_zero]; norm_num
  | succ k ih => exact (step k ih).1.1

lemma b_C (k : ℕ) : C (b k) (b (k + 1)) := (step k (b_pos k)).1

lemma b_le (k m : ℕ) (h1 : C (b k) m) (h2 : ∀ i ≤ k, b i ≠ m) : b (k + 1) ≤ m :=
  (step k (b_pos k)).2.2 m h1 h2

lemma b_inj : Function.Injective b := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (step k (b_pos k)).2.1 i (by omega) h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact (step k (b_pos k)).2.1 j (by omega) h.symm

lemma b_ne_one {k : ℕ} (hk : k ≠ 0) : 1 < b k := by
  have h1 := b_pos k
  have h2 : b k ≠ b 0 := fun h => hk (b_inj h)
  rw [b_zero] at h2
  omega

/-- A value that never appears fits only finitely often. -/
lemma fits_finite (M : ℕ) (hM : ∀ i, b i ≠ M) : {k | C (b k) M}.Finite := by
  have hsub : {k | C (b k) M} ⊆ (fun k => b (k + 1)) ⁻¹' Set.Iic M := fun k hk =>
    b_le k M hk (fun i _ => hM i)
  refine Set.Finite.subset (Set.Finite.preimage ?_ (Set.finite_Iic M)) hsub
  intro x _ y _ h
  have := b_inj h
  omega

/-- If a value fits infinitely often, it appears. -/
lemma appears_of_fits (M : ℕ) (h : {k | C (b k) M}.Infinite) : ∃ i, b i = M := by
  by_contra hc
  push_neg at hc
  exact h (fits_finite M hc)

/-- Infinitely many distinct values with a property all appear: the property holds infinitely
often along the sequence. -/
lemma inf_of_vals (S : ℕ → Prop) (v : ℕ → ℕ) (hv : Function.Injective v)
    (happ : ∀ e, ∃ i, b i = v e) (hS : ∀ e, S (v e)) : {k | S (b k)}.Infinite := by
  choose f hf using happ
  have hfi : Function.Injective f := fun x y h => hv (by rw [← hf x, ← hf y, h])
  exact Set.infinite_of_injective_forall_mem hfi (fun e => by
    show S (b (f e)); rw [hf e]; exact hS e)

end OMAproof

namespace OMAproof

open OMA.S_oeis_a372699 Finset

-- What fits after a term

lemma t0_full {j : ℕ} (h : Full j) : t0 j = nxt (gp j) := by
  classical
  unfold t0; rw [if_pos h]

lemma t0_not_full {j : ℕ} (h : ¬ Full j) : t0 j = gp j := by
  classical
  unfold t0; rw [if_neg h]

lemma pf_sub_of_C {j m : ℕ} (h : C j m) : m.primeFactors ⊆ Nat.primesLE (t0 j) :=
  h.2 ▸ Finset.subset_union_left

lemma C_of_pf {j m : ℕ} (hm : 0 < m) (h : m.primeFactors = Nat.primesLE (t0 j)) : C j m :=
  ⟨hm, by rw [h]; exact Finset.union_eq_left.2 (pf_sub_t0 j)⟩

lemma nxt_mem_of_C_full {j m : ℕ} (h : C j m) (hf : Full j) : nxt (gp j) ∈ m.primeFactors := by
  have h2 := h.2
  rw [t0_full hf] at h2
  have hm : nxt (gp j) ∈ m.primeFactors ∪ j.primeFactors :=
    h2 ▸ Nat.mem_primesLE.2 ⟨le_rfl, (nxt_spec _).2⟩
  rcases Finset.mem_union.1 hm with h3 | h3
  · exact h3
  · have := le_gp h3
    have := (nxt_spec (gp j)).1
    omega

lemma gp_of_C_full {j m : ℕ} (h : C j m) (hf : Full j) : gp m = nxt (gp j) := by
  apply le_antisymm
  · rw [← sub_iff_gp_le, ← t0_full hf]; exact pf_sub_of_C h
  · exact le_gp (nxt_mem_of_C_full h hf)

lemma gp_of_C_not_full {j m : ℕ} (h : C j m) (hf : ¬ Full j) : gp m ≤ gp j := by
  rw [← sub_iff_gp_le, ← t0_not_full hf]; exact pf_sub_of_C h

lemma C_full_of {j m : ℕ} (hf : Full j) (hm : 0 < m)
    (h1 : m.primeFactors ⊆ Nat.primesLE (nxt (gp j))) (h2 : nxt (gp j) ∈ m.primeFactors) :
    C j m := by
  refine ⟨hm, ?_⟩
  rw [t0_full hf]
  ext r
  rw [Finset.mem_union, mem_primesLE_nxt]
  constructor
  · rintro (h | h)
    · exact mem_primesLE_nxt.1 (h1 h)
    · exact Or.inr (hf ▸ h)
  · rintro (h | h)
    · exact Or.inl (h ▸ h2)
    · exact Or.inr (hf.symm ▸ h)

lemma gp_one : gp 1 = 0 := by
  unfold gp; simp

lemma primorial_pf (p : ℕ) : (primorial p).primeFactors = Nat.primesLE p := primeFactors_primorial p

lemma pow_pf (p e : ℕ) : (primorial p ^ (e + 1)).primeFactors = Nat.primesLE p := by
  rw [Nat.primeFactors_pow _ (by omega), primeFactors_primorial]

lemma pow_inj {p : ℕ} (hp : 2 ≤ p) : Function.Injective fun e => primorial p ^ (e + 1) := by
  intro x y h
  have h2 : 2 ≤ primorial p := hp.trans le_primorial_self
  have := Nat.pow_right_injective h2 h
  omega

-- Propagation

/-- `pf (b k) = primesLE q` for infinitely many `k`. -/
def FullInf (q : ℕ) : Prop := {k | (b k).primeFactors = Nat.primesLE q}.Infinite

lemma fullInf_of_gpInf {q : ℕ} (hq : q.Prime) (h : {k | gp (b k) = q}.Infinite) : FullInf q := by
  by_cases hA : {k | gp (b k) = q ∧ Full (b k)}.Infinite
  · refine hA.mono fun k hk => ?_
    have h2 := hk.2
    unfold Full at h2
    show (b k).primeFactors = Nat.primesLE q
    rw [h2, hk.1]
  · have hB : {k | gp (b k) = q ∧ ¬ Full (b k)}.Infinite := by
      intro hB
      apply h
      refine ((Set.not_infinite.1 hA).union hB).subset fun k hk => ?_
      by_cases hf : Full (b k)
      · exact Or.inl ⟨hk, hf⟩
      · exact Or.inr ⟨hk, hf⟩
    have happ : ∀ e, ∃ i, b i = primorial q ^ (e + 1) := fun e => by
      apply appears_of_fits
      refine hB.mono fun k hk => ?_
      apply C_of_pf (pow_pos (primorial_pos _) _)
      rw [pow_pf, t0_not_full hk.2, hk.1]
    exact inf_of_vals (fun x => x.primeFactors = Nat.primesLE q) _ (pow_inj hq.two_le) happ
      (fun e => pow_pf q e)

lemma appears_of_fullInf {p : ℕ} (hp : p.Prime) (h : FullInf p) {m : ℕ} (hm : 0 < m)
    (h1 : m.primeFactors ⊆ Nat.primesLE (nxt p)) (h2 : nxt p ∈ m.primeFactors) :
    ∃ i, b i = m := by
  apply appears_of_fits
  refine Set.Infinite.mono (fun k (hk : (b k).primeFactors = Nat.primesLE p) => ?_) h
  have hg := gp_of_pf hp hk
  exact C_full_of (full_of_pf hp hk) hm (hg ▸ h1) (hg ▸ h2)

lemma fullInf_nxt {p : ℕ} (hp : p.Prime) (h : FullInf p) : FullInf (nxt p) := by
  have happ : ∀ e, ∃ i, b i = primorial (nxt p) ^ (e + 1) := fun e => by
    refine appears_of_fullInf hp h (pow_pos (primorial_pos _) _) (by rw [pow_pf]) ?_
    rw [pow_pf]; exact Nat.mem_primesLE.2 ⟨le_rfl, (nxt_spec p).2⟩
  exact inf_of_vals (fun x => x.primeFactors = Nat.primesLE (nxt p)) _ (pow_inj (nxt_spec p).2.two_le)
    happ (fun e => pow_pf _ e)

lemma gp_unbounded (B : ℕ) : ∃ k, B < gp (b k) := by
  by_contra hc
  push_neg at hc
  obtain ⟨q, hqB, hq⟩ : ∃ q ∈ Nat.primesLE B, {k | gp (b k) = q}.Infinite := by
    by_contra hn
    push_neg at hn
    have hfin : (⋃ q ∈ Nat.primesLE B, {k | gp (b k) = q}).Finite :=
      Set.Finite.biUnion (Nat.primesLE B).finite_toSet fun q hq => hn q hq
    apply Set.Ici_infinite 1
    refine hfin.subset fun k (hk : 1 ≤ k) => ?_
    have h1 := b_ne_one (show k ≠ 0 by omega)
    have h2 := gp_mem h1
    exact Set.mem_biUnion (Nat.mem_primesLE.2 ⟨hc k, Nat.prime_of_mem_primeFactors h2⟩) rfl
  have hqp := Nat.prime_of_mem_primesLE hqB
  have hiter : ∀ t, ∃ r, r.Prime ∧ q + t ≤ r ∧ FullInf r := by
    intro t
    induction t with
    | zero => exact ⟨q, hqp, le_rfl, fullInf_of_gpInf hqp hq⟩
    | succ t ih =>
      obtain ⟨r, hr, hrt, hrf⟩ := ih
      exact ⟨nxt r, (nxt_spec r).2, by have := (nxt_spec r).1; omega, fullInf_nxt hr hrf⟩
  obtain ⟨r, hr, hrt, hrf⟩ := hiter (B + 1)
  obtain ⟨k, hk⟩ := hrf.nonempty
  have := gp_of_pf hr hk
  have := hc k
  omega

end OMAproof

namespace OMAproof

open OMA.S_oeis_a372699 Finset

lemma gp_prime {q : ℕ} (hq : q.Prime) : gp q = q := by
  unfold gp; rw [hq.primeFactors]; simp

lemma two_mem {p : ℕ} (hp : p.Prime) : 2 ∈ Nat.primesLE p := Nat.mem_primesLE.2 ⟨hp.two_le, Nat.prime_two⟩

lemma self_mem {p : ℕ} (hp : p.Prime) : p ∈ Nat.primesLE p := Nat.mem_primesLE.2 ⟨le_rfl, hp⟩

lemma prod_dvd_of_sub {s : Finset ℕ} {n : ℕ} (h : s ⊆ n.primeFactors) : ∏ q ∈ s, q ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd n)

-- The first index where the greatest prime factor exceeds `p`

/-- The least `k` with `p < gp (b k)`. -/
noncomputable def NN (p : ℕ) : ℕ := Nat.find (gp_unbounded p)

lemma NN_spec (p : ℕ) : p < gp (b (NN p)) := Nat.find_spec (gp_unbounded p)

lemma lt_NN (p : ℕ) {i : ℕ} (h : i < NN p) : gp (b i) ≤ p := by
  have := Nat.find_min (gp_unbounded p) h
  omega

/-- The index just before `NN p`. -/
noncomputable def MM (p : ℕ) : ℕ := NN p - 1

lemma MM_succ (p : ℕ) : MM p + 1 = NN p := by
  have h : NN p ≠ 0 := by
    intro h0
    have := NN_spec p
    rw [h0, b_zero, gp_one] at this
    omega
  unfold MM; omega

section Trace

lemma pf_bM {p : ℕ} (hp : p.Prime) :
    (b (MM p)).primeFactors = Nat.primesLE p ∧ gp (b (MM p + 1)) = nxt p := by
  have hN := MM_succ p
  have h1 : gp (b (MM p)) ≤ p := lt_NN p (by omega)
  have h2 : p < gp (b (MM p + 1)) := hN ▸ NN_spec p
  have hC := b_C (MM p)
  by_cases hf : Full (b (MM p))
  · have h3 := gp_of_C_full hC hf
    have h4 : gp (b (MM p)) = p := by
      by_contra hne
      have := nxt_le hp (show gp (b (MM p)) < p by omega)
      omega
    refine ⟨?_, by rw [h3, h4]⟩
    unfold Full at hf
    rw [hf, h4]
  · have := gp_of_C_not_full hC hf
    omega

lemma pf_ne {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < MM p) :
    (b i).primeFactors ≠ Nat.primesLE p := by
  intro h
  have h1 := gp_of_C_full (b_C i) (full_of_pf hp h)
  rw [gp_of_pf hp h] at h1
  have h2 : gp (b (i + 1)) ≤ p := lt_NN p (by have := MM_succ p; omega)
  have := (nxt_spec p).1
  omega

/-- Before `MM p`, a term divisible by `p` is below the primorial of `p`. -/
lemma lt_primorial {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < MM p)
    (hpi : p ∈ (b i).primeFactors) : b i < primorial p := by
  cases i with
  | zero => rw [b_zero] at hpi; simp at hpi
  | succ i =>
    have hg : gp (b i) ≤ p := lt_NN p (by have := MM_succ p; omega)
    have hne : (b i).primeFactors ≠ Nat.primesLE p := pf_ne hp (by omega)
    have hC := b_C i
    have hpt : p ≤ t0 (b i) := (Nat.mem_primesLE.1 (pf_sub_of_C hC hpi)).1
    have ht : t0 (b i) = p := by
      by_cases hf : Full (b i)
      · rw [t0_full hf] at hpt ⊢
        have hgp : gp (b i) ≠ p := fun h => hne (by unfold Full at hf; rw [hf, h])
        have := nxt_le hp (show gp (b i) < p by omega)
        omega
      · rw [t0_not_full hf] at hpt ⊢
        omega
    have hle : b (i + 1) ≤ primorial p := by
      apply b_le i
      · exact C_of_pf (primorial_pos p) (by rw [primorial_pf, ht])
      · intro i' hi' heq
        exact pf_ne hp (show i' < MM p by omega) (by rw [heq, primorial_pf])
    have hne2 : b (i + 1) ≠ primorial p := fun h => pf_ne hp hi (by rw [h, primorial_pf])
    omega

lemma bM_eq {p : ℕ} (hp : p.Prime) : b (MM p) = primorial p := by
  have h4 := (pf_bM hp).1
  have hM : MM p ≠ 0 := by
    intro h0
    rw [h0, b_zero] at h4
    have := self_mem hp
    rw [← h4] at this
    simp at this
  obtain ⟨M', hM'⟩ : ∃ M', MM p = M' + 1 := ⟨MM p - 1, by omega⟩
  have hle : b (MM p) ≤ primorial p := by
    rw [hM']
    apply b_le M'
    · exact C_congr (b_C M') (primorial_pos p) (by rw [primorial_pf, ← hM', h4])
    · intro i hi heq
      exact pf_ne hp (show i < MM p by omega) (by rw [heq, primorial_pf])
  have hdvd : primorial p ∣ b (MM p) := by
    have := Nat.prod_primeFactors_dvd (b (MM p))
    rwa [h4, ← primorial_eq_prod_primesLE] at this
  exact le_antisymm hle (Nat.le_of_dvd (b_pos _) hdvd)

lemma bN_eq {p : ℕ} (hp : p.Prime) : b (MM p + 1) = nxt p := by
  have h4 := (pf_bM hp).1
  have hf := full_of_pf hp h4
  have hg := gp_of_pf hp h4
  have hp' := (nxt_spec p).2
  have hlt := (nxt_spec p).1
  have hle : b (MM p + 1) ≤ nxt p := by
    apply b_le
    · apply C_full_of hf hp'.pos
      · rw [hg, hp'.primeFactors]
        intro r hr
        rw [Finset.mem_singleton] at hr
        rw [hr]; exact self_mem hp'
      · rw [hg, hp'.primeFactors]
        exact Finset.mem_singleton_self _
    · intro i hi heq
      have h1 : gp (b i) ≤ p := lt_NN p (by have := MM_succ p; omega)
      rw [heq, gp_prime hp'] at h1
      omega
  have hmem := nxt_mem_of_C_full (b_C (MM p)) hf
  rw [hg] at hmem
  have := Nat.le_of_dvd (b_pos _) (Nat.dvd_of_mem_primeFactors hmem)
  omega

lemma pf_two_mul_primorial {p : ℕ} (hp : p.Prime) :
    (2 * primorial p).primeFactors = Nat.primesLE p := by
  rw [Nat.primeFactors_mul (by norm_num) (primorial_ne_zero p), Nat.prime_two.primeFactors,
    primorial_pf]
  exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 (two_mem hp))

lemma bN1_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : b (MM p + 2) = 2 * primorial p := by
  have hp' := (nxt_spec p).2
  have hlt := (nxt_spec p).1
  have hbN := bN_eq hp
  have hbM := bM_eq hp
  have hP := primorial_pos p
  have hpf' : (nxt p).primeFactors = {nxt p} := hp'.primeFactors
  have hnf : ¬ Full (nxt p) := by
    unfold Full
    rw [hpf', gp_prime hp']
    intro h
    have := two_mem hp'
    rw [← h, Finset.mem_singleton] at this
    omega
  have ht : t0 (nxt p) = nxt p := by rw [t0_not_full hnf, gp_prime hp']
  have hC2 : C (nxt p) (2 * primorial p) := by
    refine ⟨by positivity, ?_⟩
    rw [pf_two_mul_primorial hp, hpf', ht]
    ext r
    rw [Finset.mem_union, Finset.mem_singleton, mem_primesLE_nxt]
    tauto
  have hle : b (MM p + 2) ≤ 2 * primorial p := by
    apply b_le (MM p + 1) _ (hbN ▸ hC2)
    intro i hi heq
    rcases (show i < MM p ∨ i = MM p ∨ i = MM p + 1 by omega) with h | h | h
    · have hpm : p ∈ (b i).primeFactors := by rw [heq, pf_two_mul_primorial hp]; exact self_mem hp
      have := lt_primorial hp h hpm
      omega
    · rw [h, hbM] at heq
      omega
    · rw [h, hbN] at heq
      have h2 : 2 ∣ nxt p := heq ▸ dvd_mul_right 2 _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').1 h2
      omega
  have hC := b_C (MM p + 1)
  rw [hbN] at hC
  have hsub : Nat.primesLE p ⊆ (b (MM p + 2)).primeFactors := by
    intro r hr
    have h1 : r ∈ Nat.primesLE (t0 (nxt p)) := by rw [ht]; exact primesLE_mono hlt.le hr
    rw [← hC.2, Finset.mem_union, hpf', Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact h1
    · have := (Nat.mem_primesLE.1 hr).1
      omega
  obtain ⟨c, hc⟩ := prod_dvd_of_sub hsub
  rw [← primorial_eq_prod_primesLE] at hc
  have hb0 := b_pos (MM p + 2)
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hc2 : c ≤ 2 := by
    rw [hc] at hle
    exact Nat.le_of_mul_le_mul_left (by linarith) hP
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [mul_one, ← hbM] at hc
    have := b_inj hc
    omega
  have : c = 2 := by omega
  rw [hc, this, mul_comm]

lemma pf_two_mul {q : ℕ} (hq : q.Prime) : (2 * q).primeFactors = {2} ∪ {q} := by
  rw [Nat.primeFactors_mul (by norm_num) hq.ne_zero, Nat.prime_two.primeFactors, hq.primeFactors]

lemma bN2_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : b (MM p + 3) = 2 * nxt p := by
  have hp' := (nxt_spec p).2
  have hlt := (nxt_spec p).1
  have hbN := bN_eq hp
  have hb2 := bN1_eq hp hp3
  have hpf2 := pf_two_mul_primorial hp
  have hf := full_of_pf hp hpf2
  have hg := gp_of_pf hp hpf2
  have hmem2 : nxt p ∈ (2 * nxt p).primeFactors := by
    rw [pf_two_mul hp']; simp
  have hC : C (2 * primorial p) (2 * nxt p) := by
    apply C_full_of hf (Nat.mul_pos (by norm_num) hp'.pos)
    · rw [hg, pf_two_mul hp']
      intro r hr
      rcases Finset.mem_union.1 hr with h | h <;> rw [Finset.mem_singleton] at h <;> rw [h]
      · exact two_mem hp'
      · exact self_mem hp'
    · rw [hg]; exact hmem2
  have hle : b (MM p + 3) ≤ 2 * nxt p := by
    apply b_le (MM p + 2) _ (hb2 ▸ hC)
    intro i hi heq
    rcases (show i ≤ MM p ∨ i = MM p + 1 ∨ i = MM p + 2 by omega) with h | h | h
    · have h1 : gp (b i) ≤ p := lt_NN p (by have := MM_succ p; omega)
      have h2 := le_gp hmem2
      rw [← heq] at h2
      omega
    · rw [h, hbN] at heq
      omega
    · rw [h, hb2] at heq
      have h3 : primorial p = nxt p := by omega
      have h4 := primorial_pf p
      rw [h3, hp'.primeFactors] at h4
      have h5 := two_mem hp
      rw [← h4, Finset.mem_singleton] at h5
      omega
  have hmem : nxt p ∈ (b (MM p + 3)).primeFactors := by
    have := nxt_mem_of_C_full (b_C (MM p + 2)) (hb2 ▸ hf)
    rwa [hb2, hg] at this
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hmem
  have hb0 := b_pos (MM p + 3)
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hc2 : c ≤ 2 := by
    rw [hc] at hle
    exact Nat.le_of_mul_le_mul_left (by linarith) hp'.pos
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [mul_one, ← hbN] at hc
    have := b_inj hc
    omega
  have : c = 2 := by omega
  rw [hc, this, mul_comm]

lemma pf_bN3 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (b (MM p + 4)).primeFactors = (Nat.primesLE p).erase 2 := by
  set E := (Nat.primesLE p).erase 2 with hE
  have hp' := (nxt_spec p).2
  have hlt := (nxt_spec p).1
  have hbM := bM_eq hp
  have hbN := bN_eq hp
  have hb2 := bN1_eq hp hp3
  have hb3 := bN2_eq hp hp3
  have hEp : ∀ q ∈ E, q.Prime := fun q hq => Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hq)
  have hpfH : (∏ q ∈ E, q).primeFactors = E := Nat.primeFactors_prod hEp
  set H := ∏ q ∈ E, q with hH
  have hPH : primorial p = 2 * H := by
    rw [primorial_eq_prod_primesLE, hH, hE]
    exact (Finset.mul_prod_erase (Nat.primesLE p) (fun x => x) (two_mem hp)).symm
  have hH0 : 0 < H := by have := primorial_pos p; omega
  have h3E : 3 ∈ E := Finset.mem_erase.2 ⟨by norm_num, Nat.mem_primesLE.2 ⟨hp3, Nat.prime_three⟩⟩
  have hpE : p ∈ E := Finset.mem_erase.2 ⟨by omega, self_mem hp⟩
  have h2E : 2 ∉ E := Finset.notMem_erase 2 _
  have hpf3H : (3 * H).primeFactors = E := by
    rw [Nat.primeFactors_mul (by norm_num) hH0.ne', Nat.prime_three.primeFactors, hpfH]
    exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 h3E)
  have hpfj := pf_two_mul hp'
  have hgj : gp (2 * nxt p) = nxt p := by
    apply le_antisymm
    · rw [← sub_iff_gp_le, hpfj]
      intro r hr
      rcases Finset.mem_union.1 hr with h | h <;> rw [Finset.mem_singleton] at h <;> rw [h]
      · exact two_mem hp'
      · exact self_mem hp'
    · exact le_gp (by rw [hpfj]; simp)
  have hnf : ¬ Full (2 * nxt p) := by
    unfold Full
    rw [hpfj, hgj]
    intro h
    have : 3 ∈ Nat.primesLE (nxt p) := Nat.mem_primesLE.2 ⟨by omega, Nat.prime_three⟩
    rw [← h] at this
    simp at this
    omega
  have ht : t0 (2 * nxt p) = nxt p := by rw [t0_not_full hnf, hgj]
  have hC : C (2 * nxt p) (3 * H) := by
    refine ⟨by omega, ?_⟩
    rw [hpf3H, hpfj, ht]
    ext r
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton,
      mem_primesLE_nxt, hE, Finset.mem_erase]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h.2
      · exact Or.inr (h ▸ two_mem hp)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · by_cases h2 : r = 2
        · exact Or.inr (Or.inl h2)
        · exact Or.inl ⟨h2, h⟩
  have hle : b (MM p + 4) ≤ 3 * H := by
    apply b_le (MM p + 3) _ (hb3 ▸ hC)
    intro i hi heq
    rcases (show i < MM p ∨ i = MM p ∨ i = MM p + 1 ∨ i = MM p + 2 ∨ i = MM p + 3 by omega)
      with h | h | h | h | h
    · have hpm : p ∈ (b i).primeFactors := by rw [heq, hpf3H]; exact hpE
      have := lt_primorial hp h hpm
      omega
    · rw [h, hbM] at heq
      omega
    · rw [h, hbN] at heq
      have h3 : 3 ∣ nxt p := heq ▸ dvd_mul_right 3 H
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').1 h3
      omega
    · rw [h, hb2] at heq
      omega
    · rw [h, hb3] at heq
      have h2 : 2 ∈ (3 * H).primeFactors :=
        Nat.mem_primeFactors.2 ⟨Nat.prime_two, heq ▸ dvd_mul_right 2 _, by omega⟩
      rw [hpf3H] at h2
      exact h2E h2
  have hCb := b_C (MM p + 3)
  rw [hb3] at hCb
  have hsub : E ⊆ (b (MM p + 4)).primeFactors := by
    intro r hr
    have hr' := Finset.mem_erase.1 hr
    have h1 : r ∈ Nat.primesLE (t0 (2 * nxt p)) := by
      rw [ht]; exact primesLE_mono hlt.le hr'.2
    rw [← hCb.2, Finset.mem_union, hpfj, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hr'.1
    · have := (Nat.mem_primesLE.1 hr'.2).1
      omega
  obtain ⟨c, hc⟩ := prod_dvd_of_sub hsub
  rw [← hH] at hc
  have hb0 := b_pos (MM p + 4)
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hc3 : c ≤ 3 := by
    rw [hc, mul_comm 3 H] at hle
    exact Nat.le_of_mul_le_mul_left hle hH0
  have hc2 : c ≠ 2 := by
    rintro rfl
    rw [mul_comm, ← hPH, ← hbM] at hc
    have := b_inj hc
    omega
  rw [hc]
  rcases (show c = 1 ∨ c = 3 by omega) with rfl | rfl
  · rw [mul_one, hpfH]
  · rw [mul_comm, hpf3H]

/-- After `b (MM p + 4)`, every even `p`-smooth number fits. -/
lemma C_last {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {X : ℕ} (hX : 0 < X) (h2 : 2 ∣ X)
    (hXp : gp X ≤ p) : C (b (MM p + 4)) X := by
  have hpf := pf_bN3 hp hp3
  have hpE : p ∈ (Nat.primesLE p).erase 2 := Finset.mem_erase.2 ⟨by omega, self_mem hp⟩
  have hg : gp (b (MM p + 4)) = p := by
    apply le_antisymm
    · rw [← sub_iff_gp_le, hpf]; exact Finset.erase_subset _ _
    · exact le_gp (hpf ▸ hpE)
  have hnf : ¬ Full (b (MM p + 4)) := by
    unfold Full
    rw [hpf, hg]
    intro h
    have := two_mem hp
    rw [← h] at this
    exact Finset.notMem_erase 2 _ this
  refine ⟨hX, ?_⟩
  rw [t0_not_full hnf, hg, hpf]
  ext r
  rw [Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (h | h)
    · exact (sub_iff_gp_le X p).2 hXp h
    · exact h.2
  · intro h
    by_cases hr : r = 2
    · left
      rw [hr]
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hX.ne'⟩
    · exact Or.inr ⟨hr, h⟩

end Trace

end OMAproof

namespace OMAproof

open OMA.S_oeis_a372699 Finset

-- Every positive integer appears

lemma evens {X : ℕ} (hX : 0 < X) (h2 : 2 ∣ X) : ∃ i, b i = X := by
  apply appears_of_fits
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K, hK⟩
  set s := 3 + gp X + ∑ i ∈ range (K + 1), gp (b i) with hs
  have hp := (nxt_spec s).2
  have hsp := (nxt_spec s).1
  have hNK : K < NN (nxt s) := by
    by_contra hc
    have h1 := NN_spec (nxt s)
    have h2 : gp (b (NN (nxt s))) ≤ ∑ i ∈ range (K + 1), gp (b i) :=
      Finset.single_le_sum (f := fun i => gp (b i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hmem : MM (nxt s) + 4 ∈ {k | C (b k) X} := C_last hp (by omega) hX h2 (by omega)
  have h1 := hK hmem
  have h2 := MM_succ (nxt s)
  omega

lemma fullInf_all {p : ℕ} (hp : p.Prime) : FullInf p :=
  inf_of_vals (fun x => x.primeFactors = Nat.primesLE p) _ (pow_inj hp.two_le)
    (fun e => evens (pow_pos (primorial_pos _) _)
      (dvd_pow (Nat.prime_two.dvd_primorial_iff.2 hp.two_le) (by omega)))
    (fun e => pow_pf p e)

lemma surj (m : ℕ) (hm : 1 ≤ m) : ∃ i, b i = m := by
  rcases Nat.even_or_odd m with he | ho
  · exact evens (by omega) (even_iff_two_dvd.1 he)
  · by_cases h1 : m = 1
    · exact ⟨0, by rw [b_zero, h1]⟩
    · have hm1 : 1 < m := by omega
      have hqm := gp_mem hm1
      have hq := Nat.prime_of_mem_primeFactors hqm
      have hq2 : gp m ≠ 2 := by
        intro h
        rw [h] at hqm
        exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hqm))
      have hq3 : 3 ≤ gp m := by have := hq.two_le; omega
      have hne : (Nat.primesLE (gp m - 1)).Nonempty :=
        ⟨2, Nat.mem_primesLE.2 ⟨by omega, Nat.prime_two⟩⟩
      have hpm := Finset.max'_mem _ hne
      obtain ⟨hpq, hp⟩ := Nat.mem_primesLE.1 hpm
      have hnxt : nxt ((Nat.primesLE (gp m - 1)).max' hne) = gp m := by
        apply le_antisymm (nxt_le hq (by omega))
        by_contra hc
        have hmem : nxt ((Nat.primesLE (gp m - 1)).max' hne) ∈ Nat.primesLE (gp m - 1) :=
          Nat.mem_primesLE.2 ⟨by omega, (nxt_spec _).2⟩
        have h5 : nxt ((Nat.primesLE (gp m - 1)).max' hne) ≤ (Nat.primesLE (gp m - 1)).max' hne :=
          Finset.le_max' _ _ hmem
        have := (nxt_spec ((Nat.primesLE (gp m - 1)).max' hne)).1
        omega
      apply appears_of_fullInf hp (fullInf_all hp) (by omega)
      · rw [hnxt, sub_iff_gp_le]
      · rw [hnxt]; exact hqm

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a372699.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [Set.mem_setOf_eq] at hn; omega⟩
    show 1 ≤ OMA.S_oeis_a372699.a (k + 1)
    rw [OMAproof.a_succ]
    exact OMAproof.b_pos k
  · intro n hn n' hn' h
    simp only [Set.mem_setOf_eq] at hn hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 1 := ⟨n' - 1, by omega⟩
    rw [OMAproof.a_succ, OMAproof.a_succ] at h
    rw [OMAproof.b_inj h]
  · intro m hm
    obtain ⟨i, hi⟩ := OMAproof.surj m hm
    exact ⟨i + 1, by simp, by rw [OMAproof.a_succ, hi]⟩
