import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H3.R1
-- Credit: @NathanNT
-- H1 := ∀ (c b d : ℕ) (S T : Finset ℕ), c ≠ 0 → d ≠ 0 →     (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ c) →     d * (∏ p ∈ S, (p+1)) ∣ (2^b * c) * (∏ p ∈ S, p) →     T ⊆ S → (∀ p ∈ T, p ∣ d) →     ∀ f : ℕ → ℕ, (∀ p ∈ T, f p ∈ S ∧ f p ∣ p+1 ∧ f p ≠ 2) →     ∃ M ⊆ S, ∃ g : ℕ → ℕ, Set.InjOn g (M : Set ℕ) ∧       (∀ m ∈ M, (∃ k : ℕ, m+1 = 2^k) ∧ g m ∈ T ∧         Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1 ∧ y < x) (f (g m)) m) ∧       T.card ≤ c.primeFactorsList.length + M.card  -- Count Mersenne endpoints reached from distinct eligible seed primes.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  classical
  intro c b d S T hc _ hs bal sub seeds f hf
  let edge (x y : ℕ) := y ∈ S ∧ y ∣ x + 1 ∧ y < x
  let path := Relation.ReflTransGen edge
  have down (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (h : y ∣ x+1) : y < x := by
    obtain ⟨px, h2x, _⟩ := hs x hx
    obtain ⟨py, h2y, _⟩ := hs y hy
    have le := Nat.le_of_dvd (by omega : 0 < x+1) h
    have ne : y ≠ x := by
      rintro rfl
      exact py.not_dvd_one (Nat.dvd_add_self_left.mp h)
    obtain ⟨i, hi⟩ := px.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := py.odd_of_ne_two (by omega)
    omega
  -- In the upper product each prime of S occurs exactly once.
  have once (r : ℕ) (hr : r ∈ S) : ¬ r*r ∣ d * ∏ x ∈ S, (x+1) := by
    intro h
    have h' := h.trans bal
    obtain ⟨pr, hr2, hrc⟩ := hs r hr
    rw [← Finset.mul_prod_erase S (fun x => x) hr, mul_left_comm] at h'
    have rest := (Nat.mul_dvd_mul_iff_left pr.pos).mp h'
    rcases pr.dvd_mul.mp rest with h1 | h2
    · rcases pr.dvd_mul.mp h1 with h3 | h4
      · exact hr2.not_ge (Nat.le_of_dvd (by decide) (pr.dvd_of_dvd_pow h3))
      · exact hrc h4
    obtain ⟨q, hq, hd⟩ := pr.prime.exists_mem_finset_dvd h2
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
    exact hne ((Nat.prime_dvd_prime_iff_eq pr (hs q hqS).1).mp hd).symm
  have root (p : ℕ) (hp : p ∈ T) (x : ℕ) (hx : x ∈ S) (h : edge x p) : False :=
    once p (sub hp) (mul_dvd_mul (seeds p hp)
      (h.2.1.trans (Finset.dvd_prod_of_mem (fun q => q+1) hx)))
  have unique (x y r : ℕ) (hx : x ∈ S) (hy : y ∈ S) (h : edge x r)
      (k : edge y r) : x = y := by
    by_contra ne
    apply once r h.1
    rw [← Finset.mul_prod_erase S (fun q => q+1) hx]
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm ne, hy⟩
    exact dvd_mul_of_dvd_right (mul_dvd_mul h.2.1
      (k.2.1.trans (Finset.dvd_prod_of_mem (fun q => q+1) hy'))) d
  have inside {p x : ℕ} (hp : p ∈ S) (h : path p x) : x ∈ S := by
    rcases h.cases_tail with rfl | ⟨_, _, e⟩
    · exact hp
    · exact e.1
  -- Compare the last edges of two paths, working back to their seeds.
  have same (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T) (v : ℕ)
      (h : path p v) (k : path q v) : p = q := by
    induction h with
    | refl =>
      rcases k.cases_tail with eq | ⟨x, hx, e⟩
      · exact eq
      · exact (root p hp x (inside (sub hq) hx) e).elim
    | @tail x y t e ih =>
      rcases k.cases_tail with rfl | ⟨z, hz, a⟩
      · exact (root _ hq x (inside (sub hp) t) e).elim
      have eq := unique x z y (inside (sub hp) t) (inside (sub hq) hz) e a
      exact ih (eq.symm ▸ hz)
  have stop (p : ℕ) (hp : p ∈ T) :
      ∃ v ∈ S, path (f p) v ∧ ∀ z ∈ S, ¬ z ∣ v+1 := by
    let A := S.filter (path (f p))
    have nz : A.Nonempty := ⟨f p, Finset.mem_filter.mpr ⟨(hf p hp).1, .refl⟩⟩
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp (A.min'_mem nz)
    refine ⟨A.min' nz, hm, ht, ?_⟩
    intro z hz h
    have lt := down _ _ hm hz h
    exact lt.not_ge (A.min'_le z (Finset.mem_filter.mpr ⟨hz, ht.tail ⟨hz, h, lt⟩⟩))
  choose! t ht hpath hend using stop
  have full (p : ℕ) (hp : p ∈ T) : path p (t p) := by
    obtain ⟨hm, hd, _⟩ := hf p hp
    exact (hpath p hp).head ⟨hm, hd, down p _ (sub hp) hm hd⟩
  have inj : Set.InjOn t (T : Set ℕ) := by
    intro p hp q hq he
    exact same p q hp hq _ (full p hp) (he.symm ▸ full q hq)
  let E := T.image t
  have pull (x : ℕ) (hx : x ∈ E) : ∃ p ∈ T, t p = x := Finset.mem_image.mp hx
  choose! g hg inv using pull
  have es : E ⊆ S := by
    intro x h
    exact inv x h ▸ ht (g x) (hg x h)
  let good (x : ℕ) := ∃ k : ℕ, x+1 = 2^k
  let M := E.filter good
  let B := E.filter (fun x => ¬ good x)
  have be : B ⊆ E := Finset.filter_subset _ _
  -- Every other endpoint supplies an odd prime outside S. Repetitions
  -- are allowed, since the budget counts factors with multiplicity.
  have pick (x : ℕ) (hx : x ∈ B) :
      ∃ r : ℕ, r.Prime ∧ r ∣ x+1 ∧ r ≠ 2 ∧ r ∉ S := by
    obtain ⟨e, u, hu, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (by omega : x+1 ≠ 0) 2 (by decide)
    have ne : u ≠ 1 := by
      intro one
      exact (Finset.mem_filter.mp hx).2 ⟨e, by simpa [one] using eq⟩
    obtain ⟨r, pr, hru⟩ := Nat.exists_prime_and_dvd ne
    have div : r ∣ x+1 := eq.symm ▸ dvd_mul_of_dvd_right hru (2^e)
    refine ⟨r, pr, div, ?_, ?_⟩
    · rintro rfl
      exact hu hru
    intro hr
    have bad := hend (g x) (hg x (be hx)) r hr
    rw [inv x (be hx)] at bad
    exact bad div
  choose! w pw dw ne2 out using pick
  have charge : (∏ x ∈ B, w x) ∣ c := by
    have h := (Finset.prod_dvd_prod_of_dvd w (fun x => x+1) dw).trans
      (Finset.prod_dvd_prod_of_subset B S (fun x => x+1) (be.trans es))
    have h' := (dvd_mul_of_dvd_right h d).trans bal
    have hS : Nat.Coprime (∏ x ∈ B, w x) (∏ p ∈ S, p) := by
      refine Nat.coprime_prod_left_iff.mpr fun x hx => ?_
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      refine (pw x hx).coprime_iff_not_dvd.mpr fun hdiv => ?_
      have eq := (Nat.prime_dvd_prime_iff_eq (pw x hx) (hs p hp).1).mp hdiv
      exact out x hx (eq.symm ▸ hp)
    have h2 : Nat.Coprime (∏ x ∈ B, w x) (2^b) := by
      refine Nat.coprime_prod_left_iff.mpr fun x hx => ?_
      refine (pw x hx).coprime_iff_not_dvd.mpr fun hdiv => ?_
      exact ne2 x hx ((Nat.prime_dvd_prime_iff_eq (pw x hx) Nat.prime_two).mp
        ((pw x hx).dvd_of_dvd_pow hdiv))
    exact h2.dvd_of_dvd_mul_left (hS.dvd_of_dvd_mul_right h')
  have count (U : Finset ℕ) (hu : U ⊆ B) :
      (∏ x ∈ U, w x).primeFactorsList.length = U.card := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      have hU : U ⊆ B := fun _ h => hu (Finset.mem_insert_of_mem h)
      have px := pw x (hu (Finset.mem_insert_self _ _))
      have nz : (∏ z ∈ U, w z) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun z hz => (pw z (hU hz)).ne_zero
      rw [Finset.prod_insert hx, (Nat.perm_primeFactorsList_mul px.ne_zero nz).length_eq,
        List.length_append, Nat.primeFactorsList_prime px, ih hU, Finset.card_insert_of_notMem hx]
      simp [Nat.add_comm]
  have budget := (Nat.primeFactorsList_sublist_of_dvd charge hc).length_le
  rw [count B (Finset.Subset.refl _)] at budget
  have me : M ⊆ E := Finset.filter_subset _ _
  refine ⟨M, me.trans es, g, ?_, ?_, ?_⟩
  · intro x hx y hy he
    exact (inv x (me hx)).symm.trans ((congrArg t he).trans (inv y (me hy)))
  · intro x hx
    refine ⟨(Finset.mem_filter.mp hx).2, hg x (me hx), ?_⟩
    have reach := hpath (g x) (hg x (me hx))
    rw [inv x (me hx)] at reach
    exact reach
  · have split : M.card + B.card = E.card := Finset.card_filter_add_card_filter_not good
    have size : E.card = T.card := Finset.card_image_of_injOn inj
    omega
