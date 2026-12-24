import OMAReductions.R_oeis_a367750_R2

-- Reduction oeis-a367750.R2.H1.R1 of step oeis-a367750.R2.H1
-- Credit: @winsid96

namespace OMA.R_oeis_a367750_R2_H1_R1

/-!
A prime term q is followed by its least unused multiple mq, where m ≥ 2.
If a positive multiple x of a prime p is missed, then m ≤ p for every q > x.
Indeed otherwise pq already occurred before q, necessarily through p, so all
smaller multiples of p, including x, were already present.

Induct on p. For all smaller prime bases the least unused multiples tend
to infinity. The first question rules out their divisibility in a bounded
post-prime ratio arbitrarily far out. Thus eventually m = p on every
prime term. The second question excludes exactly such a permanent run.

Unbounded prime terms are proved below without any prime-order assumption.
-/

open OMA.S_oeis_a367750
open OMA.R_oeis_a367750_R2 (a_one a_pos after_prime classify forced_composite
  fresh_prime_spec least_novel_prior least_novel_spec lnm_composite member_le_sum
  mem_prior_terms mem_terms_iff next_eq_a recurrence)

/-- At a prime base r with unbounded least unused multiples, the terms
immediately following primes and divisible by r eventually have ratio
larger than any fixed constant C. One sufficient estimate is that the
least unused multiple of r itself outgrows C times the prime term. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → (∀ B : ℕ, ∃ n : ℕ, B < lnm (terms n) r) →
    ∀ C : ℕ, ∃ N : ℕ, ∀ k ≥ N, (a (k+3)).Prime →
      r ∣ a (k+4) → C * a (k+3) < a (k+4)

/-- A prime multiplier cannot persist forever. If a prime q is followed
by pq, some later prime term has a different multiplier. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → (a (k+3)).Prime → a (k+4) = p * a (k+3) →
    ∃ t : ℕ, k < t ∧ (a (t+3)).Prime ∧ a (t+4) ≠ p * a (t+3)

/-- Any bounded value that is ever recorded is recorded by a common finite time.
No injectivity or prime-order assumption is needed. -/
lemma bounded_history (B : ℕ) :
    ∃ K, ∀ x ≤ B, (∃ j : ℕ, 1 ≤ j ∧ a j = x) → x ∈ terms K := by
  induction B with
  | zero =>
    refine ⟨0, ?_⟩
    rintro x hx ⟨j,hj,rfl⟩
    have := a_pos hj
    omega
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases occ : ∃ j : ℕ, 1 ≤ j ∧ a j = B+1
    · obtain ⟨j,hj,eq⟩ := occ
      refine ⟨K+j, fun x hx h => ?_⟩
      rcases eq_or_lt_of_le hx with he|hl
      · exact mem_terms_iff.mpr ⟨j,hj,by omega,eq.trans he.symm⟩
      · exact mem_prior_terms (by omega : K ≤ K+j) (hK x (by omega) h)
    · refine ⟨K, fun x hx h => hK x ?_ h⟩
      by_contra! hlt
      exact occ ((show x = B+1 by omega) ▸ h)

lemma novel_large (B : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ q : ℕ, q.Prime → a (k+3) = lnm (terms k) q → B < a (k+3) := by
  obtain ⟨K,hK⟩ := bounded_history B
  refine ⟨K, fun k hk q hp he => ?_⟩
  by_contra! hs
  have hm := mem_prior_terms hk (hK _ hs ⟨k+3,by omega,rfl⟩)
  rw [he] at hm
  exact (least_novel_spec _ hp.pos).2.2 hm

/-- A prime term can only be a novel term. -/
lemma prime_novel (k : ℕ) (h : (a (k+3)).Prime) :
    a (k+3) = lnm (terms k) (a (k+3)) := by
  rcases classify k with ⟨q,hq,he⟩|⟨_,hp,hd,_,he⟩
  · have hd : q ∣ a (k+3) := he.symm ▸ (least_novel_spec (terms k) hq.pos).2.1
    have hqeq := (Nat.prime_dvd_prime_iff_eq hq h).mp hd
    exact he.trans (congrArg (lnm (terms k)) hqeq)
  · rw [he] at h
    exact (forced_composite hp (a_pos (by omega)) hd h).elim

lemma prime_in_prefix (k q : ℕ) (hp : q.Prime) (he : a (k+3) = lnm (terms k) q) :
    q ∈ terms (k+1) := by
  obtain ⟨pos,hd,_⟩ := least_novel_spec (terms k) hp.pos
  rcases eq_or_lt_of_le (Nat.le_of_dvd pos hd) with eq|lt
  · exact mem_terms_iff.mpr ⟨k+3,by omega,by omega,he.trans eq.symm⟩
  · exact mem_prior_terms (by omega : k ≤ k+1) (least_novel_prior _ hp.pos (dvd_refl _) lt)

lemma selector (k : ℕ) (hi : ¬ (a (k+1)).Prime) (hj : ¬ (a (k+2)).Prime) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ a (k+1) * a (k+2) ∧ a (k+3) = lnm (terms k) q := by
  let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (k+1)*a (k+2)}
  have h := fresh_prime_spec (a_pos (j:=k+1) (by omega)) (a_pos (j:=k+2) (by omega))
  refine ⟨q,h.1,h.2,?_⟩
  rw [recurrence]
  simp [hi,hj,q]

/-- Every finite bound is exceeded by a prime term. If all primes were
bounded by B, a late multiple of B! would block every possible selector.
The least-novel rule itself forces that multiple to occur. -/
theorem unbounded_prime (B : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ (a j).Prime ∧ B < a j := by
  by_contra! bound
  have small (k q : ℕ) (hp : q.Prime) (he : a (k+3) = lnm (terms k) q) : q ≤ B := by
    obtain ⟨j,hj,_,rfl⟩ := mem_terms_iff.mp (prime_in_prefix k q hp he)
    exact bound j hj hp
  obtain ⟨K,hK⟩ := novel_large B
  have no (j : ℕ) (hj : K+3 ≤ j) : ¬ (a j).Prime := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
    intro hp
    have high := hK k (by omega) _ hp (prime_novel k hp)
    exact (not_lt_of_ge (bound _ (by omega) hp)) high
  let M := Nat.factorial B * ((terms (K+1)).sum + 1)
  have hbig : (terms (K+1)).sum < M :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have hmul (q : ℕ) (hp : q.Prime) (hb : q ≤ B) : q ∣ M :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hb) _
  obtain ⟨T,hT⟩ := novel_large M
  let k := K+T+2
  obtain ⟨q,hq,_,he⟩ := selector k (no _ (by unfold k; omega)) (no _ (by unfold k; omega))
  have far := hT k (by unfold k; omega) q hq he
  rw [he] at far
  have hm := least_novel_prior (terms k) (by omega : 0 < M) (hmul q hq (small k q hq he)) far
  obtain ⟨j,hj,_,eq⟩ := mem_terms_iff.mp hm
  have later : K+3 < j := by
    by_contra! hx
    have old : M ∈ terms (K+1) := mem_terms_iff.mpr ⟨j,hj,by omega,eq⟩
    exact (not_le_of_gt hbig) (member_le_sum _ old)
  obtain ⟨t,rfl⟩ : ∃ t, j = t+2 := ⟨j-2,by omega⟩
  obtain ⟨p,hp,nd,ep⟩ := selector t (no _ (by omega)) (no _ (by omega))
  apply nd
  rw [eq]
  exact dvd_mul_of_dvd_right (hmul p hp (small t p hp ep)) _

/-- A semiprime that precedes one of its prime factors must have
arrived through the other factor. In particular it certifies that every
smaller positive multiple of the other factor has already appeared. -/
lemma semiprime {k p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (missing : q ∉ terms k) (old : p*q ∈ terms k)
    (pos : 0 < x) (dv : p ∣ x) (lt : x < p*q) : x ∈ terms k := by
  obtain ⟨j,hj,hjk,ej⟩ := mem_terms_iff.mp old
  have big : 2 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have late : 3 ≤ j := by
    by_contra! small
    interval_cases j <;> norm_num [a,terms] at ej <;> omega
  obtain ⟨t,rfl⟩ : ∃ t, j = t+3 := ⟨j-3,by omega⟩
  have which {r : ℕ} (hr : r.Prime) (hd : r ∣ a (t+3)) (mem : r ∈ terms k) : r = p := by
    rw [ej] at hd
    rcases hr.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    · exact (missing (((Nat.prime_dvd_prime_iff_eq hr hq).mp h) ▸ mem)).elim
  rcases classify t with ⟨r,hr,he⟩|⟨_,hr,hd,_,he⟩
  · have rd : r ∣ a (t+3) := he.symm ▸ (least_novel_spec (terms t) hr.pos).2.1
    have er := which hr rd (mem_prior_terms (by omega : t+1 ≤ k) (prime_in_prefix t r hr he))
    subst r
    exact mem_prior_terms (by omega : t ≤ k) (least_novel_prior _ pos dv (by rw [← he,ej];exact lt))
  · have rd : a (t+1) ∣ a (t+3) := by rw [he];exact dvd_mul_right _ _
    have er := which hr rd (mem_terms_iff.mpr ⟨t+1,by omega,by omega,rfl⟩)
    rw [er] at he
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos (he.symm.trans ej)
    exact (missing (mem_terms_iff.mpr ⟨t+2,by omega,by omega,eq⟩)).elim

/-- Omitting any one multiple of p forces a linear upper bound with
slope p immediately after every sufficiently large prime term. -/
theorem follower_bound {p x : ℕ} (hp : p.Prime) (pos : 0 < x) (dv : p ∣ x)
    (miss : ¬ ∃ j : ℕ, 1 ≤ j ∧ a j = x) (k : ℕ)
    (hq : (a (k+3)).Prime) (big : x < a (k+3)) :
    a (k+4) ≤ p * a (k+3) := by
  let q := a (k+3)
  have absent : q ∉ terms k := by
    have h := (least_novel_spec (terms k) hq.pos).2.2
    rwa [← prime_novel k hq] at h
  have high : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have hx : x < p*q := lt_trans big high
  by_contra! h
  have fm : a (k+4) = lnm (terms (k+1)) q := after_prime (k+1) hq
  rw [fm] at h
  have prior := least_novel_prior (terms (k+1)) (Nat.mul_pos hp.pos hq.pos) (dvd_mul_left q p) h
  rw [terms] at prior
  have hn : OMA.S_oeis_a367750.next (terms k) = q := (next_eq_a k).symm
  rw [hn] at prior
  have old : p*q ∈ terms k := (List.mem_cons.mp prior).resolve_left (ne_of_gt high)
  have incl := semiprime hp hq absent old pos dv hx
  obtain ⟨j,hj,_,ej⟩ := mem_terms_iff.mp incl
  exact miss ⟨j,hj,ej⟩

lemma large_at (B N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ (a (k+3)).Prime ∧ B < a (k+3) := by
  obtain ⟨j,hj,hp,gt⟩ := unbounded_prime (B+(terms N).sum)
  have high : N+3 ≤ j := by
    by_contra! h
    have hm : a j ∈ terms N := mem_terms_iff.mpr ⟨j,hj,by omega,rfl⟩
    have := member_le_sum _ hm
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
  exact ⟨k,by omega,hp,by omega⟩

/-- Covering the multiples of a prime lets its least unused multiple
exceed any fixed bound at some finite time. -/
lemma frontier {r : ℕ} (hr : r.Prime)
    (cover : ∀ x : ℕ, 0 < x → r ∣ x → ∃ j : ℕ, 1 ≤ j ∧ a j = x)
    (B : ℕ) : ∃ n : ℕ, B < lnm (terms n) r := by
  obtain ⟨n,hn⟩ := bounded_history B
  refine ⟨n, ?_⟩
  by_contra! le
  obtain ⟨hp,hd,hm⟩ := least_novel_spec (terms n) hr.pos
  exact hm (hn _ le (cover _ hp hd))

/-- Take the finitely many cutoffs in H1 simultaneously. -/
lemma small_factors (h : H1) (p : ℕ)
    (lower : ∀ r < p, r.Prime → ∀ B : ℕ, ∃ n : ℕ, B < lnm (terms n) r) :
    ∃ N : ℕ, ∀ k ≥ N, (a (k+3)).Prime → ∀ r < p, r.Prime →
      r ∣ a (k+4) → p * a (k+3) < a (k+4) := by
  have aux (u : ℕ) (hu : u ≤ p) :
      ∃ N : ℕ, ∀ k ≥ N, (a (k+3)).Prime → ∀ r < u, r.Prime →
        r ∣ a (k+4) → p * a (k+3) < a (k+4) := by
    induction u with
    | zero => exact ⟨0,fun _ _ _ r hr => (Nat.not_lt_zero r hr).elim⟩
    | succ u ih =>
      obtain ⟨K,hK⟩ := ih (by omega)
      by_cases hp : u.Prime
      · obtain ⟨L,hL⟩ := h u hp (lower u hu hp) p
        refine ⟨K+L,fun k hk hq r hr hpr hd => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|lt
        · exact hL k (by omega) hq hd
        · exact hK k (by omega) hq r lt hpr hd
      · refine ⟨K,fun k hk hq r hr hpr hd => hK k hk hq r ?_ hpr hd⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hr) (fun eq => hp (eq ▸ hpr))
  exact aux p le_rfl

lemma prime_multiples (h₁ : H1) (h₂ : H2) (p : ℕ) (hp : p.Prime) :
    ∀ x : ℕ, 0 < x → p ∣ x → ∃ j : ℕ, 1 ≤ j ∧ a j = x := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro x pos dv
    by_contra miss
    obtain ⟨N,hN⟩ := small_factors h₁ p
      (fun r lt hr => frontier hr (ih r lt hr))
    obtain ⟨K,hK⟩ := novel_large x
    have fixed (k : ℕ) (hk : N+K ≤ k) (hq : (a (k+3)).Prime) :
        a (k+4) = p * a (k+3) := by
      have gt := hK k (by omega) _ hq (prime_novel k hq)
      have cap := follower_bound hp pos dv miss k hq gt
      have first : a (k+4) = lnm (terms (k+1)) (a (k+3)) := after_prime (k+1) hq
      obtain ⟨_,hd,ne⟩ := least_novel_spec (terms (k+1)) hq.pos
      rw [← first] at hd ne
      obtain ⟨m,hm⟩ := hd
      have one : m ≠ 1 := by
        rintro rfl
        apply ne
        rw [hm,mul_one]
        exact mem_terms_iff.mpr ⟨k+3,by omega,by omega,rfl⟩
      rcases eq_or_lt_of_le cap with eq|lt
      · exact eq
      have below : m < p := by
        rw [hm,mul_comm] at lt
        exact (Nat.mul_lt_mul_right hq.pos).mp lt
      obtain ⟨r,hr,hdv⟩ := Nat.exists_prime_and_dvd one
      have mp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ a_pos (j:=k+4) (by omega))
      have hd' : r ∣ a (k+4) := by rw [hm];exact dvd_mul_of_dvd_right hdv _
      have hl := hN k (by omega) hq r (lt_of_le_of_lt (Nat.le_of_dvd mp hdv) below) hr hd'
      exact (not_lt_of_ge cap hl).elim
    obtain ⟨k,hk,hq,_⟩ := large_at x (N+K)
    obtain ⟨t,ht,htp,diff⟩ := h₂ p k hp hq (fixed k hk hq)
    exact diff (fixed t (by omega) htp)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R2.H1 := by
  intro h₁ h₂ x hx
  by_cases h : x = 1
  · exact ⟨1,le_rfl,a_one.trans h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  exact prime_multiples h₁ h₂ p hp x hx hd

end OMA.R_oeis_a367750_R2_H1_R1
