import OMAStatements.S_oeis_a350767

-- Problem: OEIS A350767
-- Credit: @samyycX

/-!
The proof first forces every prime to appear. If a particular prime were omitted,
every late term plus one would be a square or a prime. Dirichlet progressions
give arbitrary large representatives of each divisor-count class outside that set.
The least prime factor of the next divisor count would therefore tend to infinity,
forcing every late term plus one to be a square. A small admissible prime-power
multiple at the next step contradicts this square condition.

Once all primes occur, a second use of Dirichlet progressions opens every
divisor-count class arbitrarily late. Greedy minimality gives the natural
ordering within each class.
-/

namespace A350Core

def Comparable (D k : ℕ) : Prop := D ≠ k ∧ (D ∣ k ∨ k ∣ D)

private lemma prefix_bound {f : ℕ → ℕ} {P : ℕ → Prop}
    (h : ∃ N, ∀ n ≥ N, P (f n)) :
    ∃ B, ∀ x > B, ¬ P x → ∀ i, f i ≠ x := by
  obtain ⟨N,hN⟩ := h
  refine ⟨((List.range N).map f).sum, ?_⟩
  intro x hx hb i he
  by_cases hi : N ≤ i
  · exact hb (he ▸ hN i hi)
  · have hm : f i ∈ (List.range N).map f :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    have := List.le_sum_of_mem hm
    omega

private lemma uniform {Q : ℕ → ℕ → Prop} (b : ℕ)
    (h : ∀ j ≤ b, ∃ N, ∀ n ≥ N, Q j n) :
    ∃ N, ∀ n ≥ N, ∀ j ≤ b, Q j n := by
  induction b with
  | zero =>
    obtain ⟨N,hN⟩ := h 0 le_rfl
    exact ⟨N,fun n hn j hj => (Nat.eq_zero_of_le_zero hj) ▸ hN n hn⟩
  | succ b ih =>
    obtain ⟨K,hK⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨L,hL⟩ := h (b+1) le_rfl
    refine ⟨max K L, ?_⟩
    intro n hn j hj
    rcases Nat.le_succ_iff.mp hj with hj | rfl
    · exact hK n (by omega) j hj
    · exact hL n (by omega)

lemma primes_covered (f d : ℕ → ℕ) (hinj : Function.Injective f)
    (hD : ∀ n, 2 ≤ d (f n+1))
    (hpr : ∀ q, q.Prime → d q = 2) (hd2 : ∀ x, d x = 2 → x.Prime)
    (hodd : ∀ x, 0 < x → ¬ 2 ∣ d x → IsSquare x)
    (hstep : ∀ n, Comparable (d (f n+1)) (d (f (n+1))))
    (hgreedy : ∀ n x, 0 < x → (∀ i, f i ≠ x) → Comparable (d (f n+1)) (d x) →
      f (n+1) ≤ x)
    (hbad : ∀ k ≥ 2, ∀ B, ∃ x > B, d x = k ∧ ¬ IsSquare (x+1) ∧ ¬ (x+1).Prime)
    (hwitness : ∀ D, 2 ≤ D → 7 ≤ D.minFac →
      ∃ w, 2^(D.minFac-1) ≤ w ∧ w ≤ 3*2^(D.minFac-1) ∧
        Comparable D (d w) ∧ ¬ IsSquare (w+1))
    (hspike : ∀ D A, 2 ≤ D → 7 ≤ D.minFac → 1 < A → Comparable D (d A) →
      A ≤ 3*2^(D.minFac-1) → ¬ IsSquare (A+1)) :
    ∀ p, p.Prime → ∃ i, f i = p := by
  intro p hp
  by_contra! hmiss
  let D := fun n => d (f n+1)
  have grows (x : ℕ) : ∃ N, ∀ n ≥ N, x < f n := Filter.eventually_atTop.mp
    (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop x))
  have scarce {x : ℕ} (hx : 0 < x) (habs : ∀ i, f i ≠ x) :
      ∃ N, ∀ n ≥ N, ¬ Comparable (D n) (d x) := by
    obtain ⟨N,hN⟩ := grows x
    refine ⟨N,fun n hn h => ?_⟩
    exact (hN (n+1) (by omega)).not_ge (hgreedy n x hx habs h)
  obtain ⟨N,hN⟩ := scarce hp.pos hmiss
  have htypes : ∃ N, ∀ n ≥ N, IsSquare (f n+1) ∨ (f n+1).Prime := by
    refine ⟨N,?_⟩
    intro n hn
    by_cases he : D n = 2
    · exact Or.inr (hd2 _ he)
    · refine Or.inl (hodd _ (by omega) ?_)
      intro hdiv
      exact hN n hn (by rw [hpr _ hp]; exact ⟨he, Or.inr hdiv⟩)
  obtain ⟨B,hB⟩ := prefix_bound (P:=fun x => IsSquare (x+1) ∨ (x+1).Prime) htypes
  have rare (k : ℕ) (hk : 2 ≤ k) : ∃ N, ∀ n ≥ N, ¬ Comparable (D n) k := by
    obtain ⟨x,hx,hk',hs,hp'⟩ := hbad k hk B
    have hfree := hB x hx (by simpa using And.intro hs hp')
    obtain ⟨M,hM⟩ := scarce (x:=x) (by omega) hfree
    exact ⟨M,hk' ▸ hM⟩
  have avoid (k : ℕ) (hk : 2 ≤ k) : ∃ N, ∀ n ≥ N, ¬ k ∣ D n := by
    obtain ⟨M,hM⟩ := rare k hk
    obtain ⟨L,hL⟩ := rare (2*k) (by omega)
    refine ⟨max M L,?_⟩
    intro n hn h
    by_cases he : D n = k
    · exact hL n (by omega) (by rw [he]; exact ⟨by omega, Or.inl (dvd_mul_left _ _)⟩)
    · exact hM n (by omega) ⟨he,Or.inr h⟩
  obtain ⟨M,hM⟩ := avoid 2 le_rfl
  have hsquares : ∃ M, ∀ n ≥ M, IsSquare (f n+1) :=
    ⟨M,fun n hn => hodd _ (by omega) (hM n hn)⟩
  obtain ⟨B',hB'⟩ := prefix_bound (P:=fun x => IsSquare (x+1)) hsquares
  let T := max 7 (B'+2)
  obtain ⟨K,hK⟩ := uniform (Q:=fun k n => 2 ≤ k → ¬ k ∣ D n) T (by
    intro k _
    by_cases hk : 2 ≤ k
    · obtain ⟨L,hL⟩ := avoid k hk
      exact ⟨L,fun n hn _ => hL n hn⟩
    · exact ⟨0,fun _ _ h => (hk h).elim⟩)
  obtain ⟨I,hI⟩ := grows 1
  let n := max I (max M K)
  have hDn : 2 ≤ D n := hD n
  have hr : T < (D n).minFac := by
    by_contra! hle
    have hprime := Nat.minFac_prime (n:=D n) (by omega)
    exact hK n (by dsimp [n]; omega) _ hle hprime.two_le (Nat.minFac_dvd _)
  have hr7 : 7 ≤ (D n).minFac := by dsimp [T] at hr; omega
  obtain ⟨w,hwlow,hwhi,hw,hns⟩ := hwitness (D n) hDn hr7
  have hwB : B' < w := by
    have : (D n).minFac-1 < 2^((D n).minFac-1) := Nat.lt_two_pow_self
    dsimp [T] at hr; omega
  have hle := hgreedy n w (by omega) (hB' w hwB hns) hw
  have hnI : I ≤ n+1 := by dsimp [n]; omega
  have hnM : M ≤ n+1 := by dsimp [n]; omega
  exact hspike _ _ hDn hr7 (hI _ hnI) (hstep n) (hle.trans hwhi)
    (hodd _ (by omega) (hM _ hnM))

end A350Core

namespace A350

open OMA.S_oeis_a350767 A350Core

lemma d_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : d (p^e) = e+1 := by
  simp [d,Nat.divisors_prime_pow hp]

lemma d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by simpa using d_pow hp 1

lemma pair_subset {m : ℕ} (hm : m ≠ 0) : ({1,m} : Finset ℕ) ⊆ m.divisors := by
  simp [Finset.insert_subset_iff,Nat.mem_divisors,hm]

lemma d_ge_two {m : ℕ} (hm : 1 < m) : 2 ≤ d m := by
  have := Finset.card_le_card (pair_subset (m:=m) (by omega))
  simpa [d,show 1 ≠ m by omega] using this

lemma prime_of_d_two {m : ℕ} (h : d m = 2) : m.Prime := by
  have hm : 1 < m := by
    by_contra! hx
    interval_cases m <;> simp [d] at h
  have hsub := pair_subset (m:=m) (by omega)
  have he : ({1,m} : Finset ℕ) = m.divisors := Finset.eq_of_subset_of_card_le hsub (by
    simp [show 1 ≠ m by omega]; exact h.le)
  have hp := Nat.minFac_prime (n:=m) (by omega)
  have hmem : m.minFac ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
  rw [← he] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  exact (hmem.resolve_left hp.ne_one) ▸ hp

lemma square_of_d_odd {m : ℕ} (hm : 0 < m) (h : ¬ 2 ∣ d m) : IsSquare m := by
  have hodd : Odd m.divisors.card := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd,d] using h)
  rw [Nat.card_divisors hm.ne'] at hodd
  let r := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  refine ⟨r,?_⟩
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      simpa only [Finsupp.prod,Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hoddp := Nat.odd_iff.mp (hodd.of_dvd_nat (Finset.dvd_prod_of_mem _ hp))
      rw [← pow_mul,show m.factorization p/2*2 = m.factorization p by omega]
    _ = r*r := by rw [Finset.prod_pow,pow_two]

noncomputable def s (n : ℕ) := (terms n).headD 0

lemma next_spec (l : List ℕ) (h : 0 < l.headD 0) :
    let x := OMA.S_oeis_a350767.next l
    0 < x ∧ x ∉ l ∧ Comparable (d (l.headD 0+1)) (d x) := by
  have hd : 2 ≤ d (l.headD 0+1) := d_ge_two (by omega)
  let D := d (l.headD 0+1)
  obtain ⟨p,hp,hr⟩ := Nat.exists_infinite_primes (l.sum+1)
  let E := 2*D-1
  have hE : 0 < E := by dsimp [E,D]; omega
  have hw := Nat.le_pow hE (a:=p)
  have hfree : p^E ∉ l := fun hh => by have := List.le_sum_of_mem hh; omega
  have hrel : d (p^E) = 2*D := by rw [d_pow hr]; dsimp [E,D]; omega
  have hh := Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ m ∉ l ∧ d m ≠ D ∧ (D ∣ d m ∨ d m ∣ D)})
    (show Set.Nonempty _ from ⟨p^E,pow_pos hr.pos _,hfree,by rw [hrel]; dsimp [D]; omega,
      Or.inl (hrel ▸ dvd_mul_left _ _)⟩)
  exact ⟨hh.1,hh.2.1,Ne.symm hh.2.2.1,hh.2.2.2⟩

lemma s_zero : s 0 = 1 := rfl

lemma s_pos (n : ℕ) : 0 < s n := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec _ ih).1

lemma s_rule (n : ℕ) : Comparable (d (s n+1)) (d (s (n+1))) := (next_spec _ (s_pos n)).2.2

lemma s_novel (n : ℕ) : s (n+1) ∉ terms n := (next_spec _ (s_pos n)).2.1

lemma mem_terms {n x : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, s i = x := by
  induction n with
  | zero => simp [terms,s_zero,eq_comm]
  | succ n ih =>
    change x ∈ s (n+1) :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨_,le_rfl,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.le_succ_iff.mp hi with hi|rfl
      · exact Or.inr ⟨i,hi,rfl⟩
      · exact Or.inl rfl

lemma s_inj : Function.Injective s := by
  suffices h : ∀ i j, i < j → s i ≠ s j by
    intro i j he
    rcases lt_trichotomy i j with hlt|h'|hlt
    · exact (h _ _ hlt he).elim
    · exact h'
    · exact (h _ _ hlt he.symm).elim
  intro i j hi he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact s_novel j (mem_terms.mpr ⟨i,by omega,he⟩)

lemma s_le {n x : ℕ} (hx : 0 < x) (hfree : x ∉ terms n) (hr : Comparable (d (s n+1)) (d x)) :
    s (n+1) ≤ x := Nat.sInf_le ⟨hx,hfree,hr.1.symm,hr.2⟩

lemma terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

lemma a_eq_s (n : ℕ) : a (n+1) = s n := by
  unfold a
  simp only [Nat.add_sub_cancel,terms,List.reverse_cons]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [terms,List.reverse_cons]
    rw [List.getD_eq_getElem _ _ (by simp [terms_length])]
    rw [List.getElem_append_left (by simp [terms_length])]
    rw [List.getElem_append_right (by simp [terms_length])]
    simp [terms_length,s,terms]

end A350

namespace A350Core

open OMA.S_oeis_a350767

private lemma small_oddpart_nonsquare {A e : ℕ} (he : 6 ≤ e) (ha : 0 < A)
    (hd : 2^e ∣ A) (hb : A ≤ 3*2^e) : ¬ IsSquare (A+1) := by
  obtain ⟨u,hu⟩ := hd
  have hpow : 0 < 2^e := by positivity
  have hp64 : 64 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hu3 : u ≤ 3 := Nat.le_of_mul_le_mul_left (by simpa [hu,Nat.mul_comm] using hb) hpow
  have hupos : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ ha)
  have htwo : 2 ∣ 2^e := by simpa only [pow_one] using (pow_dvd_pow 2 (by omega : 1 ≤ e))
  have heven : 2 ∣ A := htwo.trans ⟨u,hu⟩
  rintro ⟨t,ht⟩
  have hodd : t%2 = 1 := by
    have h := congrArg (· % 2) ht
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd heven,Nat.mul_mod] at h
    by_contra! hn
    have : t%2=0 := by omega
    simp [this] at h
  let z := t/2
  have htz : t = 2*z+1 := by dsimp [z]; omega
  have hprod : A = 4*z*(z+1) := by rw [htz] at ht; nlinarith
  have hzbound (v : ℕ) (hv : Odd v) (hdv : v ∣ A) : v ≤ 3 := by
    rw [hu] at hdv
    have hvu := (hv.coprime_two_right.pow_right e).dvd_of_dvd_mul_left hdv
    exact (Nat.le_of_dvd hupos hvu).trans hu3
  have hsmall : z ≤ 3 := by
    by_cases h : z%2=1
    · exact hzbound z (Nat.odd_iff.mpr h) (by rw [hprod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · have := hzbound (z+1) (Nat.odd_iff.mpr (by omega)) (by rw [hprod]; exact dvd_mul_left _ _)
      omega
  have hA := Nat.le_mul_of_pos_right (2^e) hupos
  have hlim : t*t ≤ 7*7 := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma growth (e : ℕ) (he : 3 ≤ e) : 3*2^e < 3^e := by
  induction e,he using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ,pow_succ]; omega

theorem hspike (D A : ℕ) (hD : 2 ≤ D) (hr : 7 ≤ D.minFac) (ha : 1 < A)
    (hc : Comparable D (d A)) (hb : A ≤ 3*2^(D.minFac-1)) : ¬ IsSquare (A+1) := by
  let r := D.minFac
  have hdpos : 0 < d A := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
  have hdne : d A ≠ 1 := by intro h; have := (Nat.divisors_card_eq_one_iff A).mp h; omega
  obtain ⟨p,pp,hpr,hpd⟩ : ∃ p : ℕ, p.Prime ∧ r ≤ p ∧ p ∣ d A := by
    rcases hc.2 with h | h
    · exact ⟨r,Nat.minFac_prime (by omega),le_rfl,(Nat.minFac_dvd D).trans h⟩
    · let p := (d A).minFac
      have pp : p.Prime := Nat.minFac_prime hdne
      exact ⟨p,pp,Nat.minFac_le_of_dvd pp.two_le ((Nat.minFac_dvd _).trans h),Nat.minFac_dvd _⟩
  rw [d,Nat.card_divisors (by omega)] at hpd
  obtain ⟨q,hq,hfact⟩ := (pp.prime.dvd_finsetProd_iff _).mp hpd
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hsize := Nat.le_of_dvd (show 0 < A.factorization q+1 by omega) hfact
  have hdq : q^(r-1) ∣ A := (hqprime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hq2 : q=2 := by
    by_contra! h
    have h3 : 3 ≤ q := by have := hqprime.two_le; omega
    have hqbound := (Nat.pow_le_pow_left h3 (r-1)).trans (Nat.le_of_dvd (by omega : 0 < A) hdq)
    have hbig := growth (r-1) (by dsimp [r]; omega)
    change A ≤ 3*2^(r-1) at hb
    omega
  subst q
  exact small_oddpart_nonsquare (by dsimp [r]; omega) (by omega) hdq hb

theorem hwitness (D : ℕ) (_hD : 2 ≤ D) (hr : 7 ≤ D.minFac) :
    ∃ w, 2^(D.minFac-1) ≤ w ∧ w ≤ 3*2^(D.minFac-1) ∧ Comparable D (d w) ∧ ¬ IsSquare (w+1) := by
  let r := D.minFac
  let v := 2^(r-1)
  have hp : 0 < v := by dsimp [v]; positivity
  have hv : d v = r := by
    simp [d,v,Nat.divisors_prime_pow Nat.prime_two,show r-1+1=r by dsimp [r]; omega]
  by_cases he : D=r
  · have hcount : d (3*v) = 2*r := by
      have hcop : Nat.Coprime 3 v := (by decide : Nat.Coprime 3 2).pow_right _
      exact (hcop.card_divisors_mul).trans (congrArg₂ (·*·) (by decide : d 3=2) hv)
    have hb : v ≤ 3*v := by omega
    refine ⟨3*v,hb,le_rfl,?_,?_⟩
    · rw [hcount]; exact ⟨by omega,Or.inl (he ▸ dvd_mul_left _ _)⟩
    · exact small_oddpart_nonsquare (e:=r-1) (by dsimp [r]; omega) (by omega) (dvd_mul_left _ _) le_rfl
  · refine ⟨v,le_rfl,by change v ≤ 3*v; omega,?_,?_⟩
    · rw [hv]; exact ⟨he,Or.inr (Nat.minFac_dvd _)⟩
    · exact small_oddpart_nonsquare (e:=r-1) (by dsimp [r]; omega) hp (dvd_refl _) (by change v ≤ 3*v; omega)

end A350Core

namespace A350
open OMA.S_oeis_a350767

theorem bad_reps : ∀ k ≥ 2, ∀ B, ∃ x > B, d x = k ∧ ¬ IsSquare (x+1) ∧ ¬ (x+1).Prime := by
  intro k hk B
  obtain ⟨q,hq,hpq,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 3) (q:=4) (a:=1)
    (by decide) (by decide)
  have hpow : q ≤ q^(k-1) := Nat.le_pow (by omega)
  have hr : (q^(k-1)+1) % 4 = 2 := by
    simpa [Nat.ModEq] using ((hm.pow (k-1)).add_right 1)
  refine ⟨q^(k-1),by omega,?_,?_,?_⟩
  · simp [d,Nat.divisors_prime_pow hpq]; omega
  · rintro ⟨z,hz⟩
    rw [hz,Nat.mul_mod] at hr
    have hzmod : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
    rcases hzmod with h | h | h | h <;> norm_num [h] at hr
  · intro hp
    rcases hp.eq_two_or_odd with h | h <;> omega

theorem prime_triggers : ∀ k ≥ 2, ∀ B, ∃ q > B, q.Prime ∧ A350Core.Comparable (d (q+1)) k := by
  intro k hk B
  obtain ⟨t,rfl⟩ : ∃ t, k = t+2 := ⟨k-2,by omega⟩
  let M : ℕ := 2^t
  have hM : 0 < M := by dsimp [M]; positivity
  have hpow : 2^(t+2) = 4*M := by dsimp [M]; rw [pow_add]; ring
  have hpow' : 2^(t+1) = 2*M := by dsimp [M]; rw [pow_succ]; ring
  have hodd : Odd (2*M-1) := ⟨M-1,by omega⟩
  have hcop : (2*M-1).Coprime (2^(t+2)) := (Nat.coprime_two_right.mpr hodd).pow_right _
  obtain ⟨q,hq,hpq,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (4*M))
    (by positivity : 2^(t+2)≠0) hcop
  rw [hpow] at hm
  let j := q/(4*M)
  have hj : 0 < j := Nat.div_pos (by omega) (by omega)
  have hrem : q%(4*M) = 2*M-1 :=
    Eq.trans (show q%(4*M) = (2*M-1)%(4*M) from hm) (Nat.mod_eq_of_lt (by omega))
  have hfac : q+1=2^(t+1)*(2*j+1) := by
    rw [hpow']
    have hr := Nat.mod_add_div q (4*M)
    rw [hrem] at hr
    change 2*M-1+4*M*j=q at hr
    have hM' : 2*M-1+1=2*M := by omega
    nlinarith
  have hco : (2^(t+1)).Coprime (2*j+1) := (Nat.coprime_two_left.mpr ⟨j,rfl⟩).pow_left _
  have hcount : d (q+1) = (t+2) * d (2*j+1) := by
    rw [hfac]
    simp [d,hco.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two]
  have h2 : 1 < d (2*j+1) := by
    apply Finset.one_lt_card.mpr
    exact ⟨1,Nat.one_mem_divisors.mpr (by omega),_,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,by omega⟩
  refine ⟨q,by omega,hpq,?_,Or.inr ⟨d (2*j+1),hcount⟩⟩
  nlinarith

end A350

namespace A350

open OMA.S_oeis_a350767 A350Core

lemma done_of_primes (hpr : ∀ p, p.Prime → ∃ i, s i = p)
    (htr : ∀ k ≥ 2, ∀ B, ∃ q > B, q.Prime ∧ Comparable (d (q+1)) k) :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
    ∀ m n : ℕ, 1 ≤ m → m < n → d (a m) = d (a n) → a m < a n := by
  have covers {m : ℕ} (hm : 1 ≤ m) : ∃ i, s i = m := by
    by_cases he : m = 1
    · exact ⟨0,s_zero.trans he.symm⟩
    by_contra! hmiss
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      (s_inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))
    obtain ⟨q,hq,hqp,hrel⟩ := htr (d m) (d_ge_two (by omega)) (((List.range N).map s).sum)
    obtain ⟨i,hi⟩ := hpr q hqp
    have hiN : N ≤ i := by
      by_contra! h
      have hmem : s i ∈ (List.range N).map s := List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
      have := List.le_sum_of_mem hmem
      omega
    have hfree : m ∉ terms i := fun h => by
      obtain ⟨t,_,ht⟩ := mem_terms.mp h
      exact hmiss _ ht
    have hle := s_le hm hfree (hi ▸ hrel)
    exact (hN (i+1) (by omega)).not_ge hle
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 1 ≤ a (n+1)
    rw [a_eq_s]
    exact s_pos n
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [a_eq_s,a_eq_s] at he
    exact congrArg Nat.succ (s_inj he)
  · intro m hm
    obtain ⟨i,hi⟩ := covers hm
    exact ⟨i+1,by simp, (a_eq_s i).trans hi⟩
  · intro m n hm hlt
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [a_eq_s,a_eq_s]
    intro hd
    have hne : s i ≠ s j := fun h => by have := s_inj h; omega
    cases i with
    | zero => rw [s_zero] at hne ⊢; have := s_pos j; omega
    | succ k =>
      have hfree : s j ∉ terms k := by
        intro h
        obtain ⟨t,ht,he⟩ := mem_terms.mp h
        have := s_inj he
        omega
      have hrel := s_rule k
      rw [hd] at hrel
      exact lt_of_le_of_ne (s_le (s_pos _) hfree hrel) hne

end A350

open OMA.S_oeis_a350767 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350767.main := by
  apply A350.done_of_primes _ A350.prime_triggers
  apply A350Core.primes_covered A350.s d A350.s_inj
  · intro n
    exact A350.d_ge_two (by have := A350.s_pos n; omega)
  · exact fun _ hp => A350.d_prime hp
  · exact fun _ h => A350.prime_of_d_two h
  · exact fun _ hm h => A350.square_of_d_odd hm h
  · exact A350.s_rule
  · intro n x hx hmiss hrel
    apply A350.s_le hx _ hrel
    intro h
    obtain ⟨i,_,hi⟩ := A350.mem_terms.mp h
    exact hmiss i hi
  · exact A350.bad_reps
  · exact A350Core.hwitness
  · exact A350Core.hspike
