import OMAStatements.S_oeis_a367082

/-!
# A367082. Odd prime coverage and the Mersenne criterion

A driver is the prime q selected for the next term. For consecutive
primes P,Q let s,t be their positions. Call the interval from s to t
a phase. Prime indices in Nat.nth are zero-based, positions start at 1.

Credit to @sunidhiashtekar for the phase idea (desk note 1647567)
and @rautej1 for the prime-order and prime-coverage code from R2.
The original sequence is due to David James Sycamore and Michael De Vlieger.

Unconditional results in this file

* nonpowers proves the whole second range hypothesis of R2. Every
  number with an odd prime divisor occurs. The gaps t-s are unbounded,
  and every sufficiently long phase forces each fixed odd prime driver.
* bij_iff_powers and powers_iff characterize bijectivity exactly.
  It is equivalent to arbitrarily large Mersenne primes P having
  2t ≥ 2s+3P. The decisive pair is P²,P(P+1). Inherited choices of 2
  cannot perpetuate the supply of powers of two without such pairs.
* sparse_powers bounds their count through N by a constant plus the
  number of primes up to floor(log₂(N+1)). Thus a move at or before
  a large prime P with driver 2 has value below P (no_large_two).

The sufficient reduction uses the branch with 3P immediately before P.
For large Mersenne P the value 3(P+1) must still be unused at P.
An additional unused multiple of 3 below 3Q is necessary for a long
phase (needs_hole). On the exit alternatives of H2 it also suffices.
The two hypotheses concern an arithmetic condition on the prefix through
P and the possible first multiples of Q. Both remain open.
-/

/- Prime entry and order. The code through prime_order is adapted
from @rautej1 following a note by @sunidhiashtekar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0db2c240b7f034c53d417ae682dddc51c5e04cdc/reductions/oeis-a367082.R2.lean
-/
namespace OMA.R_oeis_a367082_R3

open OMA.S_oeis_a367082

theorem sym_finite {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ({r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)}).Finite := by
  apply (Set.finite_Iic (max x y)).subset
  rintro r ⟨_,h⟩
  by_cases hd : r ∣ x
  · exact (Nat.le_of_dvd hx hd).trans (le_max_left _ _)
  · have hy' : r ∣ y := by by_contra no; exact hd (h.mpr no)
    exact (Nat.le_of_dvd hy hy').trans (le_max_right _ _)

theorem q_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : (q x y).Prime := by
  classical
  unfold q
  split_ifs with h
  · exact ((show ({r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)}).Nonempty from h).csSup_mem (sym_finite hx hy)).1
  · apply (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}) ?_).1
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max x y + 1)
    exact ⟨p,prime, fun h => by have := Nat.le_of_dvd hx h; omega,
      fun h => by have := Nat.le_of_dvd hy h; omega⟩

theorem selector_le {x y p : ℕ} (hp : p.Prime) (_hx : 0 < x) (_hy : 0 < y)
    (bound : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (nx : ¬ p ∣ x) (ny : ¬ p ∣ y) : q x y ≤ p := by
  classical
  unfold q
  split_ifs with h
  · apply csSup_le h
    rintro r ⟨hr, hd⟩
    exact bound r hr (by by_cases h : r ∣ y; exact Or.inr h; exact Or.inl (hd.mpr h))
  · exact Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x ∧ ¬ r ∣ y}) ⟨hp,nx,ny⟩

theorem selector_eq {x y p : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (bound : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (dx : p ∣ x) (ny : ¬ p ∣ y) : q x y = p := by
  classical
  have pm : p ∈ {r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)} := ⟨hp, fun _ => ny, fun _ => dx⟩
  have nonempty : ({r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)}).Nonempty := ⟨_,pm⟩
  rw [q, if_pos (show ∃ r : ℕ, r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y) from nonempty)]
  apply le_antisymm _ (le_csSup (sym_finite hx hy).bddAbove pm)
  apply csSup_le nonempty
  rintro r ⟨hr,hd⟩
  exact bound r hr (by by_cases h : r ∣ y; exact Or.inr h; exact Or.inl (hd.mpr h))

theorem chosen {L : List ℕ} (hd : 0 < (q (L.getLastD 0) (L.dropLast.getLastD 0))) : (0 < (next L) ∧ (next L) ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ (next L)) := by
  classical
  apply Nat.sInf_mem (s := {m : ℕ | (0 < m ∧ m ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ m)})
  let v := L.sum + 1
  have hn : v * (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∉ L := by
    intro hm
    have h := List.le_sum_of_mem hm
    have hg : v ≤ v*(q (L.getLastD 0) (L.dropLast.getLastD 0)) := Nat.le_mul_of_pos_right _ hd
    dsimp [v] at *; omega
  exact ⟨v*(q (L.getLastD 0) (L.dropLast.getLastD 0)), Nat.mul_pos (by dsimp [v]; omega) hd, hn, dvd_mul_left _ _⟩

theorem next_le {L : List ℕ} {m : ℕ} (h : (0 < m ∧ m ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ m)) : next L ≤ m :=
  Nat.sInf_le (s := {m : ℕ | (0 < m ∧ m ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ m)}) h

theorem len (n : ℕ) : (terms n).length = n+2 := by induction n <;> simp_all [terms]
theorem last_mem {L : List ℕ} (h : L ≠ []) : L.getLastD 0 ∈ L := by
  cases L with
  | nil => contradiction
  | cons a xs => simpa only [List.getLastD_cons] using List.getLastD_mem_cons (a := a) (l := xs)
theorem nonnil (n : ℕ) : terms n ≠ [] := by intro h; have := len n; rw [h] at this; simp at this
theorem nonnil_drop (n : ℕ) : (terms n).dropLast ≠ [] := by
  intro h; have hh := congrArg List.length h; simp [len] at hh
theorem last0 (n : ℕ) : (terms n).getLastD 0 ∈ terms n := last_mem (nonnil _)
theorem earlier0 (n : ℕ) : (terms n).dropLast.getLastD 0 ∈ (terms n).dropLast := last_mem (nonnil_drop _)
theorem data_ok (n : ℕ) : (∀ x ∈ terms n, 0 < x) ∧ (terms n).Nodup := by
  induction n with
  | zero => norm_num [terms]
  | succ n ih =>
    have c := chosen (q_prime (ih.1 _ (last0 n)) (ih.1 _ (List.mem_of_mem_dropLast (earlier0 n)))).pos
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (show x ∈ terms n ∨ x = next (terms n) by simpa [terms] using hx) with hx | rfl
      · exact ih.1 x hx
      · exact c.1
    · simp [terms, List.nodup_append, ih.2]
      rintro x hx rfl
      exact c.2.1 hx

theorem missing_bound (p : ℕ) (hp : p.Prime) (n : ℕ) (notmem : p ∉ terms n) :
    (∀ x ∈ terms n, x ≤ p^2 ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ≤ p) ∧
    ∀ x ∈ (terms n).dropLast, ¬p ∣ x := by
  induction n with
  | zero =>
    have hp2 := hp.two_le
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at notmem ⊢
    constructor
    · rintro x (rfl | rfl) <;> refine ⟨by nlinarith, fun r hr hd => ?_⟩
      · exact (Nat.le_of_dvd (by decide : 0<1) hd).trans (by omega)
      · exact (Nat.le_of_dvd (by decide : 0<2) hd).trans hp2
    · simp [Nat.dvd_one, hp.ne_one]
  | succ n ih =>
    have nh : p ∉ terms n ∧ next (terms n) ≠ p := by simpa [terms,eq_comm] using notmem
    obtain ⟨old,drop⟩ := ih nh.1
    let L := terms n
    let d := (q (L.getLastD 0) (L.dropLast.getLastD 0))
    have xm := last0 n
    have ym := earlier0 n
    have ym' := List.mem_of_mem_dropLast ym
    have xp := (data_ok n).1 _ xm
    have yp := (data_ok n).1 _ ym'
    have dp : d.Prime := q_prime xp yp
    have c : (0 < (next L) ∧ (next L) ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ (next L)) := chosen dp.pos
    have bd (r : ℕ) (hr : r.Prime)
        (hit : r ∣ L.getLastD 0 ∨ r ∣ L.dropLast.getLastD 0) : r ≤ p := by
      rcases hit with h | h
      · exact (old _ xm).2 r hr h
      · exact (old _ ym').2 r hr h
    have nx : ¬p ∣ L.getLastD 0 := by
      intro hx
      have de : d=p := selector_eq hp xp yp bd hx (drop _ ym)
      have fit : (0 < p ∧ p ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ p) := ⟨hp.pos,nh.1, by change d ∣ p; rw [de]⟩
      have hdvd : p ∣ next L := de ▸ c.2.2
      exact nh.2 (le_antisymm (next_le fit) (Nat.le_of_dvd c.1 hdvd))
    have no (x : ℕ) (hx : x ∈ L) : ¬p ∣ x := by
      by_cases eqn : x = L.getLastD 0
      · simpa [eqn] using nx
      · exact drop x (List.mem_dropLast_of_mem_of_ne_getLastD hx eqn)
    have hdp : d ≤ p := selector_le hp xp yp bd nx (drop _ ym)
    have fit : (0 < (d*p) ∧ (d*p) ∉ L ∧ (q (L.getLastD 0) (L.dropLast.getLastD 0)) ∣ (d*p)) := ⟨Nat.mul_pos dp.pos hp.pos,
      fun hy => no _ hy (dvd_mul_left _ _), dvd_mul_right _ _⟩
    have sz := next_le fit
    obtain ⟨k,hk⟩ := c.2.2
    have kp : k ≤ p := by
      change next L = d*k at hk
      rw [hk] at sz
      exact Nat.le_of_mul_le_mul_left sz dp.pos
    have new : next L ≤ p^2 ∧ ∀ r : ℕ, r.Prime → r ∣ next L → r ≤ p := by
      refine ⟨sz.trans (by simpa [pow_two] using Nat.mul_le_mul_right p hdp), ?_⟩
      intro r hr hrm
      change next L = d*k at hk
      rw [hk] at hrm
      rcases hr.dvd_mul.mp hrm with h | h
      · exact (Nat.le_of_dvd dp.pos h).trans hdp
      · have hkpos : 0 < k := by
          apply Nat.pos_of_ne_zero
          intro h0
          exact c.1.ne' (by simpa [h0] using hk)
        exact (Nat.le_of_dvd hkpos h).trans kp
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (show x ∈ terms n ∨ x = next L by simpa [terms,L] using hx) with hx | rfl
      · exact old x hx
      · exact new
    · simpa [terms, L] using no
theorem older (i j : ℕ) (h : i ≤ j) : terms i <+: terms j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (List.prefix_append _ _)

theorem read_at {n i : ℕ} (_hi : 1 ≤ i) (h : i ≤ n+2) :
    a i = (terms n)[i-1]'(by rw [len]; omega) := by
  have bi : i-1 < (terms i).length := by rw [len]; omega
  rw [a, List.getD_eq_getElem (terms i) 0 bi]
  by_cases ij : i ≤ n
  · exact (older i n ij).getElem bi
  · exact ((older n i (by omega)).getElem (by rw [len]; omega : i-1 < (terms n).length)).symm

theorem index_of_mem {n x : ℕ} (h : x ∈ terms n) :
    ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ a i = x := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
  have bj := hj
  rw [len] at bj
  exact ⟨j+1,by omega,by omega, by simpa using (read_at (n := n) (i := j+1) (by omega) (by omega)).trans (by simpa using he)⟩

/-- All primes are represented, with a quadratic bound on their position. -/
theorem prime_by_square {p : ℕ} (hp : p.Prime) : ∃ i, 1 ≤ i ∧ i ≤ p^2+2 ∧ a i = p := by
  apply index_of_mem (n := p^2)
  by_contra missing
  have h := (missing_bound p hp (p^2) missing).1
  have sub : (terms (p^2)).toFinset ⊆ Finset.range (p^2+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h x (List.mem_toFinset.mp hx)).1)
  have hc := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (data_ok _).2, len, Finset.card_range] at hc
  omega

theorem pos_a {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rw [read_at (n := i) hi (by omega)]
  exact (data_ok i).1 _ (List.getElem_mem _)

theorem inj_a {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i=j := by
  let n := i+j
  rw [read_at (n:=n) hi (by dsimp[n]; omega), read_at (n:=n) hj (by dsimp[n]; omega)] at h
  have hh := (data_ok n).2.getElem_inj_iff.mp h
  omega

theorem prime_order {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : (a i).Prime)
    (hq : (a j).Prime) (lt : a i < a j) : i < j := by
  by_contra! hji
  have jbig : 2 ≤ j := by
    by_contra! hj0
    have eq1 : j=1 := by omega
    rw [eq1] at hq
    norm_num [a,terms] at hq
  let n := j-2
  have last : j = n+2 := by dsimp[n];omega
  have qmem : a j ∈ terms n := by
    rw [read_at (n := n) hj last.le]
    exact List.getElem_mem _
  by_cases h : a i ∈ terms n
  · obtain ⟨v,hv,ub,eqv⟩ := index_of_mem h
    have := inj_a hv hi eqv
    have : i = j := by omega
    simp [this] at lt
  · have hb := ((missing_bound _ hp n h).1 _ qmem).2 _ hq (dvd_refl _)
    omega

open Filter Real in
theorem prime_index_superlinear (C : ℕ) : ∃ n : ℕ, C * (n+1) < Nat.nth Nat.Prime n := by
  have ht : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
        tendsto_id)
  have hπ := ht.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have hl : ∀ᶠ n : ℕ in atTop, (C:ℝ) * (log 4 + 1) < log (Nat.nth Nat.Prime n) :=
    (tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop _)
  obtain ⟨n,hb,hh⟩ := (hπ.and hl).exists
  rw [Nat.floor_natCast, Nat.primeCounting, Nat.primeCounting',
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at hb
  have hp : (1:ℝ) < Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).one_lt
  have h := (le_div_iff₀ (log_pos hp)).mp hb
  have hs : (C:ℝ) * ((n+1:ℕ):ℝ) < Nat.nth Nat.Prime n := by
    apply lt_of_mul_lt_mul_right _ (log_pos hp).le
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) C),
      mul_lt_mul_of_pos_right hh (zero_lt_one.trans hp)]
  exact ⟨n,by exact_mod_cast hs⟩

theorem missing_small_factor {P z : ℕ} (hb : 1024 ≤ P) (hz : 0 < z) (hs : z ≤ P^2) :
    ∃ r, Nat.Prime r ∧ r < P ∧ ¬ r ∣ z := by
  obtain ⟨r,hr,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P/10) (by omega)
  obtain ⟨s,hs',h3,h4⟩ := Nat.exists_prime_lt_and_le_two_mul r hr.ne_zero
  obtain ⟨t,ht,h5,h6⟩ := Nat.exists_prime_lt_and_le_two_mul s hs'.ne_zero
  by_contra! h
  have hrs := (Nat.coprime_primes hr hs').mpr h3.ne
  have hst := (Nat.coprime_primes hs' ht).mpr h5.ne
  have hrt := (Nat.coprime_primes hr ht).mpr (h3.trans h5).ne
  have hd : r*s*t ∣ z := (Nat.coprime_mul_iff_left.mpr ⟨hrt,hst⟩).mul_dvd_of_dvd_of_dvd
    (hrs.mul_dvd_of_dvd_of_dvd (h r hr (by omega)) (h s hs' (by omega))) (h t ht (by omega))
  have hu : P^3 ≤ 1000 * P^2 := by
    calc
      _ = P*P*P := by ring
      _ ≤ (10*r)*(10*s)*(10*t) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = 1000 * (r*s*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_of_dvd hz hd).trans hs)
  rw [show 3 = 2+1 by rfl, pow_succ'] at hu
  exact (Nat.not_le_of_lt (by omega : 1000 < P))
    (Nat.le_of_mul_le_mul_right hu (pow_pos (by omega : 0 < P) 2))

theorem occurs_iff {n z : ℕ} :
    z ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ a i = z := by
  refine ⟨index_of_mem,?_⟩
  rintro ⟨i,hi,h,rfl⟩
  rw [read_at (n := n) hi h]
  exact List.getElem_mem _

theorem recurrence (k : ℕ) : a (k+3) = next (terms k) := by
  rw [read_at (n:=k+1) (by omega) (by omega)]
  simp only [terms]
  rw [List.getElem_append_right (by rw [len];omega)]
  simp [len]

theorem last_terms (k : ℕ) :
    (terms k).getLastD 0 = a (k+2) ∧ (terms k).dropLast.getLastD 0 = a (k+1) := by
  induction k with
  | zero =>
    constructor
    · rw [read_at (n:=0) (by omega) (by omega)]; rfl
    · rw [read_at (n:=0) (by omega) (by omega)]; rfl
  | succ k ih =>
    change (terms (k+1)).getLastD 0 = a (k+3) ∧
      (terms (k+1)).dropLast.getLastD 0 = a (k+2)
    rw [recurrence,terms,List.dropLast_concat,ih.1]
    cases terms k <;> simp [List.getLastD]

theorem action {i : ℕ} (hi : 3 ≤ i) :
    let p := q (a (i-1)) (a (i-2))
    p.Prime ∧ p ∣ a i ∧ ∀ m : ℕ, 0 < m → p ∣ m → m < a i →
      ∃ j, 1 ≤ j ∧ j < i ∧ a j = m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  let p := q (a (k+2)) (a (k+1))
  have hp : p.Prime := q_prime (pos_a (by omega)) (pos_a (by omega))
  have hd : q ((terms k).getLastD 0) ((terms k).dropLast.getLastD 0) = p :=
    by rw [(last_terms k).1,(last_terms k).2]
  have hh := chosen (L := terms k) (hd.symm ▸ hp.pos)
  rw [hd] at hh
  refine ⟨hp,by rw [recurrence]; exact hh.2.2,fun m hm hm' hlt => ?_⟩
  by_cases he : m ∈ terms k
  · obtain ⟨j,hj,hj',hja⟩ := index_of_mem he
    exact ⟨j,hj,by omega,hja⟩
  rw [recurrence] at hlt
  exact (hlt.not_ge (next_le (L := terms k) ⟨hm,he,by rw [hd]; exact hm'⟩)).elim

theorem choose_fresh {i m : ℕ} (hi : 3 ≤ i) (hm : 0 < m)
    (hd : q (a (i-1)) (a (i-2)) ∣ m) (hf : ∀ j, 1 ≤ j → j < i → a j ≠ m) :
    a i ≤ m := by
  by_contra! h
  obtain ⟨j,hj,hji,he⟩ := (action hi).2.2 _ hm hd h
  exact hf j hj hji he

theorem other_driver {i t : ℕ} (hi : 3 ≤ i) (ht : t.Prime) (he : a i = t) :
    q (a (i-1)) (a (i-2)) = t :=
  (Nat.prime_dvd_prime_iff_eq (action hi).1 ht).mp (he ▸ (action hi).2.1)

theorem before {P s : ℕ} (hp : Nat.Prime P) (hs : 3 ≤ s) (he : a s = P) :
    (∀ i, 1 ≤ i → i < s → a i ≤ P^2 ∧ ∀ r : ℕ, r.Prime → r ∣ a i → r ≤ P) ∧
    ∀ i, 1 ≤ i → i+1 < s → ¬ P ∣ a i := by
  let n := s-3
  have hm : P ∉ terms n := by
    intro h
    obtain ⟨i,hi,hb,hx⟩ := index_of_mem h
    have e := inj_a hi (by omega : 1 ≤ s) (hx.trans he.symm)
    unfold n at hb
    omega
  obtain ⟨h1,h2⟩ := missing_bound P hp n hm
  have hmem (i : ℕ) (hi : 1 ≤ i) (hb : i < s) : a i ∈ terms n :=
    occurs_iff.mpr ⟨i,hi,by unfold n; omega,rfl⟩
  refine ⟨fun i hi hb => h1 _ (hmem i hi hb),fun i hi hb => ?_⟩
  apply h2
  apply List.mem_dropLast_of_mem_of_ne_getLastD (hmem i hi (by omega))
  rw [(last_terms n).1]
  intro heq
  have := inj_a hi (by omega : 1 ≤ n+2) heq
  unfold n at this
  omega

theorem low_if_absent {x y P : ℕ} (hx : 0 < x) (hy : 0 < y) (hb : 1024 ≤ P)
    (hs : x ≤ P^2) (h1 : ¬ P ∣ x) (h2 : ¬ P ∣ y)
    (h3 : ∀ r : ℕ, r.Prime → r ∣ x → r ≤ P)
    (h4 : ∀ r : ℕ, r.Prime → r ∣ y → r ≤ P) : q x y < P := by
  classical
  unfold q
  split_ifs with h
  · obtain ⟨hr,hd⟩ := (show ({r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬r ∣ y)}).Nonempty from
      h).csSup_mem (sym_finite hx hy)
    by_cases hy' : sSup {r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬r ∣ y)} ∣ y
    · exact lt_of_le_of_ne (h4 _ hr hy') (fun h => h2 (h ▸ hy'))
    · have hdx := hd.mpr hy'
      exact lt_of_le_of_ne (h3 _ hr hdx) (fun e => h1 (e ▸ hdx))
  · obtain ⟨r,hr,hl,hn⟩ := missing_small_factor hb hx hs
    have hny : ¬r ∣ y := fun hd => h ⟨r,hr,iff_of_false hn (not_not.mpr hd)⟩
    exact (Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬r ∣ x ∧ ¬r ∣ y}) ⟨hr,hn,hny⟩).trans_lt hl

theorem high_pos {p s : ℕ} (h : 5 ≤ p) (hs : 1 ≤ s) (he : a s = p) (hp : p.Prime) :
    4 ≤ s := by
  obtain ⟨i,hi,_,hi3⟩ := prime_by_square Nat.prime_three
  have hsi := prime_order hi hs (hi3.symm ▸ Nat.prime_three) (he.symm ▸ hp) (by omega)
  have h2 : a 2 = 2 := by rw [read_at (n := 0) (by omega) (by omega)]; rfl
  have hii := prime_order (i:=2) (by decide) hi (h2.symm ▸ Nat.prime_two)
    (hi3.symm ▸ Nat.prime_three) (by omega)
  omega

/-- Each sufficiently large prime enters as dP, P with a smaller prime d.
No earlier term has P as a factor. -/
theorem enter {P s : ℕ} (hp : P.Prime) (hb : 1024 ≤ P) (hs : 1 ≤ s) (he : a s = P) :
    ∃ d : ℕ, d.Prime ∧ d < P ∧ a (s-1) = P*d ∧
      q (a (s-2)) (a (s-3)) = d ∧ P ≤ s := by
  have h4 := high_pos (by omega) hs he hp
  obtain ⟨h1,h2⟩ := before hp (by omega) he
  have hx := h1 (s-1) (by omega) (by omega)
  have hy := h1 (s-2) (by omega) (by omega)
  have hz := h1 (s-3) (by omega) (by omega)
  have hd : P ∣ a (s-1) := by
    by_contra h
    have hh := low_if_absent (pos_a (i:=s-1) (by omega)) (pos_a (i:=s-2) (by omega)) hb hx.1
      h (h2 _ (by omega) (by omega)) hx.2 hy.2
    exact hh.ne (other_driver (by omega) hp he)
  let d := q (a (s-2)) (a (s-3))
  have hstep := action (i:=s-1) (by omega)
  rw [show s-1-1 = s-2 by omega,show s-1-2 = s-3 by omega] at hstep
  have hdp : d.Prime := hstep.1
  have hlt : d < P := low_if_absent (pos_a (by omega)) (pos_a (by omega)) hb hy.1
    (h2 _ (by omega) (by omega)) (h2 _ (by omega) (by omega)) hy.2 hz.2
  have hprod := ((Nat.coprime_primes hp hdp).mpr hlt.ne').mul_dvd_of_dvd_of_dvd hd hstep.2.1
  have hev : a (s-1) = P*d := by
    refine le_antisymm (choose_fresh (by omega) (Nat.mul_pos hp.pos hdp.pos) ?_ ?_)
      (Nat.le_of_dvd (pos_a (by omega)) hprod)
    · rw [show s-1-1 = s-2 by omega,show s-1-2 = s-3 by omega]
      exact dvd_mul_left _ _
    · intro j hj hj' ha
      exact h2 j hj (by omega) (ha.symm ▸ dvd_mul_right _ _)
  refine ⟨d,hdp,hlt,hev,rfl,?_⟩
  have hsub : (Finset.Icc 1 P).image (· * d) ⊆ (terms (s-3)).toFinset := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk1,hkP⟩ := Finset.mem_Icc.mp hk
    rw [List.mem_toFinset,occurs_iff]
    rcases hkP.eq_or_lt with rfl|h
    · exact ⟨s-1,by omega,by omega,hev⟩
    obtain ⟨j,hj,hjs,haj⟩ := hstep.2.2 (k*d) (Nat.mul_pos hk1 hdp.pos) (dvd_mul_left _ _)
      (by rw [hev];exact Nat.mul_lt_mul_of_pos_right h hdp.pos)
    exact ⟨j,hj,by omega,haj⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hdp.pos h),
    Nat.card_Icc,Nat.add_sub_cancel,List.toFinset_card_of_nodup (data_ok _).2,len] at hc
  omega

theorem initial_driver {P d : ℕ} (hp : P.Prime) (hd : d.Prime) (hlt : d < P) :
    q P (P*d) = d := by
  have hn : ¬d ∣ P := fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hd hp).mp h)
  have hd1 : d ∣ P*d := dvd_mul_left _ _
  let S := {r : ℕ | r.Prime ∧ (r ∣ P ↔ ¬ r ∣ P*d)}
  have hdin : d ∈ S := ⟨hd,iff_of_false hn (not_not.mpr hd1)⟩
  rw [q,if_pos (show ∃ r, r.Prime ∧ (r ∣ P ↔ ¬ r ∣ P*d) from ⟨d,hdin⟩)]
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨d,hdin⟩) ?_)
    (le_csSup (sym_finite hp.pos (Nat.mul_pos hp.pos hd.pos)).bddAbove hdin)
  rintro r ⟨hr,hs⟩
  have hnp : ¬r ∣ P := fun h => hs.mp h (dvd_mul_of_dvd_left h _)
  have hdp : r ∣ P*d := Classical.byContradiction fun h => hnp (hs.mpr h)
  exact Nat.le_of_dvd hd.pos ((hr.dvd_mul.mp hdp).resolve_left hnp)

/-- Apart from P, each odd prime factor of either coefficient is a candidate.
If the supports coincide, both coefficients are even and the fallback is 3. -/
lemma pair_choice {P u v : ℕ} (hP : P.Prime) (h5 : 5 ≤ P)
    (h0 : 2 ≤ u) (hlt : u < v) (hgap : v ≤ u+2) (he : 2 ∣ u ∨ 2 ∣ v) :
    let r := q (P*v) (P*u)
    r.Prime ∧ ((r ≠ P ∧ (r ∣ v ↔ ¬r ∣ u)) ∨ (r = 3 ∧ 2 ∣ u)) ∧
    (∀ t : ℕ, t.Prime → 2 < t → t ≠ P → (t ∣ u ∨ t ∣ v) → t ≤ r) := by
  classical
  intro r
  have hx : 0 < P*v := Nat.mul_pos hP.pos (by omega)
  have hy : 0 < P*u := Nat.mul_pos hP.pos (by omega)
  have hr : r.Prime := q_prime hx hy
  have drop {t : ℕ} (ht : t.Prime) (hne : t ≠ P) (a : ℕ) : t ∣ P*a ↔ t ∣ a := by
    rw [ht.dvd_mul, Nat.prime_dvd_prime_iff_eq ht hP, or_iff_right hne]
  have excl {t : ℕ} (ht : t.Prime) (h2 : 2 < t) (hne : t ≠ P) (h : t ∣ u ∨ t ∣ v) :
      t ∣ P*v ↔ ¬ t ∣ P*u := by
    rw [drop ht hne, drop ht hne]
    refine ⟨fun hv hu => ?_,fun hn => h.resolve_left hn⟩
    have := Nat.le_of_dvd (show 0 < v-u by omega) (Nat.dvd_sub hv hu)
    omega
  refine ⟨hr,?_,?_⟩
  · unfold r
    rw [q]
    split_ifs with h
    · left
      have hm := (show ({t : ℕ | t.Prime ∧ (t ∣ P*v ↔ ¬t ∣ P*u)}).Nonempty from h).csSup_mem
        (sym_finite hx hy)
      obtain ⟨ht,hxor⟩ := hm
      have hn : sSup {t : ℕ | t.Prime ∧ (t ∣ P*v ↔ ¬t ∣ P*u)} ≠ P := by
        intro eq
        rw [eq] at hxor
        exact hxor.mp (dvd_mul_right P v) (dvd_mul_right P u)
      exact ⟨hn, by simpa only [drop ht hn] using hxor⟩
    · right
      have h3 : ¬3 ∣ u ∧ ¬3 ∣ v := by
        rw [← not_or]
        exact fun hd => h ⟨3,Nat.prime_three,excl Nat.prime_three (by decide) (by omega) hd⟩
      have h2u : 2 ∣ u := by
        by_contra hn
        apply h
        refine ⟨2,Nat.prime_two,?_⟩
        rw [drop Nat.prime_two (by omega),drop Nat.prime_two (by omega)]
        exact iff_of_true (he.resolve_left hn) hn
      let S := {t : ℕ | t.Prime ∧ ¬t ∣ P*v ∧ ¬t ∣ P*u}
      have h3m : 3 ∈ S := ⟨Nat.prime_three,
        fun hd => h3.2 ((drop Nat.prime_three (by omega) _).mp hd),
        fun hd => h3.1 ((drop Nat.prime_three (by omega) _).mp hd)⟩
      have hsm : sInf S ∈ S := Nat.sInf_mem ⟨3,h3m⟩
      have hmin : sInf S ≤ 3 := Nat.sInf_le h3m
      have hlo := hsm.1.two_le
      have hn : sInf S ≠ 2 := fun e => hsm.2.2 (e.symm ▸ dvd_mul_of_dvd_right h2u P)
      exact ⟨show sInf S = 3 by omega,h2u⟩
  · intro t ht h2 hne h
    have hd := excl ht h2 hne h
    unfold r
    rw [q, if_pos (show ∃ k : ℕ, k.Prime ∧ (k ∣ P*v ↔ ¬k ∣ P*u) from ⟨t,ht,hd⟩)]
    exact le_csSup (sym_finite hx hy).bddAbove (show t ∈
      {k : ℕ | k.Prime ∧ (k ∣ P*v ↔ ¬k ∣ P*u)} from ⟨ht,hd⟩)

theorem pair_driver {P d j u v : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) (hd : d.Prime) (hdp : d < P)
    (hu : u = if 2*j+2 < d then 2*j+2 else 2*j+3)
    (hv : v = if 2*j+3 < d then 2*j+3 else 2*j+4) (hv2 : v < 2*P)
    (hb : ∀ t : ℕ, t.Prime → (t ∣ u ∨ t ∣ v) → t ≤ P) :
    let r := q (P*v) (P*u)
    r.Prime ∧ r < P ∧ r ≤ v ∧ (r = 2 ↔ u = P ∧ ∃ e : ℕ, v = 2^e) ∧
      (∀ t : ℕ, t.Prime → 2 < t → t < P → (u=t ∨ v=t) → r=t) := by
  intro r
  have hpodd := hP.eq_two_or_odd
  have hgeom : 2 ≤ u ∧ u < v ∧ v ≤ u+2 ∧ (2 ∣ u ∨ 2 ∣ v) ∧ v ≠ P ∧
      (¬2 ∣ u → v = u+1) := by
    have := hd.two_le
    split_ifs at hu hv <;> omega
  obtain ⟨h0,hlt,hgap,he,hvp,hstep⟩ := hgeom
  have hpick : r.Prime ∧ ((r ≠ P ∧ (r ∣ v ↔ ¬r ∣ u)) ∨ (r = 3 ∧ 2 ∣ u)) ∧
      (∀ t : ℕ, t.Prime → 2 < t → t ≠ P → (t ∣ u ∨ t ∣ v) → t ≤ r) :=
    pair_choice hP h5 h0 hlt hgap he
  obtain ⟨hr,hcase,hbound⟩ := hpick
  have hrv : r < P ∧ r ≤ v := by
    rcases hcase with ⟨hn,hx⟩|⟨h3,_⟩
    · have hdv := or_iff_not_imp_left.mpr hx.mpr
      refine ⟨lt_of_le_of_ne (hb r hr hdv) hn,?_⟩
      rcases hdv with h|h
      · exact (Nat.le_of_dvd (by omega : 0 < u) h).trans hlt.le
      · exact Nat.le_of_dvd (by omega) h
    · omega
  refine ⟨hr,hrv.1,hrv.2,⟨?_,?_⟩,?_⟩
  · intro h2
    have hxor : 2 ∣ v ↔ ¬2 ∣ u := by
      rcases hcase with ⟨_,h⟩|⟨h,_⟩
      · rwa [h2] at h
      · omega
    have hp (t : ℕ) (ht : t.Prime) (hdv : t ∣ u ∨ t ∣ v) : t = 2 ∨ t = P := by
      have := ht.two_le
      by_cases hn : t = P
      · exact Or.inr hn
      by_contra! h
      have := hbound t ht (by omega) hn hdv
      omega
    have hvp2 (t : ℕ) (ht : t.Prime) (hdv : t ∣ v) : t = 2 := by
      rcases hp t ht (.inr hdv) with h|h
      · exact h
      · rw [h] at hdv
        exact False.elim (hvp (Nat.eq_of_dvd_of_lt_two_mul (by omega) hdv hv2))
    obtain ⟨t,ht,htv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    have h2v : 2 ∣ v := (hvp2 t ht htv) ▸ htv
    obtain ⟨l,hl,hlu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
    have hlP := (hp l hl (.inl hlu)).resolve_left (fun h => hxor.mp h2v (h ▸ hlu))
    rw [hlP] at hlu
    refine ⟨Nat.eq_of_dvd_of_lt_two_mul (by omega) hlu (by omega),v.factorization 2,?_⟩
    have hs : v.primeFactors = {2} := by
      ext k
      rw [Finset.mem_singleton]
      exact ⟨fun h => hvp2 k (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h),
        fun h => h.symm ▸ Nat.prime_two.mem_primeFactors h2v (by omega)⟩
    simpa [hs] using Nat.prod_primeFactors_pow_factorization (by omega : v ≠ 0)
  · rintro ⟨huP,e,hve⟩
    rcases hcase with ⟨hn,hx⟩|⟨_,h⟩
    · have hdv := hx.mpr (by rw [huP,Nat.prime_dvd_prime_iff_eq hr hP]; exact hn)
      rw [hve] at hdv
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hdv)
    · omega
  · intro t ht h2 hp htuv
    have hdv : t ∣ u ∨ t ∣ v := by
      rcases htuv with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    have htlo := hbound t ht h2 hp.ne hdv
    have := ht.eq_two_or_odd
    have := hr.eq_two_or_odd
    omega

theorem until_next {P Q t : ℕ} (hQ : Q.Prime) (ht : 3 ≤ t) (het : a t = Q)
    (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P) {i : ℕ} (hi : 1 ≤ i) (hle : i+1 < t)
    {z : ℕ} (hz : z.Prime) (hd : z ∣ a i) : z ≤ P := by
  have hu := ((before hQ ht het).1 i hi (by omega)).2 z hz hd
  apply hg z hz
  exact lt_of_le_of_ne hu (fun he => (before hQ ht het).2 i hi hle (he ▸ hd))

theorem q_swap {x y : ℕ} : q x y = q y x := by
  have H (p : ℕ) : (p ∣ x ↔ ¬ p ∣ y) ↔ (p ∣ y ↔ ¬ p ∣ x) := by tauto
  rw [q,q]
  split_ifs with h1 h2
  · congr 1
    ext z
    simp only [Set.mem_ofPred,H]
  · obtain ⟨z,hz,he⟩ := h1
    exact (h2 ⟨z,hz,(H z).mp he⟩).elim
  · rename_i hpos
    obtain ⟨z,hz,he⟩ := hpos
    exact (h1 ⟨z,hz,(H z).mpr he⟩).elim
  · congr 1
    ext z
    simp only [Set.mem_ofPred]
    tauto

/-- A lower choice already has rP in its history. The candidate rQ
gives a strict upper bound below 2rP, ruling out another multiple of P. -/
theorem low_avoids {P Q t n r : ℕ} (hp : P.Prime) (hQ : Q.Prime)
    (hlt : Q < 2*P) (ht : 3 ≤ t) (het : a t = Q) (hn : 3 ≤ n) (hnb : n < t)
    (hqr : q (a (n-1)) (a (n-2)) = r) (hrp : r < P)
    (hold : ∃ l, 1 ≤ l ∧ l < n ∧ a l = P*r) : ¬P ∣ a n := by
  intro hd
  have hs := action hn
  rw [hqr] at hs
  obtain ⟨hr,hrd,_⟩ := hs
  have hle : a n ≤ Q*r := by
    refine choose_fresh hn (Nat.mul_pos hQ.pos hr.pos) (by rw [hqr];exact dvd_mul_left _ _) ?_
    intro j hj hjn he
    apply (before hQ ht het).2 j hj (by omega)
    rw [he];exact dvd_mul_right _ _
  have hmul := ((Nat.coprime_primes hp hr).mpr hrp.ne').mul_dvd_of_dvd_of_dvd hd hrd
  have hle' : a n < 2*(P*r) := by
    rw [←mul_assoc]
    exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right hlt hr.pos)
  obtain ⟨j,hj,hjn,he⟩ := hold
  have e := Nat.eq_of_dvd_of_lt_two_mul (pos_a (i:=n) (by omega)).ne' hmul hle'
  exact hjn.ne (inj_a hj (by omega : 1 ≤ n) (he.trans e.symm))

/-- Under a P selection, the least missing coefficient is taken next. -/
theorem fill_one {P d n b : ℕ} (hp : P.Prime) (hn : 3 ≤ n)
    (hdriver : q (a (n-1)) (a (n-2)) = P)
    (hb : 1 ≤ b)
    (hu : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P*i) ↔
      i=d ∨ i < (if b < d then b else b+1))) :
    let v := if b < d then b else b+1
    a n = P*v ∧ ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n+1 ∧ a l = P*i) ↔
      i=d ∨ i < (if b+1 < d then b+1 else b+2)) := by
  intro v
  have hv : v ≠ d ∧ 0 < v := by unfold v;split <;> omega
  have he : a n = P*v := by
    have HH := action hn
    rw [hdriver] at HH
    obtain ⟨i,hni⟩ := HH.2.1
    refine le_antisymm (choose_fresh hn (Nat.mul_pos hp.pos hv.2) (by rw [hdriver];exact dvd_mul_right _ _) ?_) ?_
    · intro j hj hj' hej
      have H : v=d ∨ v<v := (hu v hv.2).mp ⟨j,hj,hj',hej⟩
      omega
    · have hi : 0 < i := by
        have hpos := pos_a (show 1 ≤ n by omega)
        exact Nat.pos_of_ne_zero fun e => by simp [hni,e] at hpos
      rw [hni]
      apply Nat.mul_le_mul_left
      by_contra! hv'
      obtain ⟨j,hj,hjn,hje⟩ := (hu i hi).mpr (.inr hv')
      exact hjn.ne (inj_a hj (by omega : 1 ≤ n) (hje.trans hni.symm))
  refine ⟨he,fun i hi => ?_⟩
  have hh : (∃ l, 1 ≤ l ∧ l < n+1 ∧ a l = P*i) ↔
      (∃ l, 1 ≤ l ∧ l < n ∧ a l = P*i) ∨ i=v := by
    constructor
    · rintro ⟨l,hl,hln,heq⟩
      by_cases h : l=n
      · subst l
        exact .inr (Nat.eq_of_mul_eq_mul_left hp.pos (heq.symm.trans he))
      · exact .inl ⟨l,hl,by omega,heq⟩
    rintro (⟨l,hl,hln,heq⟩|rfl)
    · exact ⟨l,hl,by omega,heq⟩
    · exact ⟨n,by omega,by omega,he⟩
  rw [hh,hu i hi]
  unfold v
  split_ifs <;> omega

/-- A lower term followed by two P selections. The two coefficients
are consecutive in the list of positive integers with d deleted. -/
theorem fill_pair {P Q t n b d : ℕ} (hp : P.Prime) (hQ : Q.Prime)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (ht : 3 ≤ t) (het : a t = Q) (hn : 3 ≤ n) (hnb : n+2 < t)
    (hb : 1 ≤ b) (hprev : P ∣ a (n-1))
    (hlow : q (a (n-1)) (a (n-2)) < P)
    (hold : ∃ l, 1 ≤ l ∧ l < n ∧ a l = P*q (a (n-1)) (a (n-2)))
    (hu : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P*i) ↔
      i=d ∨ i < (if b < d then b else b+1))) :
    let u := if b < d then b else b+1
    let v := if b+1 < d then b+1 else b+2
    q (a n) (a (n-1)) = P ∧ q (a (n+1)) (a n) = P ∧
    a (n+1) = P*u ∧ a (n+2) = P*v ∧
    ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n+3 ∧ a l = P*i) ↔
      i=d ∨ i < (if b+2 < d then b+2 else b+3)) := by
  intro u v
  have hf := low_avoids hp hQ hlt ht het hn (by omega : n < t) rfl hlow hold
  have hbd := fun (i : ℕ) (hi : 1 ≤ i) (hi' : i+1 < t) =>
    @until_next P Q t hQ ht het hg i hi hi'
  have hq1 : q (a n) (a (n-1)) = P := by
    rw [q_swap]
    refine selector_eq hp (pos_a (by omega)) (pos_a (by omega)) ?_ hprev hf
    intro r hr hd
    exact hd.elim (hbd _ (by omega : 1 ≤ n-1) (by omega) hr)
      (hbd _ (by omega : 1 ≤ n) (by omega) hr)
  have hq1' : q (a (n+1-1)) (a (n+1-2)) = P := by
    rw [show n+1-1=n by omega,show n+1-2=n-1 by omega];exact hq1
  have hu' : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n+1 ∧ a l = P*i) ↔
      i=d ∨ i < (if b < d then b else b+1)) := by
    intro i hi
    rw [←hu i hi]
    constructor
    · rintro ⟨l,hl,hln,he⟩
      have hne : l ≠ n := by intro h;subst l;exact hf ⟨i,he⟩
      exact ⟨l,hl,by omega,he⟩
    rintro ⟨l,hl,hln,he⟩
    exact ⟨l,hl,by omega,he⟩
  obtain ⟨ha1,hnxt⟩ := fill_one hp (by omega : 3 ≤ n+1) hq1' hb hu'
  have hq2 : q (a (n+1)) (a n) = P := by
    refine selector_eq hp (pos_a (by omega)) (pos_a (by omega)) ?_ ⟨u,ha1⟩ hf
    intro r hr hd
    exact hd.elim (hbd _ (by omega : 1 ≤ n+1) (by omega) hr)
      (hbd _ (by omega : 1 ≤ n) (by omega) hr)
  have hq2' : q (a (n+2-1)) (a (n+2-2)) = P := by
    rw [show n+2-1=n+1 by omega,show n+2-2=n by omega];exact hq2
  obtain ⟨ha2,hnxt'⟩ := fill_one hp (by omega : 3 ≤ n+2) hq2' (by omega : 1 ≤ b+1) hnxt
  exact ⟨hq1,hq2,ha1,ha2,hnxt'⟩

/-- At a completed pair, even the second coefficient is below Q. -/
theorem upper_coeff {P Q n t v d m : ℕ} (hQ : Q.Prime) (ht : 3 ≤ t) (het : a t = Q)
    (hn : n < t) (hvm : v < m)
    (hu : ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P*i) ↔ i=d ∨ i < m)) :
    v < Q := by
  by_contra! h
  obtain ⟨l,hl,hln,he⟩ := (hu Q hQ.pos).mpr (.inr (h.trans_lt hvm))
  apply (before hQ ht het).2 l hl (by omega)
  rw [he];exact dvd_mul_left _ _

/- At index s+3j+1 a smaller prime controls the move. At this moment
the P-coefficients in the history are d and the initial segment of the
positive integers up to, but excluding, the next unskipped coefficient. -/
set_option maxHeartbeats 1000000 in
theorem phase {P Q s t d : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hd : d.Prime) (hdp : d < P) (he0 : a (s-1) = P*d)
    (j : ℕ) (hj : s+3*j+1 < t) :
    let n := s+3*j+1
    let r := q (a (n-1)) (a (n-2))
    P ∣ a (n-1) ∧ r < P ∧ (∃ l, 1 ≤ l ∧ l < n ∧ a l = P*r) ∧
    ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n ∧ a l = P*i) ↔
      i=d ∨ i < (if 2*j+2 < d then 2*j+2 else 2*j+3)) := by
  induction j with
  | zero =>
    have ha := (before hp (by omega) he).2
    have he1 : q (a (s+3*0+1-1)) (a (s+3*0+1-2)) = d := by
      rw [show s+3*0+1-1=s by omega,show s+3*0+1-2=s-1 by omega,
        he,he0,initial_driver hp hd hdp]
    dsimp only
    rw [he1,show s+3*0+1-1=s by omega,he]
    refine ⟨dvd_refl _,hdp,⟨s-1,by omega,by omega,he0⟩,fun i hi => ?_⟩
    have hd2 := hd.two_le
    constructor
    · rintro ⟨l,hl,hlb,hal⟩
      have he' : l=s-1 ∨ l=s := by
        have hnl : ¬ l+1 < s := fun h => ha l hl h ⟨i,hal⟩
        omega
      rcases he' with rfl' | rfl'
      · rw [rfl',he0] at hal
        exact .inl (Nat.eq_of_mul_eq_mul_left hp.pos hal.symm)
      · rw [rfl',he] at hal
        have hi1 := Nat.eq_of_mul_eq_mul_left hp.pos (hal.symm.trans (mul_one P).symm)
        right
        split <;> omega
    · rintro (rfl|hi')
      · exact ⟨s-1,by omega,by omega,he0⟩
      have hh : i=1 ∨ i=d := by split at hi' <;> omega
      rcases hh with h|h
      · exact ⟨s,by omega,by omega,by rw [he,h,mul_one]⟩
      · exact ⟨s-1,by omega,by omega,by rw [h,he0]⟩
  | succ j ih =>
    let n := s+3*j+1
    let u := if 2*j+2 < d then 2*j+2 else 2*j+3
    let v := if 2*j+3 < d then 2*j+3 else 2*j+4
    let m := if 2*j+4 < d then 2*j+4 else 2*j+5
    have hn : 3 ≤ n := by unfold n;omega
    have hh : s+3*(j+1)+1=n+3 := by unfold n;omega
    have hn3 : n+3 < t := by omega
    obtain ⟨hprev,hlow,hold,hpool⟩ := ih (by omega)
    obtain ⟨_,_,ha1,ha2,hpool'⟩ :=
      fill_pair hp hQ hlt hg ht het hn (by omega) (by omega : 1 ≤ 2*j+2) hprev hlow hold hpool
    change a (n+1) = P*u at ha1
    change a (n+2) = P*v at ha2
    change ∀ i : ℕ, 1 ≤ i → ((∃ l, 1 ≤ l ∧ l < n+3 ∧ a l = P*i) ↔ i=d ∨ i < m) at hpool'
    have hvm : v < m := by unfold v m;split_ifs <;> omega
    have hvQ := upper_coeff hQ ht het hn3 hvm hpool'
    have hbd : ∀ z : ℕ, z.Prime → (z ∣ u ∨ z ∣ v) → z ≤ P := by
      intro z hz hdv
      rcases hdv with h|h
      · apply until_next hQ ht het hg (by omega : 1 ≤ n+1) (by omega) hz
        rw [ha1]; exact dvd_mul_of_dvd_right h _
      · apply until_next hQ ht het hg (by omega : 1 ≤ n+2) (by omega) hz
        rw [ha2]; exact dvd_mul_of_dvd_right h _
    obtain ⟨hr,hrp,hrv,_,_⟩ := pair_driver (j := j) hp (by omega) hd hdp rfl rfl
      (hvQ.trans hlt) hbd
    dsimp only
    rw [hh,show n+3-1 = n+2 by omega,show n+3-2 = n+1 by omega,ha2,ha1]
    refine ⟨dvd_mul_right _ _,hrp,(hpool' _ hr.pos).mpr (.inr (hrv.trans_lt hvm)),?_⟩
    rw [show 2*(j+1)+2 = 2*j+4 by omega,show 2*(j+1)+3 = 2*j+5 by omega]
    exact hpool'

theorem after_pair {P Q s t d : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hd : d.Prime) (hdp : d < P) (he0 : a (s-1) = P*d)
    (j : ℕ) (hj : s+3*j+4 < t) :
    let n := s+3*j+1
    let u := if 2*j+2 < d then 2*j+2 else 2*j+3
    let v := if 2*j+3 < d then 2*j+3 else 2*j+4
    let r := q (a (n+2)) (a (n+1))
    a (n+1) = P*u ∧ a (n+2) = P*v ∧
    (r = 2 ↔ u = P ∧ ∃ e : ℕ, v = 2^e) ∧
    (∀ z : ℕ, z.Prime → 2 < z → z < P → (u=z ∨ v=z) → r=z) := by
  intro n u v r
  have hn : 3 ≤ n := by unfold n;omega
  have hn3 : n+3<t := hj
  obtain ⟨hprev,hlow,hold,hpool⟩ := phase hp hQ hb hlt hg hs he ht het hd hdp he0 j (by omega)
  obtain ⟨_,_,ha1,ha2,hpool'⟩ :=
    fill_pair hp hQ hlt hg ht het hn (by omega) (by omega : 1 ≤ 2*j+2) hprev hlow hold hpool
  change a (n+1) = P*u at ha1
  change a (n+2) = P*v at ha2
  have hvm : v < (if 2*j+4 < d then 2*j+4 else 2*j+5) := by unfold v;split_ifs <;> omega
  have hvQ := upper_coeff hQ ht het hn3 hvm hpool'
  have hbd : ∀ z : ℕ, z.Prime → (z ∣ u ∨ z ∣ v) → z ≤ P := by
    intro z hz hdv
    rcases hdv with h|h
    · apply until_next hQ ht het hg (by omega : 1 ≤ n+1) (by omega) hz
      rw [ha1]; exact dvd_mul_of_dvd_right h _
    · apply until_next hQ ht het hg (by omega : 1 ≤ n+2) (by omega) hz
      rw [ha2]; exact dvd_mul_of_dvd_right h _
  have hq := pair_driver (j := j) hp (by omega) hd hdp rfl rfl (hvQ.trans hlt) hbd
  refine ⟨ha1,ha2,?_⟩
  unfold r
  rw [ha2,ha1]
  exact hq.2.2.2

theorem odd_turn {P Q s t d r : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hd : d.Prime) (hdp : d < P) (he0 : a (s-1) = P*d)
    (hr : r.Prime) (hr2 : 2 < r) (hrP : r < P) (hlen : s+3*r+4<t) :
    ∃ n, s < n ∧ n < t ∧ q (a (n-1)) (a (n-2)) = r := by
  by_cases hdr : d = r
  · refine ⟨s+1,by omega,by omega,?_⟩
    rw [show s+1-1=s by omega,show s+1-2=s-1 by omega,he,he0,initial_driver hp hd hdp,hdr]
  let j := (r-3)/2
  have heq : 2*j+3 = r := by
    have := hr.eq_two_or_odd
    unfold j
    omega
  have hj : s+3*j+4<t := by omega
  have h := (after_pair hp hQ hb hlt hg hs he ht het hd hdp he0 j hj).2.2.2 r hr hr2 hrP
  refine ⟨s+3*j+4,by omega,hj,?_⟩
  rw [show s+3*j+4-1 = s+3*j+1+2 by omega,show s+3*j+4-2 = s+3*j+1+1 by omega]
  apply h
  split_ifs <;> omega

theorem next_prime_info (n : ℕ) :
    let P := Nat.nth Nat.Prime n
    let Q := Nat.nth Nat.Prime (n+1)
    P < Q ∧ Q < 2*P ∧ ∀ z, Nat.Prime z → z < Q → z ≤ P := by
  intro P Q
  have hp : P.Prime := Nat.prime_nth_prime n
  have hQ : Q.Prime := Nat.prime_nth_prime (n+1)
  have hPQ : P < Q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
  have hg : ∀ z, Nat.Prime z → z < Q → z ≤ P := fun _ hz h => Nat.le_nth_of_lt_nth_succ h hz
  obtain ⟨z,hz,hpz,hz2⟩ := Nat.exists_prime_lt_and_le_two_mul P hp.ne_zero
  have hle : Q ≤ z := le_of_not_gt (fun h => hpz.not_ge (hg _ hz h))
  refine ⟨hPQ,lt_of_le_of_ne (hle.trans hz2) ?_,hg⟩
  intro he
  have hd : 2 ∣ Q := he.symm ▸ dvd_mul_right _ _
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hQ).mp hd
  have := hp.two_le
  omega

theorem prime_positions :
    ∃ I : ℕ → ℕ, (∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) ∧
        StrictMono I ∧ ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n := by
  choose I h1 h2 h3 using fun n => prime_by_square (Nat.prime_nth_prime n)
  refine ⟨I,fun n => ⟨h1 n,h3 n⟩,?_,?_⟩
  · intro n m hnm
    apply prime_order (h1 n) (h1 m)
    · rw [h3];exact Nat.prime_nth_prime _
    · rw [h3];exact Nat.prime_nth_prime _
    · rw [h3,h3];exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hnm
  intro n hn
  obtain ⟨d,_,_,_,_,h⟩ := enter (Nat.prime_nth_prime n)
    (by have := Nat.add_two_le_nth_prime n;omega) (h1 n) (h3 n)
  exact h

theorem gaps {I : ℕ → ℕ}
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n) (B L : ℕ) :
    ∃ n, B ≤ n ∧ I n + L < I (n+1) := by
  by_contra! h
  let M := B+1024
  let C := I M + Nat.nth Nat.Prime M + L
  have hL : L ≤ C := by unfold C;omega
  have hbig (n : ℕ) (hn : M ≤ n) : I n ≤ C*(n+1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact (show I M ≤ C by unfold C;omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    | succ n hn ih =>
      have hB : B ≤ n := by unfold M at hn;omega
      exact (h n hB).trans (by rw [Nat.mul_succ C (n+1)];omega)
  obtain ⟨n,hn⟩ := prime_index_superlinear C
  apply hn.not_ge
  rcases le_total n M with hnm|hmn
  · exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hnm).trans
      ((show Nat.nth Nat.Prime M ≤ C by unfold C;omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact (hl n (by unfold M at hmn;omega)).trans (hbig n hmn)

open Filter

theorem odd_driver {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (B : ℕ) :
    ∃ n, B < n ∧ 3 ≤ n ∧ q (a (n-1)) (a (n-2)) = r := by
  obtain ⟨I,hI,hmono,hlarge⟩ := prime_positions
  obtain ⟨k,hk,hgap⟩ := gaps hlarge (1024+r+B) (3*r+4)
  obtain ⟨hpq,hlt,hg⟩ := next_prime_info k
  have ht := hlarge k (by omega)
  have hb := Nat.add_two_le_nth_prime k
  have hst := hmono (Nat.lt_succ_self k)
  obtain ⟨d,hd,hdp,he0,_,_⟩ := enter (Nat.prime_nth_prime k)
    (by omega) (hI k).1 (hI k).2
  obtain ⟨n,hn,_,hq⟩ := odd_turn (Nat.prime_nth_prime k) (Nat.prime_nth_prime (k+1))
    (by omega) hlt hg (by omega : 4 ≤ I k) (hI k).2 (by omega : 3 ≤ I (k+1))
    (hI (k+1)).2 hd hdp he0 hr hr2 (by omega) (by omega)
  exact ⟨n,by omega,by omega,hq⟩

theorem escapes (m : ℕ) : ∃ B, ∀ i : ℕ, B < i → m < a i := by
  have h : Function.Injective (fun i : ℕ => a (i+1)) := by
    intro i j he
    exact Nat.add_right_cancel (inj_a (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) he)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h.nat_tendsto_atTop.eventually (eventually_gt_atTop m))
  refine ⟨B,fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ j => exact hB j (by omega)

theorem covers {r m : ℕ} (hm : 1 ≤ m) (hrm : r ∣ m)
    (hf : ∀ B : ℕ, ∃ n, B < n ∧ 3 ≤ n ∧ q (a (n-1)) (a (n-2)) = r) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨B,hB⟩ := escapes m
  obtain ⟨n,hn,hn3,hq⟩ := hf B
  obtain ⟨i,hi,_,he⟩ := (action hn3).2.2 m hm (by rw [hq];exact hrm) (hB n hn)
  exact ⟨i,hi,he⟩

/-- Every positive number having an odd prime factor occurs. -/
theorem covers_odd_factor {r m : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hm : 1 ≤ m) (hrm : r ∣ m) :
    ∃ i, 1 ≤ i ∧ a i = m :=
  covers hm hrm (odd_driver hr hr2)

theorem odd_factor {m : ℕ} (hm : 1 ≤ m) (hne : ¬∃ k : ℕ, m = 2^k) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r ∣ m := by
  by_contra! h
  have hn : m ≠ 0 := by omega
  have hneq : m ≠ 1 := fun he => hne ⟨0,by rw [he,pow_zero]⟩
  have h2 : ∀ r : ℕ, r.Prime → r ∣ m → r=2 := by
    intro r hr hd
    have := hr.two_le
    have he := (show ¬2 < r from fun ht => h r hr ht hd)
    omega
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hneq
  have hd2 : 2 ∣ m := h2 r hr hd ▸ hd
  have hs : m.primeFactors = {2} := by
    ext k
    rw [Finset.mem_singleton]
    exact ⟨fun hk => h2 k (Nat.prime_of_mem_primeFactors hk) (Nat.dvd_of_mem_primeFactors hk),
      fun hk => hk.symm ▸ Nat.prime_two.mem_primeFactors hd2 hn⟩
  apply hne
  refine ⟨m.factorization 2,?_⟩
  simpa [hs] using Nat.prod_primeFactors_pow_factorization hn

/-- In particular this proves the non-power-of-two range claim of the
earlier reduction, even without the compositeness restriction. -/
theorem nonpowers (m : ℕ) (hm : 1 ≤ m) (hne : ¬∃ k : ℕ, m = 2^k) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨r,hr,hr2,hd⟩ := odd_factor hm hne
  exact covers_odd_factor hr hr2 hm hd

/-- Within a sufficiently long Mersenne phase the pair with coefficients
P and P+1 forces the next driver to be two. -/
theorem long_mersenne {P Q s t e : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 1 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hM : P+1 = 2^e) (hlen : 2*s+3*P ≤ 2*t) :
    ∃ i, s < i ∧ i < t ∧ q (a (i-1)) (a (i-2)) = 2 ∧
      a (i-2) = P^2 ∧ a (i-1) = P*(P+1) := by
  obtain ⟨d,hd,hdp,he0,_,_⟩ := enter hp hb hs he
  let j := (P-3)/2
  have hj : 2*j+3 = P := by
    have := hp.eq_two_or_odd
    unfold j
    omega
  have hl : s+3*j+4 < t := by omega
  obtain ⟨ha1,ha2,heq,_⟩ :=
    after_pair hp hQ hb hlt hg (by have := high_pos (by omega) hs he hp;omega)
      he ht het hd hdp he0 j hl
  have hu : (if 2*j+2 < d then 2*j+2 else 2*j+3) = P := by split <;> omega
  have hv : (if 2*j+3 < d then 2*j+3 else 2*j+4) = P+1 := by split <;> omega
  have htwo := heq.mpr ⟨hu,e,hv.trans hM⟩
  refine ⟨s+3*j+4,by omega,hl,htwo,?_,?_⟩
  · rw [hu] at ha1
    rw [sq]; exact ha1
  · rw [hv] at ha2
    exact ha2

/-- Every choice different from P before Q is on a lower turn. -/
theorem lower_turn {P Q s t i d k : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs4 : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hd : d.Prime) (hdp : d < P) (he0 : a (s-1) = P*d)
    (hit : i < t) (hq : q (a (i-1)) (a (i-2)) ≠ P)
    (hlo : s+3*k+1 ≤ i) (hhi : i ≤ s+3*k+1+2) : i = s+3*k+1 := by
  let n := s+3*k+1
  have hpos : s < n ∧ n ≤ i ∧ i ≤ n+2 := ⟨by unfold n;omega,hlo,hhi⟩
  have hnt : n < t := by omega
  have hn : 3 ≤ n := by omega
  by_contra hne
  obtain ⟨hprev,hlow,hold,hpool⟩ := phase hp hQ hb hlt hg hs4 he ht het hd hdp he0 k hnt
  have hiP : q (a (i-1)) (a (i-2)) = P := by
    rcases (by omega : i = n+1 ∨ i = n+2) with h|h
    · have hf := low_avoids hp hQ hlt ht het hn hnt rfl hlow hold
      rw [h,show n+1-1=n by omega,show n+1-2=n-1 by omega,q_swap]
      refine selector_eq hp (pos_a (by omega)) (pos_a (by omega)) ?_ hprev hf
      intro z hz hdv
      rcases hdv with hz1 | hz2
      · exact until_next hQ ht het hg (by omega) (by omega) hz hz1
      · exact until_next hQ ht het hg (by omega) (by omega) hz hz2
    · have ht2 : n+2 < t := by omega
      have hx := fill_pair hp hQ hlt hg ht het hn ht2 (by omega : 1 ≤ 2*k+2)
        hprev hlow hold hpool
      rw [h,show n+2-1=n+1 by omega,show n+2-2=n by omega]
      exact hx.2.1
  exact hq hiP

/- A choice of two inside the phase is either inherited from its entry
two positions earlier, or it is the Mersenne event at a prescribed index. -/
set_option maxHeartbeats 1000000 in
theorem two_in_phase {P Q s t i : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 1 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hsi : s < i) (hit : i < t) (h2 : q (a (i-1)) (a (i-2)) = 2) :
    (i=s+1 ∧ q (a (i-2-1)) (a (i-2-2)) = 2 ∧ a (i-2) = P*2) ∨
      ((∃ e : ℕ, P+1 = 2^e) ∧ 2*s+3*P ≤ 2*t ∧ 2*i+1=2*s+3*P) := by
  obtain ⟨d,hd,hdp,he0,hentry,_⟩ := enter hp hb hs he
  have hs4 := high_pos (by omega) hs he hp
  let k := (i-s-1)/3
  let n := s+3*k+1
  have hpos : s < n ∧ n ≤ i ∧ i ≤ n+2 := by unfold n k;omega
  have hie : i = n := lower_turn hp hQ hb hlt hg hs4 he ht het hd hdp he0
    hit (by omega) hpos.2.1 hpos.2.2
  by_cases hk : k=0
  · have h : i=s+1 := by unfold n at hie;omega
    rw [show i-1=s by omega,show i-2=s-1 by omega,he,he0,initial_driver hp hd hdp] at h2
    rw [h2] at hentry he0
    left
    rw [show i-2=s-1 by omega,show s-1-1=s-2 by omega,show s-1-2=s-3 by omega]
    exact ⟨h,hentry,he0⟩
  let j := k-1
  have hi : i=s+3*j+4 := by unfold n at hie;unfold j;omega
  have heq := (after_pair hp hQ hb hlt hg hs4 he ht het hd hdp he0 j (by omega)).2.2.1
  rw [show i-1=s+3*j+1+2 by omega,show i-2=s+3*j+1+1 by omega] at h2
  obtain ⟨hu,e,hv⟩ := heq.mp h2
  have h3 : 2*j+3=P := by split at hu <;> omega
  right
  refine ⟨⟨e,?_⟩,by omega,by omega⟩
  split at hv <;> omega

theorem power_driver {i k : ℕ} (hi : 3 ≤ i) (he : a i = 2^k) :
    q (a (i-1)) (a (i-2)) = 2 := by
  obtain ⟨hr,hd,_⟩ := action hi
  rw [he] at hd
  exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)

theorem two_composite {i : ℕ} (hi : 3 ≤ i) (h : q (a (i-1)) (a (i-2)) = 2) :
    ¬(a i).Prime := by
  intro hp
  have he := other_driver hi hp rfl
  have h2 : a 2 = 2 := by rw [read_at (n := 0) (by omega) (by omega)]; rfl
  have := inj_a (i:=2) (j:=i) (by decide) (by omega) (h2.trans (h.symm.trans he))
  omega

theorem in_gap {I : ℕ → ℕ} (hm : StrictMono I) {b i : ℕ} (h : I b < i) :
    ∃ k : ℕ, b ≤ k ∧ I k < i ∧ i ≤ I (k+1) := by
  have he : ∃ n, i ≤ I n := ⟨i,hm.id_le _⟩
  have hle := Nat.find_spec he
  have hb : b < Nat.find he := (hm.lt_iff_lt).mp (h.trans_le hle)
  let k := Nat.find he - 1
  refine ⟨k,by unfold k;omega,?_,?_⟩
  · exact lt_of_not_ge (Nat.find_min he (by unfold k;omega))
  · rw [show k+1 = Nat.find he by unfold k;omega]
    exact hle

/-- A driver-two event either comes from an earlier such event whose
output was not a power, or is the unique exceptional index of a long
Mersenne phase. This includes a possible chain of entries by two. -/
theorem two_origin {I : ℕ → ℕ}
    (hI : ∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) (hm : StrictMono I)
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n)
    {b i : ℕ} (hb : 1024 ≤ b) (hi : I b < i) (h2 : q (a (i-1)) (a (i-2)) = 2) :
    (3 ≤ i-2 ∧ q (a (i-2-1)) (a (i-2-2)) = 2 ∧ ∀ k : ℕ, a (i-2) ≠ 2^k) ∨
      ∃ k e : ℕ, b ≤ k ∧ I k < i ∧ i < I (k+1) ∧
        Nat.nth Nat.Prime k + 1 = 2^e ∧
        2 * I k + 3 * Nat.nth Nat.Prime k ≤ 2 * I (k+1) ∧
        2*i+1 = 2 * I k + 3 * Nat.nth Nat.Prime k := by
  obtain ⟨k,hk,hki,hik⟩ := in_gap hm hi
  have hp := Nat.prime_nth_prime k
  have hQ := Nat.prime_nth_prime (k+1)
  have hpB : 1024 ≤ Nat.nth Nat.Prime k := by have := Nat.add_two_le_nth_prime k;omega
  have hks := hl k (by omega)
  have hne : i < I (k+1) := lt_of_le_of_ne hik fun h => by
    apply two_composite (by omega) h2
    rw [h,(hI _).2];exact hQ
  obtain ⟨_,hg,hgap⟩ := next_prime_info k
  rcases two_in_phase hp hQ hpB hg hgap (hI k).1 (hI k).2 (by omega : 3 ≤ I (k+1))
      (hI (k+1)).2 hki hne h2 with ⟨_,hq,he⟩ | ⟨⟨e,he⟩,hn,hi'⟩
  · left
    refine ⟨by omega,hq,fun j hj => ?_⟩
    have hd : Nat.nth Nat.Prime k ∣ 2^j :=
      (he.symm.trans hj) ▸ dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    omega
  · exact .inr ⟨k,e,hk,hki,hne,he,hn,hi'⟩

/-- If after a point all choices of 2 were inherited, then two terms
in that tail of the same index parity cannot both be powers of 2. -/
theorem two_chain {B i : ℕ}
    (h : ∀ j : ℕ, B < j → q (a (j-1)) (a (j-2)) = 2 →
      3 ≤ j-2 ∧ q (a (j-2-1)) (a (j-2-2)) = 2 ∧ ∀ k : ℕ, a (j-2) ≠ 2^k)
    (hi : B < i) {e : ℕ} (he : a i = 2^e) (j : ℕ) (hj : i < j)
    (hpar : i%2 = j%2) (hq : q (a (j-1)) (a (j-2)) = 2) : False := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨_,hq',hn⟩ := h j (by omega) hq
    by_cases hx : j-2=i
    · exact hn e (hx.symm ▸ he)
    exact ih (j-2) (by omega) (by omega) (by omega) hq'

theorem arbitrarily_late_two_powers
    (hall : ∀ k : ℕ, ∃ i, 1 ≤ i ∧ a i = 2^k) (B : ℕ) :
    ∃ i k : ℕ, B < i ∧ 3 ≤ i ∧ a i = 2^k := by
  let M := (Finset.Icc 1 (B+3)).sup a
  obtain ⟨i,hi,he⟩ := hall M
  have hl : B+3 < i := by
    by_contra! h
    have hle : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨hi,h⟩)
    rw [he] at hle
    exact Nat.lt_two_pow_self.not_ge hle
  exact ⟨i,M,by omega,by omega,he⟩

theorem two_obstruction {I : ℕ → ℕ}
    (hI : ∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) (hm : StrictMono I)
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n)
    (hall : ∀ k : ℕ, ∃ i, 1 ≤ i ∧ a i = 2^k) (b : ℕ) (hb : 1024 ≤ b) :
    ∃ k e : ℕ, b ≤ k ∧ Nat.nth Nat.Prime k + 1 = 2^e ∧
        2 * I k + 3 * Nat.nth Nat.Prime k ≤ 2 * I (k+1) := by
  by_contra he
  have h (j : ℕ) (hj : I b < j) (hq : q (a (j-1)) (a (j-2)) = 2) :
      3 ≤ j-2 ∧ q (a (j-2-1)) (a (j-2-2)) = 2 ∧ ∀ k : ℕ, a (j-2) ≠ 2^k := by
    refine (two_origin hI hm hl hb hj hq).resolve_right ?_
    rintro ⟨k,e,hk,_,_,hh,hg,_⟩
    exact he ⟨k,e,hk,hh,hg⟩
  obtain ⟨x,ex,hx,_,hex⟩ := arbitrarily_late_two_powers hall (I b)
  obtain ⟨y,ey,hy,hy3,hey⟩ := arbitrarily_late_two_powers hall x
  obtain ⟨z,ez,hz,hz3,hez⟩ := arbitrarily_late_two_powers hall y
  have hxy : x%2 ≠ y%2 := fun h' => two_chain h hx hex y hy h' (power_driver hy3 hey)
  have hxz : x%2 ≠ z%2 := fun h' => two_chain h hx hex z (by omega) h' (power_driver hz3 hez)
  exact two_chain h (hx.trans hy) hey z hz (by omega) (power_driver hz3 hez)

/-- The exact condition for all powers of two to occur, in terms of
the spacing of prime singletons. The prime index is zero-based. -/
theorem powers_iff :
    (∀ j : ℕ, ∃ i, 1 ≤ i ∧ a i = 2^j) ↔
    ∀ B : ℕ, ∃ k s t e : ℕ, B ≤ k ∧ 1 ≤ s ∧ 1 ≤ t ∧
      a s = Nat.nth Nat.Prime k ∧ a t = Nat.nth Nat.Prime (k+1) ∧
      Nat.nth Nat.Prime k + 1 = 2^e ∧ 2*s + 3*Nat.nth Nat.Prime k ≤ 2*t := by
  constructor
  · intro hall B
    obtain ⟨I,hI,hm,hl⟩ := prime_positions
    obtain ⟨k,e,hk,he,hg⟩ := two_obstruction hI hm hl hall (B+1024) (by omega)
    exact ⟨k,I k,I (k+1),e,by omega,(hI k).1,(hI _).1,(hI k).2,(hI _).2,he,hg⟩
  intro h j
  cases j with
  | zero => exact ⟨1,by decide,by simp [a,terms]⟩
  | succ j =>
    apply covers (r:=2) (Nat.succ_le_of_lt (by positivity)) (dvd_pow_self _ (Nat.succ_ne_zero j))
    intro B
    obtain ⟨k,s,t,e,hk,hs,_,he,het,hM,hlen⟩ := h (B+1024)
    have := Nat.add_two_le_nth_prime k
    have hp := Nat.prime_nth_prime k
    obtain ⟨d,_,_,_,_,hle⟩ := enter hp (by omega) hs he
    obtain ⟨_,hlt,hg⟩ := next_prime_info k
    obtain ⟨i,hi,_,hq,_⟩ := long_mersenne hp (Nat.prime_nth_prime (k+1))
      (by omega) hlt hg hs he (by omega) het hM hlen
    exact ⟨i,by omega,by omega,hq⟩

theorem bij_iff_powers :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔ (∀ j : ℕ, ∃ i, 1 ≤ i ∧ a i = 2^j) := by
  constructor
  · intro h j
    exact h.surjOn (show 1 ≤ (2:ℕ)^j by apply Nat.succ_le_of_lt; positivity)
  intro h
  refine ⟨?_, fun _ hi _ hj he => inj_a hi hj he, ?_⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ a i
    exact pos_a hi
  intro m hm
  by_cases hpow : ∃ k : ℕ, m = 2^k
  · obtain ⟨k,rfl⟩ := hpow
    exact h k
  exact nonpowers m hm hpow

/-- A permutation of the positive integers here would in particular
give infinitely many Mersenne primes. -/
theorem unbounded_mersenne (h : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) (B : ℕ) :
    ∃ P e : ℕ, B ≤ P ∧ P.Prime ∧ P+1 = 2^e := by
  obtain ⟨k,_,_,e,hk,_,_,_,_,hM,_⟩ := powers_iff.mp (bij_iff_powers.mp h) B
  exact ⟨Nat.nth Nat.Prime k,e, by have := Nat.add_two_le_nth_prime k;omega,
    Nat.prime_nth_prime k,hM⟩

open Finset

open scoped Classical in
theorem sparse_powers_at {I : ℕ → ℕ}
    (hI : ∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) (hm : StrictMono I)
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n)
    (N X : ℕ) (hX : ∀ k, 1024 ≤ k → I k < N → Nat.nth Nat.Prime k ≤ X) :
    ((Icc 1 N).filter fun i => ∃ e : ℕ, a i = 2^e).card ≤
      I 1024 + 2 + Nat.primeCounting (Nat.log 2 (X+1)) := by
  let B := I 1024
  let A := (Icc 1 N).filter fun i => ∃ e : ℕ, a i = 2^e
  let S := (Ioc B N).filter fun i => q (a (i-1)) (a (i-2)) = 2
  let P := Nat.primesLE (Nat.log 2 (X+1))
  let event := fun e => (2 * I (Nat.primeCounting' (mersenne e)) + 3 * mersenne e) / 2
  have hB : 1024 ≤ B := hm.id_le _
  have hA : A.card ≤ B + (S ∩ A).card := by
    have hs : A ⊆ Icc 1 B ∪ (S ∩ A) := by
      intro i hi
      obtain ⟨h, e, he⟩ := mem_filter.mp hi
      obtain ⟨hi1, hiN⟩ := mem_Icc.mp h
      rcases le_or_gt i B with h|h
      · exact mem_union_left _ (mem_Icc.mpr ⟨hi1,h⟩)
      exact mem_union_right _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hiN⟩,power_driver (by omega) he⟩,hi⟩)
    simpa using (card_le_card hs).trans (card_union_le ..)
  have hs : S ⊆ (S \ A).image (· + 2) ∪ {B+1,B+2} ∪ P.image event := by
    intro i hi
    obtain ⟨h,hq⟩ := mem_filter.mp hi
    obtain ⟨hBi,hiN⟩ := mem_Ioc.mp h
    by_cases hnear : i ≤ B+2
    · exact mem_union_left _ (mem_union_right _ (by simp only [mem_insert,mem_singleton]; omega))
    rcases two_origin hI hm hl le_rfl hBi hq with ⟨_,hq',hn⟩|⟨k,e,hk,hki,_,he,_,ht⟩
    · apply mem_union_left
      apply mem_union_left
      refine mem_image.mpr ⟨i-2,mem_sdiff.mpr ⟨?_,?_⟩,by omega⟩
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hq'⟩
      · intro h
        obtain ⟨e,he⟩ := (mem_filter.mp h).2
        exact hn e he
    · have hme : mersenne e = Nat.nth Nat.Prime k := by rw [mersenne,←he,Nat.add_sub_cancel]
      have hep : Nat.Prime e := Nat.Prime.of_mersenne (hme.symm ▸ Nat.prime_nth_prime k)
      have hx := hX k hk (hki.trans_le hiN)
      have hel := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^e ≤ X+1 by omega)
      refine mem_union_right _ (mem_image.mpr ⟨e,Nat.mem_primesLE.mpr ⟨hel,hep⟩,?_⟩)
      unfold event
      rw [hme,Nat.primeCounting'_nth_eq,←ht]
      omega
  have hS : S.card ≤ (S \ A).card + 2 + P.card := by
    refine (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add card_image_le ?_)) card_image_le))
    simp
  have hP : P.card = Nat.primeCounting (Nat.log 2 (X+1)) := Nat.primesLE_card_eq_primeCounting _
  change A.card ≤ B + 2 + _
  have := card_sdiff_add_card_inter S A
  omega

open scoped Classical in
theorem sparse_powers {I : ℕ → ℕ}
    (hI : ∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) (hm : StrictMono I)
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n) (N : ℕ) :
    ((Icc 1 N).filter fun i => ∃ e : ℕ, a i = 2^e).card ≤
      I 1024 + 2 + Nat.primeCounting (Nat.log 2 (N+1)) :=
  sparse_powers_at hI hm hl N N (fun k hk h => (hl k hk).trans h.le)

open scoped Classical in
theorem sparse_powers_prime {I : ℕ → ℕ}
    (hI : ∀ n, 1 ≤ I n ∧ a (I n) = Nat.nth Nat.Prime n) (hm : StrictMono I)
    (hl : ∀ n, 1024 ≤ n → Nat.nth Nat.Prime n ≤ I n) (k : ℕ) :
    ((Icc 1 (I k)).filter fun i => ∃ e : ℕ, a i = 2^e).card ≤
      I 1024 + 2 + Nat.primeCounting (Nat.log 2 (Nat.nth Nat.Prime k + 1)) :=
  sparse_powers_at hI hm hl (I k) (Nat.nth Nat.Prime k) (fun _ _ h =>
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (hm.lt_iff_lt.mp h)).le)

theorem no_large_two : ∃ K : ℕ, ∀ k s i : ℕ, K ≤ k → 1 ≤ s → a s = Nat.nth Nat.Prime k →
    3 ≤ i → i ≤ s → q (a (i-1)) (a (i-2)) = 2 → a i < Nat.nth Nat.Prime k := by
  classical
  obtain ⟨I,hI,hm,hl⟩ := prime_positions
  let B := 2 * (I 1024 + Nat.primeCounting 2 + 4)
  refine ⟨2^B,?_⟩
  intro k s i hk hs he hi his hq
  obtain rfl := inj_a hs (hI k).1 (he.trans (hI k).2.symm)
  let P := Nat.nth Nat.Prime k
  let L := Nat.log 2 (P+1)
  have hP : k+2 ≤ P := Nat.add_two_le_nth_prime k
  have hB : B ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hπ := Nat.primeCounting_add_le (a:=2) (k:=2) (by decide) le_rfl (L-2)
  rw [show 2+(L-2) = L by unfold B at hB; omega, Nat.totient_two, one_mul] at hπ
  change a i < P
  by_contra! h
  have hc : (Ico 1 L).card ≤ ((Icc 1 (I k)).filter fun j => ∃ e : ℕ, a j = 2^e).card := by
    apply card_le_card_of_surjOn (fun j => Nat.log 2 (a j))
    intro e he'
    obtain ⟨he1,heL⟩ := mem_Ico.mp he'
    have hpow : 2^e < P+1 :=
      (Nat.pow_lt_pow_right Nat.one_lt_two heL).trans_le (Nat.pow_log_le_self _ (Nat.succ_ne_zero P))
    have ho : ∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = 2^e := by
      rcases (show 2^e ≤ a i by omega).eq_or_lt with heq|hlt
      · exact ⟨i,by omega,le_rfl,heq.symm⟩
      obtain ⟨j,hj,hji,hj'⟩ := (action hi).2.2 _ (by positivity)
        (by rw [hq]; exact dvd_pow_self _ (by omega)) hlt
      exact ⟨j,hj,hji.le,hj'⟩
    obtain ⟨j,hj,hji,hj'⟩ := ho
    exact ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hji.trans his⟩,e,hj'⟩,
      (congrArg (Nat.log 2) hj').trans (Nat.log_pow Nat.one_lt_two _)⟩
  have hu : (Ico 1 L).card ≤ I 1024 + 2 + Nat.primeCounting L :=
    hc.trans (sparse_powers_prime hI hm hl k)
  rw [Nat.card_Ico] at hu
  unfold B at hB
  omega

theorem after_three {P u : ℕ} (hp : P.Prime) (hP : 1024 ≤ P) (hu : 5 ≤ u)
    (huo : u % 2 = 1) (hv : u+1 < P) : q (P*(u+1)) (P*u) ≠ 3 := by
  intro he
  have h := (pair_choice (u:=u) (v:=u+1) hp (by omega) (by omega)
    (by omega) (by omega) (by omega)).2.2
  have odd (t : ℕ) (ht : t.Prime) (ho : t ≠ 2) (hd : t ∣ u ∨ t ∣ u+1) : t = 3 := by
    have hlt : t < P := by
      rcases hd with h1|h1
      · exact (Nat.le_of_dvd (by omega : 0 < u) h1).trans_lt (by omega)
      · exact (Nat.le_of_dvd (by omega : 0 < u+1) h1).trans_lt hv
    have ht2 := ht.two_le
    have ht3 := h t ht (by omega) hlt.ne hd
    rw [he] at ht3
    omega
  have only (t : ℕ) (ht : t.Prime) (hd : t ∣ u) : t = 3 :=
    odd t ht (by rintro rfl; omega) (.inl hd)
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have h3 : 3 ∣ u := (only t ht hd) ▸ hd
  have hs : u.primeFactors = {3} := by
    ext r
    rw [Finset.mem_singleton]
    exact ⟨fun hr => only r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr),
      fun h => h.symm ▸ Nat.prime_three.mem_primeFactors h3 (by omega)⟩
  have hpow : u = 3^u.factorization 3 := by
    simpa [hs] using Nat.prod_primeFactors_pow_factorization (by omega : u ≠ 0)
  have residue (n : ℕ) : 3^n % 8 = 1 ∨ 3^n % 8 = 3 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 := by rw [hpow]; exact residue _
  obtain ⟨k,hk,hodd,hdiv⟩ : ∃ k : ℕ, 1 < k ∧ k % 2 = 1 ∧ k ∣ u+1 := by
    rcases hu8 with h8|h8
    · exact ⟨(u+1)/2,by omega,by omega,2,by omega⟩
    · exact ⟨(u+1)/4,by omega,by omega,4,by omega⟩
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hrv := hrk.trans hdiv
  have hr3 := odd r hr hr2 (.inr hrv)
  rw [hr3] at hrv
  omega

/-- An exit through P times the next prime forces a long phase.
At the last lower move of a short phase, neither P² nor P(P+1)
can have occurred. Both must appear before PQ. -/
theorem exit_big {P Q s t d : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hpQ : P < Q) (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (hd : d.Prime) (hdp : d < P) (he0 : a (s-1) = P*d) (hst : s+1 < t)
    (hx : a (t-1) = Q*P) (hq : q (a (t-2)) (a (t-3)) = P) :
    2*s+3*P ≤ 2*t := by
  by_contra! h
  have hpg : P+1 < Q := by have := hp.eq_two_or_odd;have := hQ.eq_two_or_odd;omega
  let j := (t-s-2)/3
  let n := s+3*j+1
  have hnpos : s < n ∧ n < t ∧ t ≤ n+3 ∧ 2*j+3 ≤ P := by have := hp.eq_two_or_odd;unfold n j;omega
  obtain ⟨hprev,hlow,hold,hpool⟩ := phase hp hQ hb hlt hg hs he ht het hd hdp he0 j (by omega)
  have hf := low_avoids hp hQ hlt ht het (by omega : 3 ≤ n) (by omega) rfl hlow hold
  have haction := action (by omega : 3 ≤ t-1)
  rw [show t-1-1=t-2 by omega,show t-1-2=t-3 by omega,hq,hx,mul_comm Q P] at haction
  have hforced (i : ℕ) (hlo : P ≤ i) (hhi : i < Q) : a (n+1)=P*i := by
    obtain ⟨l,hl,hln,hv⟩ := haction.2.2 (P*i) (Nat.mul_pos hp.pos (by omega))
      (dvd_mul_right _ _) (Nat.mul_lt_mul_of_pos_left hhi hp.pos)
    have h : n < l := by
      by_contra! hle
      rcases hle.eq_or_lt with he' | hl'
      · exact hf ⟨i,he' ▸ hv⟩
      have hh := (hpool i (by omega)).mp ⟨l,hl,hl',hv⟩
      split_ifs at hh <;> omega
    rw [show n+1=l by omega,hv]
  have := Nat.eq_of_mul_eq_mul_left hp.pos ((hforced P le_rfl hpQ).symm.trans
    (hforced (P+1) (by omega) hpg))
  omega

/- Starting with 3P, an exit through 3Q must be very early or else
the phase is already long enough. -/
set_option maxHeartbeats 1000000 in
theorem exit_three {P Q s t : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (he0 : a (s-1) = P*3) (hst : s+1 < t)
    (hq : q (a (t-2)) (a (t-3)) = 3) (hshort : 2*t < 2*s+3*P) :
    t = s+2 ∨ t = s+5 := by
  let i := t-1
  let k := (i-s-1)/3
  let n := s+3*k+1
  have hpos : s < n ∧ n ≤ i ∧ i ≤ n+2 ∧ i+1=t := by unfold n k i;omega
  have h2 : q (a (i-1)) (a (i-2)) = 3 := by
    rwa [show i-1=t-2 by omega,show i-2=t-3 by omega]
  have hie : i = n := lower_turn hp hQ hb hlt hg hs he ht het Nat.prime_three
    (by omega) he0 (by omega) (by omega) hpos.2.1 hpos.2.2.1
  by_cases hk : k ≤ 1
  · unfold n at hie;omega
  let j := k-1
  have hi : i=s+3*j+4 := by unfold n at hie;unfold j;omega
  have hj : 1 ≤ j := by unfold j;omega
  obtain ⟨h1,h2',_⟩ := after_pair hp hQ hb hlt hg hs he ht het
    Nat.prime_three (by omega) he0 j (by omega)
  rw [show i-1=s+3*j+1+2 by omega,show i-2=s+3*j+1+1 by omega,h2',h1,
    if_neg (show ¬ 2*j+3<3 by omega),if_neg (show ¬ 2*j+2<3 by omega)] at h2
  exact (after_three (u:=2*j+3) hp hb (by omega) (by omega) (by have := hp.eq_two_or_odd;omega) h2).elim

/-- For sufficiently large Mersenne primes P, the value 3(P+1)
cannot appear by the position of P. Its only possible drivers are 2
and 3. The former gives a small value, and the latter would require
an earlier 3P. -/
theorem first_hole {P s e : ℕ} (hp : P.Prime) (hb : 1024 ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (hM : P+1=2^e)
    (hsmall : ∀ i, 3 ≤ i → i ≤ s → q (a (i-1)) (a (i-2)) = 2 → a i < P) :
    ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*(P+1) := by
  intro i hi his ha
  have his' : i < s := lt_of_le_of_ne his (by intro h;rw [h,he] at ha;omega)
  have hi3 : 3 ≤ i := by
    by_contra! h
    interval_cases i <;> norm_num [a,terms] at ha <;> omega
  obtain ⟨hr,hd,hl⟩ := action hi3
  rw [ha,hM] at hd
  rcases hr.dvd_mul.mp hd with h3 | h2
  · have hq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3
    obtain ⟨j,hj,hji,haj⟩ := hl (3*P) (by omega) (by rw [hq];exact dvd_mul_right _ _) (by omega)
    apply (before hp (by omega) he).2 j hj (by omega)
    rw [haj];exact dvd_mul_left _ _
  have hq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)
  have := hsmall i hi3 his hq
  omega

/-- If two multiples of three are missing strictly between 3P and 3Q,
the first two lower moves cannot introduce Q via 3. -/
theorem two_holes {P Q s t m : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (he0 : a (s-1) = P*3) (hst : s+1 < t)
    (hx : a (t-1) = Q*3) (hq : q (a (t-2)) (a (t-3)) = 3)
    (hlo : P+1 < m) (hhi : m < Q)
    (hf : ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*(P+1))
    (hf' : ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*m) :
    2*s+3*P ≤ 2*t := by
  by_contra! h
  have ht' := exit_three hp hQ hb hlt hg hs he ht het he0 hst hq h
  have haction := action (by omega : 3 ≤ t-1)
  rw [show t-1-1=t-2 by omega,show t-1-2=t-3 by omega,hq,hx,mul_comm Q 3] at haction
  have first (z : ℕ) (hz : P < z) (hz' : z < Q)
      (hzf : ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*z) : a (s+1)=3*z := by
    obtain ⟨i,hi,hi',hai⟩ := haction.2.2 (3*z) (by omega) (dvd_mul_right _ _) (by omega)
    have hsi : s < i := lt_of_not_ge (fun h => hzf i hi h hai)
    by_cases heq : i=s+1
    · rwa [←heq]
    have hP : P ∣ a i := by
      have hal : i=s+3*0+1+1 ∨ i=s+3*0+1+2 := by omega
      obtain ⟨h1,h2,_⟩ := after_pair hp hQ hb hlt hg hs he ht het Nat.prime_three
        (by omega) he0 0 (by omega)
      rcases hal with h|h
      · rw [h,h1];exact dvd_mul_right _ _
      · rw [h,h2];exact dvd_mul_right _ _
    rw [hai] at hP
    rcases hp.dvd_mul.mp hP with h3|hd
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega
  have h1 := first (P+1) (by omega) (by omega) hf
  have h2 := first m (by omega) hhi hf'
  omega

theorem driver_increases {i j r : ℕ} (hi : 3 ≤ i) (hij : i < j)
    (h1 : q (a (i-1)) (a (i-2)) = r) (h2 : q (a (j-1)) (a (j-2)) = r) :
    a i < a j := by
  have hd := (action (by omega : 3 ≤ j)).2.1
  rw [h2] at hd
  have hle := choose_fresh hi (pos_a (by omega : 1 ≤ j)) (by rw [h1];exact hd)
    (fun l hl hli h => (hli.trans hij).ne (inj_a hl (by omega) h))
  exact lt_of_le_of_ne hle (fun h => hij.ne (inj_a (by omega) (by omega) h))

/-- The pair 2P and 4P has the same prime support and forces the
fallback to 3. -/
theorem pair_fallback {P : ℕ} (hp : P.Prime) (hb : 1024 ≤ P) : q (P*4) (P*2) = 3 := by
  obtain ⟨hr,h,_⟩ := pair_choice (u:=2) (v:=4) hp (by omega) le_rfl (by decide)
    le_rfl (.inl dvd_rfl)
  rcases h with ⟨_,hh⟩ | h
  · have hiff : q (P*4) (P*2) ∣ 4 ↔ q (P*4) (P*2) ∣ 2 := by
      rw [show 4=2*2 by rfl,hr.dvd_mul,or_self]
    exact (not_iff_self (hiff.symm.trans hh).symm).elim
  exact h.1

/-- If a phase starting with 3P lasts past the second lower move,
a further unused value in the interval from 3(P+1) to 3Q is necessary.
In particular, the extra gap asked for in H1 is forced on this branch. -/
theorem needs_hole {P Q s t : ℕ} (hp : P.Prime) (hQ : Q.Prime) (hb : 1024 ≤ P)
    (hlt : Q < 2*P) (hg : ∀ z : ℕ, z.Prime → z < Q → z ≤ P)
    (hs : 4 ≤ s) (he : a s = P) (ht : 3 ≤ t) (het : a t = Q)
    (he0 : a (s-1) = P*3) (hl : s+5 < t) :
    ∃ m, P+1 < m ∧ m < Q ∧ ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*m := by
  obtain ⟨d,_,_,he',hd,_⟩ := enter hp hb (by omega : 1 ≤ s) he
  have hd3 := Nat.eq_of_mul_eq_mul_left hp.pos (he'.symm.trans he0)
  have h0 : q (a (s-1-1)) (a (s-1-2)) = 3 := by
    rw [show s-1-1=s-2 by omega,show s-1-2=s-3 by omega,hd,hd3]
  have h1 : q (a (s+1-1)) (a (s+1-2)) = 3 := by
    rw [show s+1-1=s by omega,show s+1-2=s-1 by omega,he,he0]
    exact initial_driver hp Nat.prime_three (by omega)
  obtain ⟨hA,hB,_⟩ := after_pair hp hQ hb hlt hg hs he ht het Nat.prime_three
    (by omega) he0 0 (by omega)
  have h2 : q (a (s+4-1)) (a (s+4-2)) = 3 := by
    rw [show s+4-1=s+3*0+1+2 by omega,show s+4-2=s+3*0+1+1 by omega,hB,hA]
    exact pair_fallback hp hb
  have h3a := driver_increases (by omega) (by omega : s-1 < s+1) h0 h1
  have h3b := driver_increases (by omega) (by omega : s+1 < s+4) h1 h2
  have hd1 := (action (by omega : 3 ≤ s+1)).2.1
  have hd2 := (action (by omega : 3 ≤ s+4)).2.1
  rw [h1] at hd1
  rw [h2] at hd2
  obtain ⟨m,hm⟩ := hd2
  have hle : a (s+4) ≤ 3*Q := by
    have hQp := hQ.pos
    apply choose_fresh (by omega) (by omega) (by rw [h2];exact dvd_mul_right _ _)
    intro i hi hi' hai
    apply (before hQ ht het).2 i hi (by omega)
    rw [hai];exact dvd_mul_left _ _
  have hne : m ≠ Q := by
    intro h
    apply (before hQ ht het).2 (s+4) (by omega) hl
    rw [hm,h];exact dvd_mul_left _ _
  refine ⟨m,by omega,by omega,fun i hi hi' hai => ?_⟩
  have := inj_a hi (by omega : 1 ≤ s+4) (hai.trans hm.symm)
  omega

/-- There are arbitrarily large Mersenne primes P entering by 3P
such that at P a further multiple of 3 strictly between 3(P+1)
and 3Q is still unused, where Q is the next prime. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k s m e : ℕ, B ≤ k ∧ 1 ≤ s ∧ a s = Nat.nth Nat.Prime k ∧
    a (s-1) = Nat.nth Nat.Prime k * 3 ∧ Nat.nth Nat.Prime k + 1 = 2^e ∧
    Nat.nth Nat.Prime k + 1 < m ∧ m < Nat.nth Nat.Prime (k+1) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ s → a i ≠ 3*m

/-- Eventually, whenever a prime P enters via 3P, the following
prime Q enters via 3Q or PQ. This concerns all large primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k s t : ℕ, B ≤ k → 1 ≤ s → 1 ≤ t →
    a s = Nat.nth Nat.Prime k → a t = Nat.nth Nat.Prime (k+1) →
    a (s-1) = Nat.nth Nat.Prime k * 3 →
    a (t-1) = Nat.nth Nat.Prime (k+1) * 3 ∨
      a (t-1) = Nat.nth Nat.Prime (k+1) * Nat.nth Nat.Prime k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367082.main := by
  rintro h1 ⟨B,h2⟩
  refine ⟨bij_iff_powers.mpr (powers_iff.mpr ?_),fun _ _ => prime_order⟩
  obtain ⟨K,hl⟩ := no_large_two
  intro C
  obtain ⟨k,s,m,e,hk,hs,he,he0,hM,hlo,hhi,hf⟩ := h1 (C+B+K+1024)
  let P := Nat.nth Nat.Prime k
  let Q := Nat.nth Nat.Prime (k+1)
  have hp : P.Prime := Nat.prime_nth_prime _
  have hQ : Q.Prime := Nat.prime_nth_prime _
  have hb : 1024 ≤ P := by unfold P;have := Nat.add_two_le_nth_prime k;omega
  obtain ⟨hpQ,hlt,hg⟩ := next_prime_info k
  obtain ⟨t,ht,_,het⟩ := prime_by_square hQ
  refine ⟨k,s,t,e,by omega,hs,ht,he,het,hM,?_⟩
  have hs4 := high_pos (by omega) hs he hp
  have hst : s < t :=
    prime_order hs ht (by rw [he];exact hp) (by rw [het];exact hQ) (he ▸ het ▸ hpQ)
  obtain ⟨d,hd,hdQ,hd0,hqd,_⟩ := enter hQ (hb.trans hpQ.le) ht het
  have hst' : s+1 < t := by
    by_contra! h
    have hh : Q ≤ a s := by
      rw [show s=t-1 by omega,hd0]
      exact Nat.le_mul_of_pos_right _ hd.pos
    rw [he] at hh
    exact hpQ.not_ge hh
  rcases h2 k s t (by omega) hs ht he het he0 with hx|hx
  · have h3 := Nat.eq_of_mul_eq_mul_left hQ.pos (hd0.symm.trans hx)
    have hfirst := first_hole hp hb hs4 he hM (fun i => hl k s i (by omega) hs he)
    exact two_holes hp hQ hb hlt hg hs4 he (by omega) het he0 hst' hx
      (hqd.trans h3) hlo hhi hfirst hf
  · have hdP := Nat.eq_of_mul_eq_mul_left hQ.pos (hd0.symm.trans hx)
    exact exit_big hp hQ hb hpQ hlt hg hs4 he (by omega) het Nat.prime_three
      (by omega) he0 hst' hx (hqd.trans hdP)

end OMA.R_oeis_a367082_R3
