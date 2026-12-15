import OMAReductions.R_oeis_a352976_R1

/-!
# A352976 — a quantitative record bound and a semiprime criterion

Scott R. Shannon's sequence uses the maximum of the last two terms,
called the parent, to issue the least unused number sharing a prime.

For a prefix of n terms let M be its maximum and X the set of omissions in
[1,n]. Unconditionally, M−n is O(π(n)), and only o(π(n)) omissions lie in
(n,M]. The statements are Recur.top_prime and Recur.terminal_holes.

* A prime parent costs an earlier term at least twice as large as
  its output, by the unused product argument. A parent serving above
  a high threshold t is therefore composite. All smaller multiples of
  its least prime factor have been used through t.
* Write b for the ceiling twelfth root of M. Let σ be the sum of 1/r
  over primes through b with a missing multiple through M−b^11. Let
  F(L) count the used labels above M−L. Compare the last two layers
  of width L by sieving the cofactors of productive parents. An
  incidence estimate bounds the multiplicity of complete rows below
  the cutoff. Layer comparison gives σ F(L) ≤ 72 F(2L). Iteration
  from width b^10 through b^11 bounds σ by an absolute constant.
* Thus the Euler product of the prime support of the inner holes is
  bounded. Summing log x over holes by the von Mangoldt identity
  and Chebyshev gives M−n = O(M/log M), hence M−n = O(π(n)).
  Sieving against the complementary primes gives density one in
  every sufficiently long interval away from the terminal strip.
* If p divides no late parent, all large pq with q prime need a
  previous label at least (p+1)q. Count just this row of holes. By the
  record estimate and prime counting, its share of X is eventually
  bounded below by a positive constant depending on p.

H1, the remaining open estimate, asks that each fixed semiprime row
can have arbitrarily small share along its own sequence of prefixes.
H2 is fixed-scale prime counting, a consequence of the prime number
theorem. The earlier half-constant criterion still suffices by of_half.
The original obstruction, excess and records statements are retained.

See https://oeis.org/A352976, the original reduction by 7fff-zip,
notes 1194818, 1196577, 2649795, 2650819, 2651008 and the independent
crossing argument of Valdemar1703 in PR 277094. Earlier shared results
are credited at their uses below.
-/

namespace OMA.R_oeis_a352976_R1_H2_R1
open Finset OMA.S_oeis_a352976

namespace Recur
open OMA.R_oeis_a352976_R1

-- Elementary facts from the earlier work on the even case. The no-double-descent
-- argument was also discussed in desk note 1196577.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L36-L38 (via LTS Wiki)
lemma selected (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < (a (n+3)).gcd ((max (a (n+2)) (a (n+1)))) :=
  ⟨(spec_aux n (two_le_max n)).1,(spec_aux n (two_le_max n)).2.1,(spec_aux n (two_le_max n)).2.2.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L40-L43 (via LTS Wiki)
lemma candidate {n p x : ℕ} (hp : p.Prime) (hx : 0 < x) (free : x ∉ terms n)
    (hc : p ∣ (max (a (n+2)) (a (n+1)))) (hd : p ∣ x) : a (n+3) ≤ x := by
  apply (spec_aux n (two_le_max n)).2.2.2 x hx free
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hd hc))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L45-L55 (via LTS Wiki)
lemma shared (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ (max (a (n+2)) (a (n+1))) ∧ p ∣ a (n+3) ∧ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (selected n).2.2.ne'
  have hc := hd.trans (Nat.gcd_dvd_right _ _)
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hc,hv,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := (mem_terms n p).mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+3,by omega,le_rfl,le_antisymm (candidate hp hp.pos used hc dvd_rfl)
       (Nat.le_of_dvd (selected n).1 hv)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L656-L665 (via LTS Wiki)
lemma rising_same {n : ℕ} (he : (max (a (n+2)) (a (n+1))) = (max (a (n+3)) (a (n+2)))) : a (n+3) < a (n+4) := by
  have h : a (n+4) ∉ terms n := by
    intro hx
    obtain ⟨i,hi,hb,hi'⟩ := (mem_terms _ _).mp hx
    exact a_ne i (n+4) hi (by omega) hi'
  have hg := (selected (n+1)).2.2
  change 1 < (a (n+4)).gcd ((max (a (n+3)) (a (n+2)))) at hg
  rw [← he] at hg
  exact lt_of_le_of_ne ((spec_aux n (two_le_max n)).2.2.2 _ (a_pos _ (by omega)) h hg)
    (a_ne (n+3) (n+4) (by omega) (by omega))

/-- The max rule never makes two consecutive descents. This argument was
suggested in the A352976 project note by 7fff-zip. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L669-L679 (via LTS Wiki)
lemma rebound (n : ℕ) : a (n+2) < a (n+1) → a (n+2) < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_one]
  | succ n ih =>
    intro h
    change a (n+3) < a (n+2) at h
    have before : a (n+1) ≤ a (n+2) := by
      by_contra! ht
      exact h.not_gt (ih ht)
    apply rising_same
    rw [max_eq_left before,max_eq_right h.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a352976.R1.H1.R2.lean#L681-L684 (via LTS Wiki)
lemma later_fresh {i n : ℕ} (hi : n+2 < i) : a i ∉ terms n := by
  intro hx
  obtain ⟨j,hj,hb,he⟩ := (mem_terms _ _).mp hx
  exact a_ne j i hj (by omega) he

/-- A prime term can never have a smaller successor. -/
lemma prime_up {i : ℕ} (hi : 1 ≤ i) (hp : (a i).Prime) : a i < a (i+1) := by
  by_cases hl : i=1
  · subst i; rw [a_one] at hp; exact (Nat.not_prime_one hp).elim
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  by_cases drop : a (n+2) < a (n+1)
  · exact rebound n drop
  obtain ⟨p,pr,div,d,_⟩ := shared n
  rw [max_eq_left (le_of_not_gt drop)] at div
  have eq := ((Nat.dvd_prime hp).mp div).resolve_left pr.ne_one
  rw [eq] at d
  exact lt_of_le_of_ne (Nat.le_of_dvd (a_pos _ (by omega)) d)
    (a_ne _ _ (by omega) (by omega))

lemma free_prod {n t : ℕ} (pt : t.Prime) (hp : (a (n+4)).Prime)
    (tz : t ∣ a (n+3)) (hr : a (n+3) < a (n+4)) :
    t * a (n+4) ∉ terms (n+2) := by
  have zlt : a (n+3) < t * a (n+4) := hr.trans_le (Nat.le_mul_of_pos_left _ pt.pos)
  intro used
  obtain ⟨i,hi,bi,ei⟩ := (mem_terms _ _).mp used
  have lo : 2 < a i := by rw [ei]; have := hp.two_le; have := pt.two_le; nlinarith
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at lo; omega
    · rw [a_two] at lo; omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  have hv : a (n+4) < t * a (n+4) := by nlinarith [hp.pos,pt.two_le]
  have kb : k+3 ≤ n+2 := by
    by_contra! h
    rcases (show k=n ∨ k=n+1 by omega) with rfl|rfl
    · exact zlt.ne ei
    · exact hv.ne ei
  obtain ⟨r,pr,rc,rd,_⟩ := shared k
  rw [ei] at rd
  rcases pr.dvd_mul.mp rd with rt|rv
  · rw [((Nat.dvd_prime pt).mp rt).resolve_left pr.ne_one] at rc
    have h := candidate pt (a_pos (n+3) (by omega)) (later_fresh (n:=k) (i:=n+3) (by omega)) rc tz
    omega
  · rw [((Nat.dvd_prime hp).mp rv).resolve_left pr.ne_one] at rc
    have h := candidate hp hp.pos (later_fresh (n:=k) (by omega)) rc dvd_rfl
    omega

/-- Before a rising prime v the two terms u,z satisfy z < v < u.
Some prime t divides both z and u. The unused tv blocks a new record. -/
lemma rising_barrier (n : ℕ) (hp : (a (n+4)).Prime) (hr : a (n+3) < a (n+4)) :
    a (n+5) ≤ a (n+2) := by
  obtain ⟨p,pp,pc,pv,_⟩ := shared (n+1)
  change p ∣ max (a (n+3)) (a (n+2)) at pc
  have pe := ((Nat.dvd_prime hp).mp pv).resolve_left pp.ne_one
  rw [pe] at pc
  have hu := Nat.le_of_dvd (lt_of_lt_of_le (a_pos _ (by omega)) (le_max_right _ _)) pc
  have ul : a (n+4) < a (n+2) := by
    have := a_ne (n+2) (n+4) (by omega) (by omega)
    omega
  rw [max_eq_right (by omega)] at pc
  have rise : a (n+1) ≤ a (n+2) := by
    by_contra! h
    have := rebound n h
    omega
  obtain ⟨t,pt,tc,tz,_⟩ := shared n
  rw [max_eq_left rise] at tc
  have tv : t ≠ a (n+4) := ((Nat.le_of_dvd (a_pos _ (by omega)) tz).trans_lt hr).ne
  have prod := ((Nat.coprime_primes pt hp).mpr tv).mul_dvd_of_dvd_of_dvd tc pc
  have h := candidate (n:=n+2) hp (Nat.mul_pos pt.pos hp.pos) (free_prod pt hp tz hr)
    (by change a (n+4) ∣ max (a (n+4)) (a (n+3)); rw [max_eq_left hr.le]) (dvd_mul_left _ _)
  exact h.trans (Nat.le_of_dvd (a_pos _ (by omega)) prod)

/-- If the last prime at a peak generates a term, a still earlier
multiple of that prime was at least as large as the new term. -/
lemma prime_parent {n r : ℕ} (pr : r.Prime)
    (he : max (a (n+4)) (a (n+3)) = r) :
    r ∣ a (n+2) ∧ a (n+5) < a (n+2) := by
  have up : a (n+3) < a (n+4) := by
    by_contra! h
    rw [max_eq_right h] at he
    have hp : (a (n+3)).Prime := he.symm ▸ pr
    exact (prime_up (by omega) hp).not_ge h
  rw [max_eq_left up.le] at he
  have hp : (a (n+4)).Prime := he.symm ▸ pr
  have top := rising_barrier n hp up
  obtain ⟨t,pt,ht,dr,_⟩ := shared (n+1)
  change t ∣ a (n+4) at dr
  have eq : t = r := ((Nat.dvd_prime pr).mp (he ▸ dr)).resolve_left pt.ne_one
  change t ∣ max (a (n+3)) (a (n+2)) at ht
  rw [eq] at ht
  have l := Nat.le_of_dvd (two_le_max (n+1) |>.trans' (by decide : 0 < 2)) ht
  change r ≤ max (a (n+3)) (a (n+2)) at l
  rw [max_eq_right (by omega : a (n+3) ≤ a (n+2))] at ht
  exact ⟨ht, lt_of_le_of_ne top (a_ne _ _ (by omega) (by omega)).symm⟩

/-- A prime reference is especially expensive. The label two positions
before it is at least twice its immediate output. -/
lemma prime_twice (n : ℕ) (pr : (max (a (n+4)) (a (n+3))).Prime) :
    2 * a (n+5) ≤ a (n+2) := by
  have up : a (n+3) < a (n+4) := by
    by_contra! h
    rw [max_eq_right h] at pr
    exact h.not_gt (prime_up (by omega) pr)
  rw [max_eq_left up.le] at pr
  obtain ⟨dv, hi⟩ := prime_parent (n:=n) pr (max_eq_left up.le)
  have hu := Nat.le_of_dvd (a_pos (n+2) (by omega)) dv
  have rise : a (n+1) ≤ a (n+2) := by
    by_contra! h
    have := rebound n h
    omega
  obtain ⟨t,pt,tc,tz,_⟩ := shared n
  rw [max_eq_left rise] at tc
  have tv : t ≠ a (n+4) := ((Nat.le_of_dvd (a_pos _ (by omega)) tz).trans_lt up).ne
  have div := ((Nat.coprime_primes pt pr).mpr tv).mul_dvd_of_dvd_of_dvd tc dv
  have free := free_prod pt pr tz up
  have small := candidate (n:=n+2) pr (Nat.mul_pos pt.pos pr.pos) free
    (by change a (n+4) ∣ max (a (n+4)) (a (n+3)); rw [max_eq_left up.le]) (dvd_mul_left _ _)
  have proper : a (n+2) ≠ t * a (n+4) := fun eq =>
    free ((mem_terms _ _).mpr ⟨n+2,by omega,by omega,eq⟩)
  obtain ⟨k,eq⟩ := div
  have big : 2 ≤ k := by
    have pos := a_pos (n+2) (by omega)
    rcases k with _|_|k
    · simp at eq; omega
    · simp at eq; contradiction
    · omega
  exact (Nat.mul_le_mul_left 2 small).trans (by
    rw [eq,mul_comm (t*a (n+4))]
    exact Nat.mul_le_mul_right _ big)

/-- If the output exceeds X, every later reference at most X avoids
every prime of the original reference. The very next reference contains
the large output, so any later small reference must still be unused
at the earlier choice. Compare @Valdemar1703's crossing argument in
Crossing.exit_unique, PR 277094. -/
lemma crossing_later {n m X r : ℕ} (hn : X < a (n+3)) (lt : n < m)
    (pr : r.Prime) (rn : r ∣ max (a (n+2)) (a (n+1)))
    (sm : max (a (m+2)) (a (m+1)) ≤ X) :
    ¬ r ∣ max (a (m+2)) (a (m+1)) := by
  have gap : n+2 ≤ m := by
    by_contra! small
    obtain rfl : m = n+1 := by omega
    exact hn.not_ge ((le_max_left _ _).trans sm)
  have free : max (a (m+2)) (a (m+1)) ∉ terms n := by
    rcases max_choice (a (m+2)) (a (m+1)) with e|e
    · rw [e]; exact later_fresh (by omega)
    · rw [e]; exact later_fresh (by omega)
  intro div
  have pos : 0 < max (a (m+2)) (a (m+1)) := lt_of_lt_of_le (by decide) (two_le_max m)
  exact hn.not_ge ((candidate pr pos free rn div).trans sm)

/-- Each label has at most two children in the sequence. -/
lemma twice {P C : Finset ℕ} (cover : ∀ x ∈ P, ∃ v ∈ C, ∃ i : ℕ, a i=v ∧
    (a (i+1) = x ∨ a (i+2) = x)) : P.card ≤ 2*C.card := by
  classical
  let j := Function.invFun a
  have sub : P ⊆ C.image (fun v => a (j v+1)) ∪ C.image (fun v => a (j v+2)) := by
    intro x hx
    obtain ⟨v,hv,i,rfl,he⟩ := cover x hx
    have eq : j (a i) = i := Function.leftInverse_invFun a_injective i
    rcases he with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hv,by rw [eq]; exact h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

lemma floor_bound (r X : ℕ) (hr : 0 < r) :
    (X:ℝ)*(1/r) ≤ ((X/r:ℕ):ℝ)+1 := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  rw [mul_one_div,div_le_iff₀ rp]
  have h := Nat.lt_mul_div_succ X hr
  rw [mul_comm] at h
  exact_mod_cast h.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f872f4be1b04492eb6fe612a18ac9bf8f02589c/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L617-L629 (via LTS Wiki)
theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right hnb⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

lemma row_size (l u : ℕ) {r : ℕ} (hr : 0 < r) :
    (((Ioc l u).filter (fun x => r ∣ x))).card = u/r - l/r := by
  rw [Ioc_filter_dvd_eq _ _ _ hr.ne',card_image_of_injective, Nat.card_Ioc]
  exact fun _ _ eq => Nat.eq_of_mul_eq_mul_right hr eq

lemma row_low (l u : ℕ) {r : ℕ} (hr : 0 < r) :
    ((u:ℝ)-l)*(1/r) ≤ ((((Ioc l u).filter (fun x => r ∣ x))).card:ℝ)+1 := by
  rw [row_size l u hr]
  have a := floor_bound r u hr
  have b : ((l/r:ℕ):ℝ) ≤ (l:ℝ)*(1/r) := by rw [mul_one_div]; exact Nat.cast_div_le
  have c : ((u/r:ℕ):ℝ) ≤ ((u/r-l/r:ℕ):ℝ) + ((l/r:ℕ):ℝ) := by exact_mod_cast (by omega : u/r ≤ u/r-l/r+l/r)
  rw [sub_mul]
  linarith only [a,b,c]

lemma row_high (l u : ℕ) {r : ℕ} (hr : 0 < r) :
    ((((Ioc l u).filter (fun x => r ∣ x))).card:ℝ) ≤ ((Ioc l u).card:ℝ)*(1/r)+1 := by
  rw [row_size l u hr,Nat.card_Ioc]
  by_cases h : l ≤ u
  · have a := floor_bound r l hr
    have b : ((u/r:ℕ):ℝ) ≤ (u:ℝ)*(1/r) := by rw [mul_one_div]; exact Nat.cast_div_le
    rw [Nat.cast_sub (Nat.div_le_div_right h),Nat.cast_sub h,sub_mul]
    linarith only [a,b]
  · rw [Nat.sub_eq_zero_of_le (Nat.div_le_div_right (le_of_not_ge h)),Nat.cast_zero]
    positivity

lemma row_inter (l u v : ℕ) {r s : ℕ} (p : r.Prime) (q : s.Prime) (ne : r ≠ s) :
    ((((Ioc l u).filter (fun x => r ∣ x)) ∩ ((Ioc l v).filter (fun x => s ∣ x))).card:ℝ) ≤ (((Ioc l u).filter (fun x => r ∣ x))).card * ((1:ℝ)/s) + 1 := by
  have h : ((Ioc l u).filter (fun x => r ∣ x)) ∩ ((Ioc l v).filter (fun x => s ∣ x)) ⊆ (((Ioc (l/r) (u/r)).filter (fun x => s ∣ x))).image (· * r) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have ha : x ∈ (Ioc (l/r) (u/r)).image (· * r) := by
      rwa [← Ioc_filter_dvd_eq _ _ _ p.ne_zero]
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have sk : s ∣ k := (q.dvd_mul.mp (mem_filter.mp b).2).resolve_right (fun d =>
      ne (((Nat.dvd_prime p).mp d).resolve_left q.ne_one).symm)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,sk⟩,rfl⟩
  have bound := (card_le_card h).trans card_image_le
  have up := row_high (l/r) (u/r) q.pos
  rw [row_size l u p.pos]
  rw [Nat.card_Ioc] at up
  exact (Nat.cast_le.mpr bound).trans up

/-- Quadratic incidence bound for prime rows with a common starting
point but arbitrary individual endpoints. Each row must be in U. -/
lemma row_second {l : ℕ} {U R : Finset ℕ} {Y : ℕ → ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (inc : ∀ r ∈ R, ((Ioc l (Y r)).filter (fun x => r ∣ x)) ⊆ U) (z : ℝ) :
    let W := ∑ r ∈ R, ((((Ioc l (Y r)).filter (fun x => r ∣ x))).card : ℝ)
    let σ := ∑ r ∈ R, (1:ℝ)/r
    (2*z-1-σ)*W ≤ U.card*z^2 + (R.card:ℝ)^2 := by
  classical
  intro W σ
  let A (r : ℕ) := ((Ioc l (Y r)).filter (fun x => r ∣ x))
  let b (r x : ℕ) : ℝ := if x ∈ A r then 1 else 0
  let w (x : ℕ) := ∑ r ∈ R, b r x
  have total (r) (hr : r ∈ R) : ∑ x ∈ U, b r x = (A r).card := by
    have h : U.filter (· ∈ A r) = A r := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨inc r hr hx,hx⟩⟩
    simp only [b,sum_boole,h]
  have pair (r s : ℕ) (hr : r ∈ R) (hs : s ∈ R) :
      ∑ x ∈ U, b r x * b s x ≤
        (if r = s then ((A r).card : ℝ) else 0) + (A r).card * ((1:ℝ)/s) + 1 := by
    by_cases eq : r=s
    · subst s
      have idem (x) : b r x * b r x = b r x := by by_cases h : x ∈ A r <;> simp [b,h]
      simp_rw [idem]
      rw [total r hr, if_pos True.intro]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have joint (x) : b r x * b s x = if x ∈ A r ∩ A s then (1:ℝ) else 0 := by
      by_cases h : x ∈ A r <;> simp [b,h]
    have sub : U.filter (· ∈ A r ∩ A s) ⊆ A r ∩ A s := fun _ hx => (mem_filter.mp hx).2
    simp_rw [joint]
    rw [sum_boole, if_neg eq, zero_add]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (row_inter l (Y r) (Y s) (prime r hr) (prime s hs) eq)
  have w1 : ∑ x ∈ U, w x = W := by
    unfold w
    rw [sum_comm]
    exact sum_congr rfl total
  have w2 : ∑ x ∈ U, (w x)^2 ≤ W+W*σ+(R.card:ℝ)^2 := by
    have expansion : ∑ x ∈ U, (w x)^2 = ∑ r ∈ R, ∑ s ∈ R, ∑ x ∈ U, b r x*b s x := by
      dsimp only [w]
      simp_rw [sq,Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expansion]
    apply le_trans (sum_le_sum (fun r hr => sum_le_sum (fun s hs => pair r s hr hs)))
    simp_rw [sum_add_distrib]
    have diag : (∑ r ∈ R, ∑ s ∈ R, if r=s then ((A r).card : ℝ) else 0) = W :=
      sum_congr rfl (fun r hr => by simp [hr,A])
    rw [diag]
    have mix : (∑ r ∈ R, ∑ s ∈ R, ((A r).card : ℝ) * ((1:ℝ)/s)) = W*σ := by
      simp_rw [←mul_sum,←sum_mul]
      rfl
    rw [mix]
    simp only [sum_const,nsmul_eq_mul,mul_one,sq,le_refl]
  have h : ∑ x ∈ U, 2*z*w x ≤ ∑ x ∈ U, ((w x)^2+z^2) :=
    sum_le_sum fun x _ => by nlinarith only [sq_nonneg (w x - z)]
  rw [←mul_sum,w1,sum_add_distrib] at h
  simp only [sum_const,nsmul_eq_mul] at h
  linarith only [h,w2]

lemma row_totals {l : ℕ} {R : Finset ℕ} {Y : ℕ → ℕ}
    (pr : ∀ r ∈ R, Nat.Prime r) {b : ℝ}
    (long : ∀ r ∈ R, b ≤ (Y r:ℝ)-l) :
    b*(∑ r ∈ R, (1:ℝ)/r) - R.card ≤ ∑ r ∈ R, ((((Ioc l (Y r)).filter (fun x => r ∣ x))).card:ℝ) := by
  have h (r) (hr : r ∈ R) :
      b*((1:ℝ)/r) ≤ ((((Ioc l (Y r)).filter (fun x => r ∣ x))).card:ℝ)+1 :=
    (mul_le_mul_of_nonneg_right (long r hr) (by positivity)).trans
      (row_low l (Y r) (pr r hr).pos)
  apply sub_le_iff_le_add.mpr
  have sum := sum_le_sum h
  rw [←mul_sum,sum_add_distrib] at sum
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum

set_option maxHeartbeats 600000 in
/-- A union of long prime-row prefixes has bounded average multiplicity.
The lengths need not agree and may depend on the other rows. -/
lemma row_density {l : ℕ} {U R : Finset ℕ} {Y : ℕ → ℕ}
    (pr : ∀ r ∈ R, Nat.Prime r)
    (inc : ∀ r ∈ R, ((Ioc l (Y r)).filter (fun x => r ∣ x)) ⊆ U)
    (long : ∀ r ∈ R, l + 4*U.card ≤ Y r)
    (err : R.card^2 ≤ U.card) :
    (∑ r ∈ R, ((((Ioc l (Y r)).filter (fun x => r ∣ x))).card:ℝ)) ≤ 5*U.card := by
  let h := (U.card:ℝ)
  let w := ∑ r ∈ R, ((((Ioc l (Y r)).filter (fun x => r ∣ x))).card:ℝ)
  let σ := ∑ r ∈ R, (1:ℝ)/r
  have er : (R.card:ℝ)^2 ≤ h := by unfold h; exact_mod_cast err
  have small : (R.card:ℝ) ≤ h := by
    unfold h
    exact_mod_cast (show R.card ≤ U.card by nlinarith [err])
  by_cases zero : U.card = 0
  · have : R.card = 0 := by nlinarith [err]
    rw [card_eq_zero.mp this, sum_empty]; positivity
  have hp : 0 < h := by unfold h; exact_mod_cast Nat.pos_of_ne_zero zero
  have lo : 4*h*σ-R.card ≤ w := by
    apply row_totals pr
    intro r hr
    apply le_sub_iff_add_le.mpr
    unfold h
    exact_mod_cast (show 4*U.card+l ≤ Y r by rw [add_comm];exact long r hr)
  have quad (z : ℝ) : (2*z-1-σ)*w ≤ h*z^2+(R.card:ℝ)^2 :=
    row_second pr inc z
  have top : σ ≤ 2 := by
    by_contra! high
    have f : (2*σ-1-σ)*(4*h*σ-h) ≤ h*σ^2+h :=
      (mul_le_mul_of_nonneg_left ((sub_le_sub_left small _).trans lo)
        (by linarith)).trans ((quad σ).trans (add_le_add_right er _))
    have pos := mul_pos (mul_pos hp (show 0 < σ by linarith only [high])) (show 0 < 3*σ-5 by linarith only [high])
    linarith only [f,pos]
  have nnw : 0 ≤ w := by unfold w; positivity
  change w ≤ 5*h
  nlinarith only [quad 2,er,mul_le_mul_of_nonneg_right top nnw]

/-- A sieve for any interval, without any condition on its location. -/
lemma row_sieve {l u : ℕ} {E P : Finset ℕ}
    (pp : ∀ p ∈ P, Nat.Prime p) (lu : l ≤ u) (sub : E ⊆ Ioc l u)
    (avoidP : ∀ p ∈ P, ∀ x ∈ E, ¬p ∣ x) :
    (E.card:ℝ) * (∑ p ∈ P, (1:ℝ)/p) ≤ ((Ioc l u).card:ℝ) + P.card + (P.card:ℝ)^2 := by
  let U := Ioc l u \ E
  let d := ((Ioc l u).card:ℝ)
  let σ := ∑ p ∈ P, (1:ℝ)/p
  let t := (P.card:ℝ)
  let W := ∑ p ∈ P, ((((Ioc l u).filter (fun x => p ∣ x))).card:ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  change (E.card:ℝ)*σ ≤ d+t+t^2
  by_cases small : σ ≤ 1
  · have h : (E.card:ℝ) ≤ d := Nat.cast_le.mpr (card_le_card sub)
    linarith only [h,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) E.card),ht,sq_nonneg t]
  have pos : 0 < σ := by linarith only [small]
  have inc (p) (hp : p ∈ P) : ((Ioc l u).filter (fun x => p ∣ x)) ⊆ U := by
    intro x hx
    obtain ⟨mem,dv⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem,fun h => avoidP p hp x h dv⟩
  have split : (U.card:ℝ) + E.card = d := by
    unfold d U
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have lo : d*σ-t ≤ W := by
    apply row_totals (l:=l) (Y:=fun _ => u) pp
    intro p hp
    unfold d
    rw [Nat.card_Ioc,Nat.cast_sub lu]
  have hi : (2*σ-1-σ)*W ≤ U.card*σ^2+t^2 :=
    row_second (Y:=fun _ => u) pp inc σ
  apply le_of_mul_le_mul_right _ pos
  have eq := congrArg (fun z : ℝ => z*σ^2) split
  have final := (mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 2*σ-1-σ)).trans hi
  linarith only [final, eq, ht, mul_le_mul_of_nonneg_left (le_of_not_ge small) (sq_nonneg t)]

/-- Sieve on the cofactor in a single prime row. -/
lemma cofactor_sieve {l u r : ℕ} {E P : Finset ℕ}
    (pp : ∀ p ∈ P, Nat.Prime p) (hr : 0 < r) (lu : l ≤ u)
    (sub : E ⊆ ((Ioc l u).filter (fun x => r ∣ x)))
    (no : ∀ p ∈ P, ∀ x ∈ E, ¬ p ∣ x) :
    (E.card:ℝ) * (∑ p ∈ P, (1:ℝ)/p) ≤ ((((Ioc l u).filter (fun x => r ∣ x))).card:ℝ) + P.card + (P.card:ℝ)^2 := by
  let f (x : ℕ) := x/r
  have recover (x) (h : x ∈ E) : f x * r = x := Nat.div_mul_cancel (mem_filter.mp (sub h)).2
  have inj : Set.InjOn f E := by
    intro x hx y hy eq
    exact (recover x hx).symm.trans ((congrArg (· * r) eq).trans (recover y hy))
  have sub' : E.image f ⊆ Ioc (l/r) (u/r) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨range,dv⟩ := mem_filter.mp (sub hx)
    exact mem_Ioc.mpr ⟨Nat.div_lt_div_of_lt_of_dvd dv (mem_Ioc.mp range).1,
      Nat.div_le_div_right (mem_Ioc.mp range).2⟩
  have no' (p) (hp : p ∈ P) (y) (hy : y ∈ E.image f) : ¬ p ∣ y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    intro dv
    apply no p hp x hx
    rw [←recover x hx]
    exact dvd_mul_of_dvd_left dv _
  have h := row_sieve pp (Nat.div_le_div_right lu) sub' no'
  rwa [card_image_of_injOn inj,Nat.card_Ioc,←row_size _ _ hr] at h

open scoped ArithmeticFunction

/-- A finite set supported on a prescribed set of primes has bounded reciprocal
sum. We use the completely multiplicative geometric Euler product at exponent 1. -/
lemma factored_harmonic (P W : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hW : ∀ k ∈ W, k ∈ Nat.factoredNumbers P) :
    (∑ k ∈ W, (1 : ℝ) / k) ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / p) := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun k => 1 / (k : ℝ)
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hnorm : ∀ {p : ℕ}, Nat.Prime p → ‖f p‖ < 1 := by
    intro p hp
    change ‖(1 : ℝ) / p‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  let g : ↥W → Nat.factoredNumbers P := fun k => ⟨k, hW k k.property⟩
  have hg : Set.InjOn g (↑W.attach) := by
    intro a _ b _ e
    exact Subtype.ext (congrArg (fun k : Nat.factoredNumbers P => k.val) e)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) hnorm P).2
  have hfin := sum_le_hasSum (W.attach.image g)
    (fun k _ => show 0 ≤ (1 : ℝ) / (k.val : ℕ) by positivity) hs
  rw [sum_image hg, filter_true_of_mem hP] at hfin
  rw [← sum_attach, mul_sum, Real.exp_sum]
  refine hfin.trans (prod_le_prod ?_ ?_)
  · intro p hp
    exact (inv_pos.mpr (sub_pos.mpr ((le_abs_self (f p)).trans_lt
      (by simpa only [Real.norm_eq_abs] using hnorm (hP p hp))))).le
  · intro p hp
    change (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (2 * (1 / (p : ℝ)))
    have h : (1 : ℝ) / p ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hP p hp).two_le)
    have hz : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 1 / (p : ℝ))]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr h)]

/-- Each positive integer up to n is divisible by at most twelve primes above D.
Double counting those multiples bounds the reciprocal sum over the large primes. -/
lemma large_prime_mass {n D : ℕ} (hn : 2 ≤ n) (hnD : n ≤ D ^ 12)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ D < p ∧ p ≤ n) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ 24 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have row (x : ℕ) (hx : x ∈ Ioc 0 n) :
      ((S.filter (· ∣ x)).card : ℝ) ≤ 12 := by
    obtain ⟨hx0,hxn⟩ := mem_Ioc.mp hx
    have sub : S.filter (· ∣ x) ⊆ x.divisors := fun p hp =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hx0.ne'⟩
    apply le_of_mul_le_mul_right _ (Real.log_pos hn1)
    calc
      _ = ∑ _p ∈ S with _p ∣ x, Real.log n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S with p ∣ x, 12 * Λ p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨pr,gt,_⟩ := hS p (mem_filter.mp hp).1
        have hpn : (n : ℝ) ≤ (p : ℝ) ^ 12 := by
          exact_mod_cast hnD.trans (Nat.pow_le_pow_left gt.le 12)
        rw [ArithmeticFunction.vonMangoldt_apply_prime pr]
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hpn
      _ = 12 * ∑ p ∈ S with p ∣ x, Λ p := (mul_sum ..).symm
      _ ≤ 12 * ∑ d ∈ x.divisors, Λ d := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (by norm_num)
      _ ≤ 12 * Real.log n := by
        rw [ArithmeticFunction.vonMangoldt_sum]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log
          (by exact_mod_cast hx0) (by exact_mod_cast hxn)) (by norm_num)
  have grid : (∑ p ∈ S, ((n / p : ℕ) : ℝ)) ≤ n * 12 := by
    calc
      _ = ∑ p ∈ S, ∑ x ∈ Ioc 0 n, if p ∣ x then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]
      _ = ∑ x ∈ Ioc 0 n, ∑ p ∈ S, if p ∣ x then (1 : ℝ) else 0 := sum_comm
      _ ≤ ∑ _x ∈ Ioc 0 n, (12 : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact row x hx
      _ = n * 12 := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  apply le_of_mul_le_mul_left _ hn0
  calc
    _ = ∑ p ∈ S, (n : ℝ) * (1 / (p : ℝ)) := mul_sum ..
    _ ≤ ∑ p ∈ S, 2 * ((n / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨pr,_,le⟩ := hS p hp
      have hb : n ≤ 2 * (n / p) * p := calc
        n ≤ p * (n / p + 1) := (Nat.lt_mul_div_succ n pr.pos).le
        _ ≤ p * (2 * (n / p)) := Nat.mul_le_mul_left _ (by
          have := Nat.div_pos le pr.pos
          omega)
        _ = _ := Nat.mul_comm _ _
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast pr.pos : (0 : ℝ) < p)]
      exact_mod_cast hb
    _ = 2 * ∑ p ∈ S, ((n / p : ℕ) : ℝ) := (mul_sum ..).symm
    _ ≤ 2 * (n * 12) := mul_le_mul_of_nonneg_left grid (by norm_num)
    _ = (n : ℝ) * 24 := by ring

/-- Write log x as a sum of von Mangoldt weights and put k=x/d. The image
of (x,d) in (k,d) is controlled by summing the Chebyshev function at n/k. -/
lemma divisor_log_mass {n : ℕ} (U W : Finset ℕ) (hU : U ⊆ Ioc 0 n)
    (hW : ∀ x ∈ U, ∀ k, k ∣ x → k ∈ W) :
    (∑ x ∈ U, Real.log x) ≤ ((Real.log 4 + 4) * n) * ∑ k ∈ W, (1 : ℝ) / k := by
  classical
  let A : Finset (Σ _ : ℕ, ℕ) := U.sigma Nat.divisors
  let B : Finset (Σ _ : ℕ, ℕ) := W.sigma (fun k => Ioc 0 (n / k))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun a => ⟨a.1 / a.2, a.2⟩
  have back (a : Σ _ : ℕ, ℕ) (ha : a ∈ A) : (f a).1 * (f a).2 = a.1 :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp ha).2)
  have inj : Set.InjOn f (↑A) := by
    intro a ha b hb e
    have snd := congrArg (fun u : Σ _ : ℕ, ℕ => u.2) e
    refine Sigma.ext ?_ (heq_of_eq snd)
    exact (back a ha).symm.trans ((congrArg (fun u : Σ _ : ℕ, ℕ => u.1 * u.2) e).trans
      (back b hb))
  have sub : A.image f ⊆ B := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,hd⟩ := mem_sigma.mp ha
    have dv := Nat.dvd_of_mem_divisors hd
    have hk := Nat.div_dvd_of_dvd dv
    obtain ⟨hx0,hxn⟩ := mem_Ioc.mp (hU hx)
    have hk0 : 0 < (f a).1 :=
      Nat.div_pos (Nat.le_of_dvd hx0 dv) (Nat.pos_of_mem_divisors hd)
    refine mem_sigma.mpr ⟨hW _ hx _ hk, mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, ?_⟩⟩
    apply (Nat.le_div_iff_mul_le hk0).mpr
    rw [Nat.mul_comm, back a ha]
    exact hxn
  calc
    _ = ∑ a ∈ A, Λ a.2 := by
      rw [sum_sigma]
      exact sum_congr rfl fun x _ => ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ b ∈ A.image f, Λ b.2 := by rw [sum_image inj]
    _ ≤ ∑ b ∈ B, Λ b.2 := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ((Real.log 4 + 4) * n) * ∑ k ∈ W, (1 : ℝ) / k := by
      rw [sum_sigma, mul_sum]
      refine sum_le_sum fun k _ => ?_
      have h := Chebyshev.psi_le_const_mul_self
        (show (0 : ℝ) ≤ ((n / k : ℕ) : ℝ) by positivity)
      rw [Chebyshev.psi, Nat.floor_natCast] at h
      refine h.trans ?_
      calc
        _ ≤ (Real.log 4 + 4) * ((n : ℝ) / (k : ℝ)) := by
          exact mul_le_mul_of_nonneg_left Nat.cast_div_le
            (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
        _ = _ := by ring

/-- A set of holes supported on bounded reciprocal mass up to D, with D at
least the twelfth root of n, has size O(n / log n). -/
theorem holes_from_mass (C : ℝ) :
    ∃ (A : ℝ) (N : ℕ), ∀ (n : ℕ), n ≥ N → ∀ (D : ℕ) (P U : Finset ℕ),
      n ≤ D^12 → (∀ p ∈ P, Nat.Prime p) → (∑ p ∈ P, (1 : ℝ)/p) ≤ C →
      U ⊆ Finset.Ioc 0 n →
      (∀ x ∈ U, ∀ p, Nat.Prime p → p ∣ x → p ≤ D → p ∈ P) →
      (U.card : ℝ) * Real.log n ≤ A * n := by
  classical
  refine ⟨(Real.log 4 + 5) * Real.exp (2 * (C + 24)), 2, ?_⟩
  intro n hn D P U hnD hP hC hU hsupport
  let S := (Ioc D n).filter Nat.Prime
  let W := (Ioc 0 n).filter (· ∈ Nat.factoredNumbers (P ∪ S))
  have hS (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ D < p ∧ p ≤ n :=
    ⟨(mem_filter.mp hp).2, mem_Ioc.mp (mem_filter.mp hp).1⟩
  have hPS (p : ℕ) (hp : p ∈ P ∪ S) : Nat.Prime p :=
    (mem_union.mp hp).elim (hP p) (fun h => (hS p h).1)
  have hmass : (∑ p ∈ P ∪ S, (1 : ℝ) / p) ≤ C + 24 := by
    have hi : 0 ≤ ∑ p ∈ P ∩ S, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
    refine (le_add_of_nonneg_right hi).trans ?_
    rw [sum_union_inter]
    exact add_le_add hC (large_prime_mass hn hnD S hS)
  have hdiv (x : ℕ) (hx : x ∈ U) (k : ℕ) (hk : k ∣ x) : k ∈ W := by
    obtain ⟨hx0,hxn⟩ := mem_Ioc.mp (hU hx)
    have hk0 := Nat.pos_of_dvd_of_pos hk hx0
    have hkn := (Nat.le_of_dvd hx0 hk).trans hxn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk0,hkn⟩, Nat.mem_factoredNumbers'.mpr ?_⟩
    intro p hp hpk
    rcases le_or_gt p D with h | h
    · exact mem_union_left _ (hsupport x hx p hp (dvd_trans hpk hk) h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨h, (Nat.le_of_dvd hk0 hpk).trans hkn⟩, hp⟩)
  have hUW : U ⊆ W := fun x hx => hdiv x hx x (dvd_refl x)
  have hw : (∑ k ∈ W, (1 : ℝ) / k) ≤ Real.exp (2 * (C + 24)) := by
    refine (factored_harmonic (P ∪ S) W hPS (fun _ hk => (mem_filter.mp hk).2)).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass (by norm_num))
  calc
    _ = ∑ _x ∈ U, Real.log n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ U, (Real.log x + n * ((1 : ℝ) / x)) := by
      refine sum_le_sum fun x hx => ?_
      have hx0 : (0 : ℝ) < x := by exact_mod_cast (mem_Ioc.mp (hU hx)).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h := Real.log_le_self (div_nonneg hn0.le hx0.le)
      rw [Real.log_div hn0.ne' hx0.ne'] at h
      rw [← mul_div_assoc, mul_one]
      linarith
    _ = (∑ x ∈ U, Real.log x) + n * ∑ x ∈ U, (1 : ℝ) / x := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ ((Real.log 4 + 4) * n) * (∑ k ∈ W, (1 : ℝ) / k) +
        n * ∑ k ∈ W, (1 : ℝ) / k := by
      exact add_le_add (divisor_log_mass U W hU hdiv)
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hUW
          (fun _ _ _ => by positivity)) (by positivity))
    _ = ((Real.log 4 + 5) * n) * ∑ k ∈ W, (1 : ℝ) / k := by ring
    _ ≤ ((Real.log 4 + 5) * n) * Real.exp (2 * (C + 24)) := by
      exact mul_le_mul_of_nonneg_left hw (mul_nonneg
        (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by positivity))
    _ = (Real.log 4 + 5) * Real.exp (2 * (C + 24)) * n := by ring

/-- A coarse elementary version of the lower prime-count estimate. -/
lemma prime_log_lower {n : ℕ} (hn : 128 ≤ n) :
    (n : ℝ) ≤ 4 * ((n.primeCounting:ℝ) * Real.log n) := by
  have large : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have aux : Real.log ((n:ℝ)+1) ≤ (n:ℝ)/4 := by
    have bound := Real.log_le_self (Real.sqrt_nonneg ((n:ℝ)+1))
    rw [Real.log_sqrt (by positivity)] at bound
    have coeff : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ)/8 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    linarith
  have ht : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have h := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  linarith only [h,aux,mul_le_mul_of_nonneg_left ht pos.le]

/-- Every sufficiently long interval contains many multiples. -/
lemma row_many {u l r v : ℕ} (hr : 0 < r) (h : l + v*r ≤ u) :
    v ≤ (((Ioc l u).filter (fun x => r ∣ x))).card := by
  rw [row_size l u hr]
  have t : l/r + v ≤ u/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [add_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans h
  omega

/-- Above the cube of b, bounded multiplicity replaces the second moment. -/
lemma tall_total {b l u : ℕ} {S U : Finset ℕ}
    (hb : 2 ≤ b) (ub : u ≤ b^12)
    (pr : ∀ r ∈ S, Nat.Prime r ∧ b^3 < r)
    (inc : ∀ r ∈ S, ((Ioc l u).filter (fun x => r ∣ x)) ⊆ U) :
    (∑ r ∈ S, ((((Ioc l u).filter (fun x => r ∣ x))).card:ℝ)) ≤ 4*U.card := by
  let V := U ∩ Ioc l u
  have inc' : ∀ r ∈ S, ((Ioc l u).filter (fun x => r ∣ x)) ⊆ V := fun r hr _ hx =>
    mem_inter.mpr ⟨inc r hr hx,(mem_filter.mp hx).1⟩
  have row_count (x) (hx : x ∈ V) : ((S.filter (· ∣ x)).card : ℝ) ≤ 4 := by
    have h := mem_Ioc.mp (mem_inter.mp hx).2
    have hx0 : 0 < x := by omega
    have hxn : x ≤ b^12 := h.2.trans ub
    have sub : S.filter (· ∣ x) ⊆ x.divisors := fun p hp =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hx0.ne'⟩
    have lb : (1:ℝ) < (b:ℝ)^12 := one_lt_pow₀ (by exact_mod_cast (show 1 < b from hb)) (by decide)
    apply le_of_mul_le_mul_right _ (Real.log_pos lb)
    calc
      _ = ∑ _p ∈ S with _p ∣ x, Real.log ((b:ℝ)^12) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S with p ∣ x, 4 * Λ p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨prime,gt⟩ := pr p (mem_filter.mp hp).1
        have hpn : (b:ℝ)^12 ≤ (p:ℝ)^4 := by
          rw [show 12 = 3*4 by decide, pow_mul]
          exact_mod_cast Nat.pow_le_pow_left gt.le 4
        rw [ArithmeticFunction.vonMangoldt_apply_prime prime]
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (zero_lt_one.trans lb) hpn
      _ = 4 * ∑ p ∈ S with p ∣ x, Λ p := (mul_sum ..).symm
      _ ≤ 4 * ∑ d ∈ x.divisors, Λ d := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (by norm_num)
      _ ≤ 4 * Real.log ((b:ℝ)^12) := by
        rw [ArithmeticFunction.vonMangoldt_sum]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log
          (by exact_mod_cast hx0) (by exact_mod_cast hxn)) (by norm_num)
  calc
    _ = ∑ p ∈ S, ∑ x ∈ V, if p ∣ x then (1:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have e : V.filter (p ∣ ·) = ((Ioc l u).filter (fun x => p ∣ x)) := by
        ext x
        rw [mem_filter]
        exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h.1).2,h.2⟩,
          fun h => ⟨inc' p hp h,(mem_filter.mp h).2⟩⟩
      rw [sum_boole,e]
    _ = ∑ x ∈ V, ∑ p ∈ S, if p ∣ x then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _x ∈ V, (4:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_boole]
      exact row_count x hx
    _ ≤ 4*U.card := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by norm_num)

lemma layer_cover {b l t : ℕ} {R U : Finset ℕ}
    (hb : 2 ≤ b) (ub : t ≤ b^12) (size : l+b^10 ≤ t) (few : l + 4*U.card ≤ t)
    (pr : ∀ r ∈ R, Nat.Prime r)
    (inc : ∀ r ∈ R, ((Ioc l t).filter (fun x => r ∣ x)) ⊆ U) :
    (∑ r ∈ R, ((((Ioc l t).filter (fun x => r ∣ x))).card:ℝ)) ≤ 9*U.card := by
  let S := R.filter (· ≤ b^3)
  have ss : S ⊆ R := filter_subset _ _
  have err : S.card^2 ≤ U.card := by
    by_cases h : S.Nonempty
    · obtain ⟨r,hr⟩ := h
      have c : S.card ≤ b^3 :=
        (card_le_card (show S ⊆ Ioc 0 (b^3) from fun x hx =>
          mem_Ioc.mpr ⟨(pr x (ss hx)).pos,(mem_filter.mp hx).2⟩)).trans (by simp)
      have g : b^6*r ≤ b^10 := by
        calc b^6*r ≤ b^6*b^3 := Nat.mul_le_mul_left _ (mem_filter.mp hr).2
             _ = b^9 := by ring
             _ ≤ b^10 := Nat.pow_le_pow_right (by omega) (by decide)
      refine (Nat.pow_le_pow_left c 2).trans ?_
      rw [←pow_mul]
      exact (row_many (pr r (ss hr)).pos ((Nat.add_le_add_left g l).trans size)).trans
        (card_le_card (inc r (ss hr)))
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    simp
  have low := row_density (l:=l) (Y:=fun _ => t)
    (fun r hr => pr r (ss hr)) (fun r hr => inc r (ss hr)) (fun _ _ => few) err
  have high := tall_total (S:=R \ S) (l:=l) hb ub
    (fun r hr => ⟨pr _ (mem_sdiff.mp hr).1,lt_of_not_ge (fun h =>
      (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩))⟩)
    (fun r hr => inc r (mem_sdiff.mp hr).1)
  rw [←sum_sdiff ss]
  linarith only [low,high]

/-- A row does not gain more than one entry in moving one full
interval length to the right. -/
lemma row_shift {l t m r : ℕ} (eq : m+l=2*t) (lm : l ≤ t) (hr : 0 < r) :
    (((Ioc t m).filter (fun x => r ∣ x))).card ≤ (((Ioc l t).filter (fun x => r ∣ x))).card+1 := by
  rw [row_size _ _ hr,row_size _ _ hr]
  have e : m/r + l/r < 2*(t/r+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [mul_add]
    have h := Nat.lt_mul_div_succ t hr
    nlinarith only [eq,Nat.mul_div_le m r,Nat.mul_div_le l r,h]
  have : l/r ≤ t/r := Nat.div_le_div_right lm
  omega

lemma reciprocal_le_size {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ P.card := by
  have e : (∑ p ∈ P, (1:ℝ)/p) ≤ ∑ _p ∈ P, (1:ℝ) :=
    sum_le_sum fun p hp => div_le_self (by norm_num) (by exact_mod_cast (pr p hp).pos)
  simpa using e

set_option maxHeartbeats 600000 in
/-- If few labels occur across two adjacent intervals, sieve the
cofactors on each eligible row. If many occur, sieve the upper
interval directly. -/
lemma layer_sieve {b l t m : ℕ} {R U P F : Finset ℕ}
    (hb : 2 ≤ b) (ub : m ≤ b^12) (size : l+b^10 ≤ t) (eq : m+l=2*t)
    (pr : ∀ r ∈ R, Nat.Prime r ∧ r ≤ b^6)
    (inc : ∀ r ∈ R, ((Ioc l t).filter (fun x => r ∣ x)) ⊆ U)
    (pp : ∀ p ∈ P, Nat.Prime p) (pc : P.card ≤ b)
    (sub : F ⊆ Ioc t m)
    (elig : ∀ w ∈ F, ∃ r ∈ R, r ∣ w)
    (no : ∀ p ∈ P, ∀ w ∈ F, ¬p ∣ w) :
    (R.card+(F.card:ℝ)) * (∑ p ∈ P, (1:ℝ)/p) ≤ 36*U.card := by
  let σ := ∑ p ∈ P, (1:ℝ)/p
  have sn : 0 ≤ σ := by unfold σ; positivity
  have sb : σ ≤ b := (reciprocal_le_size pp).trans (Nat.cast_le.mpr pc)
  have rl : R.card ≤ b^6 :=
    (card_le_card (show R ⊆ Ioc 0 (b^6) from fun x hx =>
      mem_Ioc.mpr ⟨(pr x hx).1.pos,(pr x hx).2⟩)).trans (by simp)
  have err : P.card + P.card^2 ≤ b^3 := by
    calc _ ≤ b^2+b^2 := Nat.add_le_add (by nlinarith) (Nat.pow_le_pow_left pc 2)
         _ ≤ b*b^2 := by rw [← two_mul]; exact Nat.mul_le_mul_right _ hb
         _ = _ := by ring
  have tm : t ≤ m := by omega
  have lt : l ≤ t := by omega
  change (R.card+(F.card:ℝ)) * σ ≤ _
  rw [add_mul]
  by_cases few : l+4*U.card ≤ t
  · let A (r) := F ∩ ((Ioc t m).filter (fun x => r ∣ x))
    have fact (r : ℕ) (hr : r ∈ R) :
        σ+(A r).card*σ ≤ 4*(((Ioc l t).filter (fun x => r ∣ x))).card := by
      have plong : b^3 ≤ (((Ioc l t).filter (fun x => r ∣ x))).card := by
        have e : b^3*r ≤ b^10 := by
          calc _ ≤ b^3*b^6 := Nat.mul_le_mul_left _ (pr r hr).2
               _ = b^9 := by ring
               _ ≤ b^10 := Nat.pow_le_pow_right (by omega) (by decide)
        exact row_many (pr r hr).1.pos ((Nat.add_le_add_left e l).trans size)
      have big : b ≤ (((Ioc l t).filter (fun x => r ∣ x))).card := (Nat.le_self_pow (by decide) _).trans plong
      have shift := row_shift eq lt (pr r hr).1.pos
      have costs : (A r).card*σ ≤ ((((Ioc t m).filter (fun x => r ∣ x))).card:ℝ) + P.card + (P.card:ℝ)^2 :=
        cofactor_sieve pp (pr r hr).1.pos tm inter_subset_right
          (fun p hp x hx => no p hp x (mem_inter.mp hx).1)
      have e : (((Ioc t m).filter (fun x => r ∣ x))).card + P.card + P.card^2 + b ≤ 4 * (((Ioc l t).filter (fun x => r ∣ x))).card := by omega
      have er : ((((Ioc t m).filter (fun x => r ∣ x))).card:ℝ) + P.card + (P.card:ℝ)^2 + b ≤ 4 * (((Ioc l t).filter (fun x => r ∣ x))).card :=
        by exact_mod_cast e
      linarith only [costs,er,sb]
    have sub' : F ⊆ R.biUnion A := by
      intro w hw
      obtain ⟨r,hr,dv⟩ := elig w hw
      exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hw,mem_filter.mpr ⟨sub hw,dv⟩⟩⟩
    have sc : (F.card:ℝ) ≤ ∑ r ∈ R, ((A r).card:ℝ) := by
      exact_mod_cast (card_le_card sub').trans card_biUnion_le
    have h := sum_le_sum fact
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at h
    have bound := layer_cover hb (tm.trans ub) size few (fun r hr => (pr r hr).1) inc
    linarith only [h,mul_le_mul_of_nonneg_right sc sn,bound]
  · have cost := row_sieve pp tm sub no
    have e : R.card*b ≤ b^10 := by
      calc _ ≤ b^6*b := Nat.mul_le_mul_right _ rl
           _ = b^7 := by ring
           _ ≤ b^10 := Nat.pow_le_pow_right (by omega) (by decide)
    have h : b^3 ≤ b^10 := Nat.pow_le_pow_right (by omega) (by decide)
    have e' : R.card*b + (Ioc t m).card + P.card + P.card^2 ≤ 36*U.card := by
      rw [Nat.card_Ioc]
      omega
    have er : (R.card:ℝ)*b + (Ioc t m).card + P.card + (P.card:ℝ)^2 ≤ 36*U.card :=
      by exact_mod_cast e'
    change (F.card:ℝ)*σ ≤ _ at cost
    linarith only [cost,er,mul_le_mul_of_nonneg_left sb (Nat.cast_nonneg (α:=ℝ) R.card)]

set_option maxHeartbeats 800000 in
/-- The number of outputs in the final layer times the harmonic mass
of a forbidden set of primes is controlled by the preceding layer. -/
lemma layer_step {n b l t m : ℕ} {P : Finset ℕ}
    (hb : 2 ≤ b) (ub : m ≤ b^12) (size : l+b^10 ≤ t) (eq : m+l=2*t)
    (early : (range 5).sup a ≤ t) (maxima : ∀ i ≤ n, a i ≤ m)
    (pp : ∀ p ∈ P, Nat.Prime p) (pc : P.card ≤ b)
    (miss : ∀ p ∈ P, ∃ x ∈ Ioc 0 t \ (Ioc 0 n).image a, p ∣ x) :
    let V := (Ioc 0 n).image a
    ((V.filter (t < ·)).card:ℝ) * (∑ p ∈ P, (1:ℝ)/p) ≤
      72*(V.filter (l < ·)).card := by
  classical
  intro V
  let C := (Ioc 0 m).filter fun w => ∃ k, k+3 ≤ n ∧ t < a (k+3) ∧ (max (a (k+2)) (a (k+1))) = w
  let R := C.image Nat.minFac
  let F := C.filter (t < ·)
  let D := C.filter (· ≤ t)
  have get (w) (hw : w ∈ C) : ∃ k, k+3 ≤ n ∧ t < a (k+3) ∧ (max (a (k+2)) (a (k+1))) = w :=
    (mem_filter.mp hw).2
  have live (w) (hw : w ∈ C) : 2 ≤ w := by
    obtain ⟨k,_,_,rfl⟩ := get w hw
    exact two_le_max k
  have lim (w) (hw : w ∈ C) : w ≤ m := (mem_Ioc.mp (mem_filter.mp hw).1).2
  have sat (w) (hw : w ∈ C) (p) (pr : Nat.Prime p) (dv : p ∣ w)
      (x) (hx : x ∈ Ioc 0 t) (pd : p ∣ x) : x ∈ V := by
    obtain ⟨k,bound,large,rfl⟩ := get w hw
    by_contra h
    have free : x ∉ terms k := by
      intro old
      obtain ⟨i,lo,hi,e⟩ := (mem_terms k x).mp old
      exact h (mem_image.mpr ⟨i,mem_Ioc.mpr ⟨lo,by omega⟩,e⟩)
    exact large.not_ge ((candidate pr (mem_Ioc.mp hx).1 free dv pd).trans (mem_Ioc.mp hx).2)
  have late (i) (hi : t < a i) : 5 ≤ i := by
    by_contra! h
    exact hi.not_ge ((le_sup (f:=a) (mem_range.mpr h)).trans early)
  have pr (r) (hr : r ∈ R) : Nat.Prime r ∧ r ≤ b^6 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    have w2 := live w hw
    have comp : ¬ w.Prime := by
      intro h
      obtain ⟨k,bound,large,rfl⟩ := get w hw
      have := late _ large
      obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
      have tall := prime_twice i h
      have bound' := maxima (i+2) (by omega)
      change t < a (i+5) at large; omega
    refine ⟨Nat.minFac_prime (by omega),?_⟩
    have sq := (Nat.minFac_sq_le_self (by omega : 0 < w) comp).trans ((lim w hw).trans ub)
    rw [show 12=6*2 by decide, pow_mul] at sq
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) sq
  have inc (r) (hr : r ∈ R) : ((Ioc l t).filter (fun x => r ∣ x)) ⊆ V.filter (l < ·) := by
    have rprime := (pr r hr).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    intro x hx
    obtain ⟨h,dv⟩ := mem_filter.mp hx
    obtain ⟨low,up⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨sat w hw _ rprime (Nat.minFac_dvd _) x
      (mem_Ioc.mpr ⟨by omega,up⟩) dv,low⟩
  have sieve := layer_sieve (F:=F) hb ub size eq pr inc pp pc
    (fun _ hw => mem_Ioc.mpr ⟨(mem_filter.mp hw).2,lim _ (mem_filter.mp hw).1⟩)
    (fun w hw => ⟨w.minFac,mem_image_of_mem _ (mem_filter.mp hw).1,Nat.minFac_dvd w⟩)
    (by
      intro p hp w hw dv
      obtain ⟨x,hx,d⟩ := miss p hp
      exact (mem_sdiff.mp hx).2 (sat w (mem_filter.mp hw).1 _ (pp p hp) dv x
        (mem_sdiff.mp hx).1 d))
  have ds : D ⊆ C := filter_subset _ _
  have inj : Set.InjOn Nat.minFac D := by
    intro w hw y hy e
    have q := live w (ds hw)
    have prime := Nat.minFac_prime (show w ≠ 1 by omega)
    have dv : w.minFac ∣ y := e.symm ▸ Nat.minFac_dvd y
    obtain ⟨k,_,a₁,rfl⟩ := get w (ds hw)
    obtain ⟨j,_,a₂,rfl⟩ := get y (ds hy)
    rcases lt_trichotomy k j with lt|rfl|gt
    · exact (crossing_later a₁ lt prime (Nat.minFac_dvd _) (mem_filter.mp hy).2 dv).elim
    · rfl
    · exact (crossing_later a₂ gt prime dv (mem_filter.mp hw).2 (Nat.minFac_dvd _)).elim
  have dd : D.card ≤ R.card := by
    rw [←card_image_of_injOn inj]
    exact card_le_card (image_mono _ ds)
  have c : C.card ≤ R.card + F.card := by
    have sub : C ⊆ D ∪ F := by
      intro w hw
      rcases le_or_gt w t with p|p
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,p⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,p⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right dd _))
  have cap : (V.filter (t < ·)).card ≤ 2*C.card := by
    apply twice
    intro x hx
    obtain ⟨mem,gt⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    have := late _ gt
    have up := (mem_Ioc.mp hi).2
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    have hc : (max (a (k+2)) (a (k+1))) ∈ C := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(by have : 2 ≤ (max (a (k+2)) (a (k+1))) := two_le_max k; omega),
        max_le (maxima _ (by omega : k+2 ≤ n)) (maxima _ (by omega : k+1 ≤ n))⟩,k,up,gt,rfl⟩
    refine ⟨(max (a (k+2)) (a (k+1))),hc,?_⟩
    rcases max_choice (a (k+2)) (a (k+1)) with h|h
    · exact ⟨k+2,h.symm,Or.inl rfl⟩
    · exact ⟨k+1,h.symm,Or.inr rfl⟩
  have bd : ((V.filter (t < ·)).card:ℝ) ≤ 2*(R.card+(F.card:ℝ)) := by
    exact_mod_cast cap.trans (Nat.mul_le_mul_left 2 c)
  have nn : 0 ≤ ∑ p ∈ P, (1:ℝ)/p := sum_nonneg fun _ _ => by positivity
  linarith only [sieve,mul_le_mul_of_nonneg_right bd nn]

set_option maxHeartbeats 1000000 in
/-- A uniform bound for the reciprocal mass of primes with a missing
multiple below a short terminal strip. The width b^11 here is
small compared with m when b is the ceiling twelfth root. -/
theorem lagging_mass {n b m : ℕ}
    (hb : 2 ≤ b) (ub : m ≤ b^12) (enough : (range 5).sup a + b^11 ≤ m)
    (maxima : ∀ i ≤ n, a i ≤ m) (att : m ∈ (Ioc 0 n).image a) :
    let X := Ioc 0 (m-b^11) \ (Ioc 0 n).image a
    let P := (Nat.primesLE b).filter fun p => ∃ x ∈ X, p ∣ x
    (∑ p ∈ P, (1:ℝ)/p) ≤ 72*3^12 := by
  classical
  intro X P
  have pp (p) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have pc : P.card ≤ b := (card_le_card (show P ⊆ Ioc 0 b from fun p hp =>
    mem_Ioc.mpr ⟨(pp p hp).pos,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩)).trans (by simp)
  let V := (Ioc 0 n).image a
  let H (k : ℕ) := V.filter (m-k*b^10 < ·)
  have width (k) (hk : k ≤ b) : k*b^10 ≤ b^11 := by
    calc k*b^10 ≤ b*b^10 := Nat.mul_le_mul_right _ hk
         _ = b^11 := by ring
  by_contra! high
  have growth (k : ℕ) (k1 : 1 ≤ k) (k2 : k+k ≤ b) :
      3^12*(H k).card ≤ (H (k+k)).card := by
    let l := m-(k+k)*b^10
    let t := m-k*b^10
    have w1 := width k (by omega)
    have w2 := width (k+k) k2
    have pos : b^10 ≤ k*b^10 := Nat.le_mul_of_pos_left _ k1
    have bands : (k+k)*b^10 = k*b^10 + k*b^10 := add_mul _ _ _
    have lo : l + b^10 ≤ t := by unfold l t; omega
    have eq : m + l = 2*t := by unfold l t;omega
    have early : (range 5).sup a ≤ t := by unfold t;omega
    have miss (p) (hp : p ∈ P) : ∃ x ∈ Ioc 0 t \ (Ioc 0 n).image a, p ∣ x := by
      obtain ⟨x,hx,d⟩ := (mem_filter.mp hp).2
      exact ⟨x,mem_sdiff.mpr ⟨Ioc_subset_Ioc_right (by unfold t;omega : m-b^11 ≤ t)
        (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,d⟩
    have h := layer_step hb ub lo eq early maxima pp pc miss
    change ((H k).card:ℝ) * (∑ p ∈ P, (1:ℝ)/p) ≤ 72*(H (k+k)).card at h
    have e : (3:ℝ)^12 * (H k).card ≤ (H (k+k)).card := by
      linarith only [h,mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg (α:=ℝ) (H k).card)]
    exact_mod_cast e
  have lower (k : ℕ) (k1 : 1 ≤ k) (k2 : k ≤ b) : k^12 ≤ (H k).card := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases eq : k=1
      · subst k
        rw [one_pow]
        have mp : 0 < m := lt_of_lt_of_le (show 0 < b^11 by positivity) ((Nat.le_add_left _ _).trans enough)
        exact card_pos.mpr ⟨m,mem_filter.mpr ⟨att,Nat.sub_lt mp (by positivity)⟩⟩
      let j := k/2
      have big : 1 ≤ j := by unfold j;omega
      have twice' : j+j ≤ k := by unfold j;omega
      have sub : H (j+j) ⊆ H k := by
        intro x hx
        obtain ⟨mem,hi⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem,lt_of_le_of_lt
          (Nat.sub_le_sub_left (Nat.mul_le_mul_right (b^10) twice') m) hi⟩
      calc k^12 ≤ (3*j)^12 := Nat.pow_le_pow_left (by unfold j;omega) _
           _ = 3^12*j^12 := mul_pow _ _ _
           _ ≤ 3^12*(H j).card := Nat.mul_le_mul_left _ (ih j (by omega) big (by omega))
           _ ≤ (H (j+j)).card := growth j big (by omega)
           _ ≤ (H k).card := card_le_card sub
  have sub : H b ⊆ Ioc (m-b^11) m := by
    intro x hx
    obtain ⟨mem,hi⟩ := mem_filter.mp hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp mem
    rw [show b*b^10=b^11 by ring] at hi
    exact mem_Ioc.mpr ⟨hi,maxima i (mem_Ioc.mp h).2⟩
  have via := (lower b (by omega) le_rfl).trans (card_le_card sub)
  rw [Nat.card_Ioc] at via
  have : b^11 < b^12 := Nat.pow_lt_pow_right hb (by decide)
  omega

lemma scale_aux {m q : ℕ} (hm : (q+4096)^12 < m) :
    ∃ b : ℕ, 2 ≤ b ∧ m ≤ b^12 ∧ q+b^11 ≤ m ∧ b^12 ≤ 4096*m := by
  classical
  have existsB : ∃ k : ℕ, m ≤ k^12 := ⟨m,Nat.le_self_pow (by decide) _⟩
  let b := Nat.find existsB
  have up : m ≤ b^12 := Nat.find_spec existsB
  have big : q+4096 < b := lt_of_not_ge (fun h => hm.not_ge (up.trans (Nat.pow_le_pow_left h 12)))
  have small : (b-1)^12 < m :=
    lt_of_not_ge (Nat.find_min existsB (show b-1 < b by omega))
  have low : b^12 ≤ 4096*m := by
    calc b^12 ≤ (2*(b-1))^12 := Nat.pow_le_pow_left (by omega) 12
         _ = 4096*(b-1)^12 := by rw [mul_pow];norm_num
         _ ≤ 4096*m := Nat.mul_le_mul_left 4096 small.le
  refine ⟨b,by omega,up,?_,low⟩
  have large : 4096*(q+b^11) ≤ b^12 := by
    rw [pow_succ b 11]
    have tall : 4096 ≤ b^11 := (show 4096 ≤ b by omega).trans (Nat.le_self_pow (by decide) _)
    nlinarith only [Nat.mul_le_mul_right (b^11) big.le, Nat.mul_le_mul_left q tall]
  exact Nat.le_of_mul_le_mul_left (large.trans low) (by decide)

lemma terminal_error {m b : ℕ} (hm : 2 ≤ m) (ub : m ≤ b^12) (low : b^12 ≤ 4096*m) :
    ((b^11 : ℕ):ℝ) * Real.log m ≤ 49152*m := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have top : Real.log m ≤ 12*(b:ℝ) := by
    have x := Real.log_le_log mp (show (m:ℝ) ≤ (b:ℝ)^12 by exact_mod_cast ub)
    rw [Real.log_pow, Nat.cast_ofNat] at x
    linarith only [x,Real.log_le_self (Nat.cast_nonneg (α:=ℝ) b)]
  have v : (b:ℝ)^12 ≤ 4096*m := by exact_mod_cast low
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left top (show 0 ≤ (b:ℝ)^11 by positivity)).trans
  linarith only [v]

lemma record_size {m n : ℕ} (_att : m ∈ (Ioc 0 n).image a)
    (maxima : ∀ i ≤ n, a i ≤ m) :
    n ≤ m ∧ (Ioc 0 m \ (Ioc 0 n).image a).card = m-n := by
  have sub : (Ioc 0 n).image a ⊆ Ioc 0 m := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_Ioc.mpr ⟨a_pos i (mem_Ioc.mp h).1,maxima i (mem_Ioc.mp h).2⟩
  have h := card_le_card sub
  have s := card_sdiff_of_subset sub
  rw [card_image_of_injective _ a_injective,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero] at h s
  exact ⟨h,s⟩

lemma record_exists {n : ℕ} (hn : 0 < n) :
    ∃ m, m ∈ (Ioc 0 n).image a ∧ ∀ i ≤ n, a i ≤ m := by
  have h : (Ioc 0 n).Nonempty := ⟨n,mem_Ioc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup (Ioc 0 n) h a
  refine ⟨a i,mem_image_of_mem _ hi,fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [a_zero];exact Nat.zero_le _
  rw [←eq]
  exact le_sup (f:=a) (mem_Ioc.mpr ⟨pos,hj⟩)

/-- First bound the missing labels relative to the maximum, without
assuming a prior linear bound on the sequence. -/
theorem missing_to_top :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ m ∈ (Ioc 0 n).image a,
      (∀ i ≤ n, a i ≤ m) → ((m:ℝ)-n) * Real.log m ≤ C*m := by
  classical
  obtain ⟨A,N,upper⟩ := holes_from_mass (72*3^12)
  refine ⟨|A|+49152, N+((range 5).sup a + 4096)^12+2, by positivity,?_⟩
  intro n hn m att maxima
  obtain ⟨nm,eq⟩ := record_size att maxima
  obtain ⟨b,hb,ub,enough,low⟩ := scale_aux (m:=m) (q:=(range 5).sup a) (by omega)
  let X := Ioc 0 (m-b^11) \ (Ioc 0 n).image a
  let P := (Nat.primesLE b).filter fun p => ∃ x ∈ X, p ∣ x
  have pp (p) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have mass : (∑ p ∈ P, (1:ℝ)/p) ≤ 72*3^12 := lagging_mass hb ub enough maxima att
  have inner : (X.card:ℝ)*Real.log m ≤ A*m := by
    refine upper m (by omega) b P X ub pp mass
      (sdiff_subset.trans (Ioc_subset_Ioc_right (by omega))) ?_
    exact fun x hx p pr dv le => mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,x,hx,dv⟩
  have all : Ioc 0 m \ (Ioc 0 n).image a ⊆ X ∪ Ioc (m-b^11) m := by
    intro x hx
    obtain ⟨pos,up⟩ := mem_Ioc.mp (mem_sdiff.mp hx).1
    rcases le_or_gt x (m-b^11) with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pos,h⟩,(mem_sdiff.mp hx).2⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h,up⟩)
  have c := (card_le_card all).trans (card_union_le _ _)
  rw [Nat.card_Ioc,eq] at c
  have l : (m:ℝ)-n ≤ X.card + ((b^11:ℕ):ℝ) := by
    rw [← Nat.cast_sub nm]
    exact_mod_cast (show m-n ≤ X.card + b^11 by omega)
  have h := mul_le_mul_of_nonneg_right l (Real.log_natCast_nonneg m)
  have out := terminal_error (((Nat.le_add_left 2 _).trans hn).trans nm) ub low
  linarith only [h,inner,out,mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg (α:=ℝ) m)]

lemma large_log (c : ℝ) : ∃ N : ℕ, ∀ m ≥ N, c ≤ Real.log m := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp c)
  refine ⟨N,fun m hm => ?_⟩
  rw [←Real.log_exp c]
  exact Real.log_le_log (Real.exp_pos c) (hN.le.trans (by exact_mod_cast hm))

/-- Quantitative record estimate M(n)-n = O(n/log n). -/
theorem top_log :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ m ∈ (Ioc 0 n).image a,
      (∀ i ≤ n, a i ≤ m) → ((m:ℝ)-n) * Real.log n ≤ C*n := by
  obtain ⟨A,N,pos,h⟩ := missing_to_top
  obtain ⟨K,k⟩ := large_log (2*A)
  refine ⟨2*A,N+K+1,by positivity,?_⟩
  intro n hn m att maxima
  have nm := (record_size att maxima).1
  have ne : (n:ℝ) ≤ m := by exact_mod_cast nm
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have x := h n (by omega) m att maxima
  have v := mul_le_mul_of_nonneg_left (k m (by omega)) (sub_nonneg.mpr ne)
  have linear : (m:ℝ) ≤ 2*n := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [x,v]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_log np ne) (sub_nonneg.mpr ne)).trans
  exact x.trans (by linarith only [mul_le_mul_of_nonneg_left linear pos.le])

/-- The running maximum is at most n + C π(n) for all sufficiently large n. -/
theorem top_prime :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ i ≤ n,
      (a i:ℝ) ≤ n + C*n.primeCounting := by
  obtain ⟨A,N,pos,h⟩ := top_log
  refine ⟨4*A,N+128,by positivity,?_⟩
  intro n hn i hi
  obtain ⟨m,att,maxima⟩ := record_exists (by omega : 0 < n)
  apply (Nat.cast_le.mpr (maxima i hi)).trans
  rw [←sub_le_iff_le_add']
  apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega)))
  refine (h n (by omega) m att maxima).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (prime_log_lower (show 128 ≤ n by omega)) pos.le]

/-- In particular the running record is asymptotic to n. -/
theorem records (d : ℕ) (_hd : 0 < d) :
    ∃ N, ∀ n ≥ N, ∀ i ≤ n, d * a i ≤ (d+1)*n := by
  obtain ⟨A,N,pos,h⟩ := top_log
  obtain ⟨M,u⟩ := large_log (d*A)
  refine ⟨M+N+1,fun n hn i hi => ?_⟩
  obtain ⟨m,att,maxima⟩ := record_exists (by omega : 0 < n)
  have ne : (n:ℝ) ≤ m := by exact_mod_cast (record_size att maxima).1
  have v := mul_le_mul_of_nonneg_left (u n (by omega)) (sub_nonneg.mpr ne)
  have l : (d:ℝ)*m ≤ (d+1)*(n:ℝ) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [v,h n (by omega) m att maxima]
  exact (Nat.mul_le_mul_left _ (maxima i hi)).trans (by exact_mod_cast l)

/-- A prime needs an earlier multiple distinct from itself. -/
lemma prior_prime {q i : ℕ} (hq : q.Prime) (big : 2 < q) (hi : 1 ≤ i)
    (hit : a i=q) : ∃ j < i, 2*q ≤ a j := by
  have far : 3 ≤ i := by
    by_contra! h
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a_one] at hit;omega
    · rw [a_two] at hit;omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  obtain ⟨p,pp,pv,pd,_⟩ := shared k
  rw [hit] at pd
  rw [((Nat.dvd_prime hq).mp pd).resolve_left pp.ne_one] at pv
  obtain ⟨j,hj,bj,d⟩ : ∃ j, 1 ≤ j ∧ j < k+3 ∧ q ∣ a j := by
    rcases max_choice (a (k+2)) (a (k+1)) with h|h
    · rw [h] at pv; exact ⟨k+2,by omega,by omega,pv⟩
    · rw [h] at pv; exact ⟨k+1,by omega,by omega,pv⟩
  refine ⟨j,bj,?_⟩
  obtain ⟨t,ht⟩ := d
  have pos := a_pos _ hj
  have ne := a_ne _ _ hj bj
  have tw : 2 ≤ t := by
    by_contra! h
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp_all
  rw [ht,mul_comm q]
  exact Nat.mul_le_mul_right _ tw

/-- If p becomes inactive, a late pq requires an earlier q-multiple at least
(p+1)q. This is independent of whether q ever recurs. -/
lemma prior_pair {p q N i : ℕ} (off : ∀ j ≥ N, ¬p ∣ max (a j) (a (j+1)))
    (pp : p.Prime) (pq : q.Prime) (far : N+4 ≤ i) (hit : a i=p*q) :
    ∃ j < i, (p+1)*q ≤ a j := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  have down : a (n+4) < a (n+3) := by
    by_contra! h
    apply off (n+3) (by omega)
    rw [max_eq_right h,hit]
    exact dvd_mul_right _ _
  have up : a (n+2) ≤ a (n+3) := by
    by_contra! h
    exact down.not_gt (rebound (n+1) h)
  obtain ⟨s,ps,sc,sv,_⟩ := shared (n+1)
  change s ∣ max (a (n+3)) (a (n+2)) at sc
  change s ∣ a (n+4) at sv
  rw [hit] at sv
  have sq : s=q := by
    rcases ps.dvd_mul.mp sv with d|d
    · rw [((Nat.dvd_prime pp).mp d).resolve_left ps.ne_one,max_comm] at sc
      exact (off (n+2) (by omega) sc).elim
    · exact ((Nat.dvd_prime pq).mp d).resolve_left ps.ne_one
  rw [sq,max_eq_left up] at sc
  refine ⟨n+3,by omega,?_⟩
  obtain ⟨r,hr⟩ := sc
  rw [hit,hr,mul_comm q] at down
  rw [hr,mul_comm q]
  exact Nat.mul_le_mul_right _ ((Nat.mul_lt_mul_right pq.pos).mp down)

/-- Recover the count through the index n as a special case. -/
theorem top_holes :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N,
      ((Ioc 0 n \ (Ioc 0 n).image a).card:ℝ) ≤ C*n.primeCounting := by
  obtain ⟨C,N,pos,cap⟩ := top_prime
  refine ⟨C,N+1,pos,fun n hn => ?_⟩
  obtain ⟨m,att,maxima⟩ := record_exists (by omega : 0 < n)
  obtain ⟨nm,eq⟩ := record_size att maxima
  have h : (Ioc 0 n \ (Ioc 0 n).image a).card ≤ m-n := by
    rw [←eq]
    exact card_le_card (sdiff_subset_sdiff (Ioc_subset_Ioc_right nm) (by exact Subset.rfl))
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_sub nm]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp att
  linarith only [cap n (by omega) i (mem_Ioc.mp hi).2]

/-- Under permanent inactivity of p every large n lacks an entire
interval of semiprimes p*q. Count only that row. -/
theorem missing_row {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (d : ℕ) (hd : 0 < d) :
    ∃ n₀, ∀ n ≥ n₀,
    (n/p).primeCounting ≤
      ((Ioc 0 n \ (Ioc 0 n).image a) ∩ ((n/p).primesLE.image (p * ·))).card +
      ((d+1)*n/(d*(p+1))).primeCounting := by
  obtain ⟨n₁,max_estimate⟩ := records d hd
  let u := (range (N+4)).sup a
  refine ⟨n₁+u*(d*(p+1)),fun n hn => ?_⟩
  let Y := (d+1)*n/(d*(p+1))
  let Q := Nat.primesLE (n/p) \ Nat.primesLE Y
  let f : ℕ → ℕ := fun q => p*q
  have hy : u ≤ Y := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show u*(d*(p+1)) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have b := max_estimate n (by omega)
  have sub : Q.image f ⊆ (Ioc 0 n \ (Ioc 0 n).image a) ∩ ((n/p).primesLE.image f) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hq
    obtain ⟨qb,pr⟩ := Nat.mem_primesLE.mp mem
    have le : p*q ≤ n := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp.pos).mp qb
    have low : Y < q := lt_of_not_ge fun h => miss (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos pr.pos,le⟩,?_⟩,
      mem_image_of_mem _ mem⟩
    intro used
    obtain ⟨i,hi,hit⟩ := mem_image.mp used
    change a i=p*q at hit
    have far : N+4 ≤ i := by
      by_contra! small
      have up : a i ≤ u := le_sup (f:=a) (mem_range.mpr small)
      exact low.not_ge ((Nat.le_mul_of_pos_left q hp.pos).trans (hit.ge.trans (up.trans hy)))
    obtain ⟨j,hj,jb⟩ := prior_pair off hp pr far hit
    apply low.not_ge
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm q,mul_assoc]
    exact (Nat.mul_le_mul_left d jb).trans (b j (hj.le.trans (mem_Ioc.mp hi).2))
  have inj : Function.Injective f := fun _ _ => Nat.eq_of_mul_eq_mul_left hp.pos
  have total := card_le_card sub
  rw [card_image_of_injective _ inj] at total
  have a2 := card_le_card_sdiff_add_card (s:=Nat.primesLE (n/p)) (t:=Nat.primesLE Y)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at a2
  exact a2.trans (Nat.add_le_add_right total _)

/-- At any sufficiently late prefix, every sufficiently long interval below
the terminal strip has arbitrarily small missing proportion, uniformly
in both endpoints. No prime is assumed recurrent. -/
theorem uniform_fill (K : ℕ) : ∃ B : ℕ, ∀ n ≥ B, ∀ m ∈ (Ioc 0 n).image a,
    (∀ i ≤ n, a i ≤ m) → ∃ b : ℕ, 2 ≤ b ∧ m ≤ b^12 ∧ b^12 ≤ 4096*m ∧
      ∀ l u : ℕ, l+B ≤ u → u ≤ m-b^11 →
        K*(Ioc l u \ (Ioc 0 n).image a).card ≤ u-l := by
  classical
  obtain ⟨S,prime,large⟩ : ∃ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) ∧
      (72:ℝ)*3^12+2*K < ∑ r ∈ S, (1:ℝ)/r := by
    by_contra! bound
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (c:=(72:ℝ)*3^12+2*K)
    · intro n; simp only [Set.indicator_apply]; split <;> positivity
    intro T
    simpa only [sum_filter,Set.indicator_apply, Set.mem_ofPred_eq] using
      bound (T.filter Nat.Prime) (fun r hr => (mem_filter.mp hr).2)
  let B := S.card + S.card^2 + (S.sup id)^12 + ((range 5).sup a + 4096)^12 + 1
  refine ⟨B,fun n hn m att maxima => ?_⟩
  have nm := (record_size att maxima).1
  obtain ⟨b,hb,ub,enough,low⟩ :=
    scale_aux (m:=m) (q:=(range 5).sup a) (by unfold B at hn; omega)
  let X := Ioc 0 (m-b^11) \ (Ioc 0 n).image a
  let P := (Nat.primesLE b).filter fun p => ∃ x ∈ X, p ∣ x
  let Q := S \ P
  have mass : (∑ p ∈ P, (1:ℝ)/p) ≤ 72*3^12 := lagging_mass hb ub enough maxima att
  have add : (∑ r ∈ S, (1:ℝ)/r) ≤ (∑ r ∈ Q, (1:ℝ)/r) + ∑ r ∈ P, (1:ℝ)/r := by
    rw [←sum_union_inter]
    apply le_trans _ (le_add_of_nonneg_right
      (sum_nonneg (s:=Q ∩ P) (f:=fun r : ℕ => (1:ℝ)/r) (fun _ _ => by positivity)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro r hr
    by_cases h : r ∈ P
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,h⟩)
  have huge : 2*(K:ℝ) ≤ ∑ p ∈ Q, (1:ℝ)/p := by
    linarith only [mass,add,large]
  refine ⟨b,hb,ub,low,fun l u len hi => ?_⟩
  have no (p) (hp : p ∈ Q) (x) (hx : x ∈ Ioc l u \ (Ioc 0 n).image a) : ¬p ∣ x := by
    obtain ⟨mem,missing⟩ := mem_sdiff.mp hx
    obtain ⟨lo,up⟩ := mem_Ioc.mp mem
    obtain ⟨ps,absent⟩ := mem_sdiff.mp hp
    have pb : p ≤ b := by
      have c : (S.sup id)^12 ≤ b^12 := by unfold B at hn; omega
      exact (le_sup (f:=id) ps).trans (le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by omega) c)
    exact fun dv => absent (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨pb,prime p ps⟩,
      x,mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,up.trans hi⟩,missing⟩,dv⟩)
  have e := row_sieve (P:=Q) (fun p hp => prime p (mem_sdiff.mp hp).1)
    (by omega : l ≤ u) sdiff_subset no
  rw [Nat.card_Ioc] at e
  have small : Q.card + Q.card^2 ≤ u-l := by
    have h : Q.card ≤ S.card := card_le_card sdiff_subset
    have lb : B ≤ u-l := (show ∀ x y z : ℕ, x+y ≤ z → y ≤ z-x from fun x y z h => by omega) l B u len
    have eb : S.card+S.card^2 ≤ B := (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact (Nat.add_le_add h (Nat.pow_le_pow_left h 2)).trans (eb.trans lb)
  have err : (Q.card:ℝ) + (Q.card:ℝ)^2 ≤ ((u-l:ℕ):ℝ) := by exact_mod_cast small
  have fin : (K:ℝ)*(Ioc l u \ (Ioc 0 n).image a).card ≤ ((u-l:ℕ):ℝ) := by
    linarith only [e,err,mul_le_mul_of_nonneg_left huge
      (Nat.cast_nonneg (α:=ℝ) (Ioc l u \ (Ioc 0 n).image a).card)]
  exact_mod_cast fin

lemma log_saving (d : ℝ) (pos : 0 < d) :
    ∃ N : ℕ, ∀ b ≥ N, d*Real.log b ≤ (b:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*d)^2)
  refine ⟨N,fun b hb => ?_⟩
  have big : (2*d)^2 < b := hN.trans_le (by exact_mod_cast hb)
  have bp : 0 < (b:ℝ) := (sq_nonneg _).trans_lt big
  have v := Real.log_le_self (show 0 ≤ (b:ℝ)/(2*d) by positivity)
  rw [Real.log_div bp.ne' (by positivity),le_div_iff₀ (by positivity)] at v
  have r := Real.log_le_self (show 0 ≤ 2*d by positivity)
  nlinarith only [v,mul_le_mul_of_nonneg_right r pos.le,big]

/-- The strip has size o(π(n)) for every admissible choice of b. -/
lemma top_strip (D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ b : ℕ,
    n ≤ b^12 → b^12 ≤ 8192*n → D*b^11 ≤ n.primeCounting := by
  obtain ⟨N,h⟩ := log_saving (48*8192*((D:ℝ)+1)) (by positivity)
  refine ⟨N^12+128,fun n hn b ub low => ?_⟩
  have lb : N ≤ b := le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0)
    (by omega) ((show N^12 ≤ n by omega).trans ub)
  have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have top := Real.log_le_log (zero_lt_one.trans big) (show (n:ℝ) ≤ (b:ℝ)^12 by exact_mod_cast ub)
  rw [Real.log_pow, Nat.cast_ofNat] at top
  have e : 4 * (8192*(D:ℝ)) * Real.log n ≤ b := by
    linarith only [h b lb,mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α:=ℝ) D),
      Real.log_natCast_nonneg b]
  have bot := prime_log_lower (by omega : 128 ≤ n)
  have few : (b:ℝ)^12 ≤ 8192*n := by exact_mod_cast low
  have target : (D:ℝ)*b^11 ≤ (n.primeCounting:ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos big)
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (b:ℝ)^11 by positivity),bot,few]
  exact_mod_cast target

lemma top_natural :
    ∃ K N : ℕ, 0 < K ∧ ∀ n ≥ N, ∀ m ∈ (Ioc 0 n).image a,
      m ≤ n+K*n.primeCounting := by
  obtain ⟨C,N,pos,cap⟩ := top_prime
  obtain ⟨K,big⟩ := exists_nat_gt C
  refine ⟨K,N,by exact_mod_cast pos.trans big,?_⟩
  intro n hn m mem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  have b : (a i:ℝ) ≤ n + (K:ℝ)*n.primeCounting :=
    (cap _ hn i (mem_Ioc.mp hi).2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right big.le (by positivity)) _)
  exact_mod_cast b

/-- The number of missing labels strictly above the index through the
running record is o(π(n)). Thus M(n)-n and the original hole count
H(n) differ by a term negligible on the prime-counting scale. -/
theorem terminal_holes (D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ∈ (Ioc 0 n).image a, (∀ i ≤ n, a i ≤ m) →
      D * (Ioc n m \ (Ioc 0 n).image a).card ≤ n.primeCounting := by
  obtain ⟨K,N,pos,cap⟩ := top_natural
  obtain ⟨B,fill⟩ := uniform_fill (2*D*K)
  obtain ⟨M,strip⟩ := top_strip (2*D)
  obtain ⟨L,linear⟩ := records 1 (by decide)
  refine ⟨B+B^12+N+M+L,fun n hn m att maxima => ?_⟩
  have nm := (record_size att maxima).1
  obtain ⟨b,hb,ub,low,h⟩ := fill n (by omega) m att maxima
  have twice' : m ≤ 2*n := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp att
    simpa only [one_mul,show (1:ℕ)+1=2 by decide] using linear n (by omega) i (mem_Ioc.mp hi).2
  have r := strip n (by omega) b (nm.trans ub) (by omega)
  let t := m-b^11
  let V := (Ioc 0 n).image a
  have lower : 2*D*(Ioc n t \ V).card ≤ n.primeCounting := by
    by_cases long : n+B ≤ t
    · have f := h n t long le_rfl
      have c := cap n (by omega) m att
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [←mul_assoc,mul_comm K]
      exact f.trans (by unfold t;omega)
    have tiny : (Ioc n t \ V).card ≤ B :=
      (card_le_card sdiff_subset).trans (by rw [Nat.card_Ioc];omega)
    have large : B ≤ b := le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0)
      (by omega) ((show B^12 ≤ n by omega).trans (nm.trans ub))
    exact (Nat.mul_le_mul_left (2*D) (tiny.trans (large.trans (Nat.le_self_pow (by decide) b)))).trans r
  have count : (Ioc n m \ V).card ≤ (Ioc n t \ V).card + b^11 := by
    have sub : Ioc n m \ V ⊆ (Ioc n t \ V) ∪ Ioc t m := by
      intro x hx
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_sdiff.mp hx).1
      rcases le_or_gt x t with p|p
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨lo,p⟩,(mem_sdiff.mp hx).2⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨p,hi⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (by rw [Nat.card_Ioc];unfold t;omega) _))
  have v := Nat.mul_le_mul_left D count
  rw [Nat.mul_add] at v
  rw [Nat.mul_assoc] at lower r
  change D * (Ioc n m \ V).card ≤ _
  omega

/-- The unavoidable prime holes are separate from every semiprime row.
This estimate has no inactivity assumption. -/
theorem prime_and_row {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 0 < d) :
    ∃ N, ∀ n ≥ N, let X := Ioc 0 n \ (Ioc 0 n).image a
      n.primeCounting + (X ∩ ((n/p).primesLE.image (p * ·))).card ≤
      X.card + ((d+1)*n/(d*2)).primeCounting := by
  obtain ⟨N,upper⟩ := records d hd
  refine ⟨N+4*d,fun n hn => ?_⟩
  let x := (d+1)*n/(d*2)
  let P := n.primesLE \ x.primesLE
  let X := Ioc 0 n \ (Ioc 0 n).image a
  let Q := X ∩ ((n/p).primesLE.image (p * ·))
  have xl : 2 ≤ x := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show 2*(d*2) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have pr (v) (h : v ∈ P) : v ≤ n ∧ v.Prime ∧ x < v := by
    obtain ⟨a1,a2⟩ := mem_sdiff.mp h
    obtain ⟨l,q⟩ := Nat.mem_primesLE.mp a1
    exact ⟨l,q,lt_of_not_ge fun y => a2 (Nat.mem_primesLE.mpr ⟨y,q⟩)⟩
  have sub : P ⊆ X := by
    intro v hv
    obtain ⟨l,q,gt⟩ := pr v hv
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨q.pos,l⟩,?_⟩
    intro used
    obtain ⟨i,hi,eq⟩ := mem_image.mp used
    obtain ⟨j,bound,low⟩ := prior_prime q (by omega) (mem_Ioc.mp hi).1 eq
    apply gt.not_ge
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm v,mul_assoc]
    exact (Nat.mul_le_mul_left d low).trans
      (upper n (by omega) j (bound.le.trans (mem_Ioc.mp hi).2))
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro v hv hq
    obtain ⟨q,primeq,rfl⟩ := mem_image.mp (mem_inter.mp hq).2
    have pq := (Nat.mem_primesLE.mp primeq).2
    have vp := (pr _ hv).2.1
    have eq := ((Nat.dvd_prime vp).mp (dvd_mul_right p q)).resolve_left hp.ne_one
    have t := Nat.mul_lt_mul_of_pos_left pq.one_lt hp.pos
    rw [mul_one] at t
    exact t.ne eq
  have a1 := card_le_card (union_subset sub (show Q ⊆ X from inter_subset_left))
  rw [card_union_of_disjoint dis] at a1
  have a2 := card_le_card_sdiff_add_card (s:=n.primesLE) (t:=x.primesLE)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at a2
  change n.primeCounting + Q.card ≤ X.card + x.primeCounting
  unfold P at a1
  omega

/-- Count two disjoint intervals of forced omissions in the first n terms,
one consisting of primes and the other of products of two primes. -/
theorem obstruction {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) (d : ℕ) (hd : 0 < d) :
    ∃ n₀, ∀ n ≥ n₀,
    n.primeCounting + (n/p).primeCounting ≤
      (Ioc 0 n \ (Ioc 0 n).image a).card +
      ((d+1)*n / (d*2)).primeCounting + ((d+1)*n / (d*(p+1))).primeCounting := by
  obtain ⟨n₁,max_estimate⟩ := records d hd
  let u := (range (N+4)).sup a
  refine ⟨n₁+4*d+u*(d*(p+1)),fun n hn => ?_⟩
  let X := (d+1)*n/(d*2)
  let Y := (d+1)*n/(d*(p+1))
  let P := Nat.primesLE n \ Nat.primesLE X
  let Q := Nat.primesLE (n/p) \ Nat.primesLE Y
  let f : ℕ → ℕ := fun q => p*q
  have hx : 2 ≤ X := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show 2*(d*2) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hy : u ≤ Y := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (show u*(d*(p+1)) ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have dp (q) (h : q ∈ P) : q ≤ n ∧ q.Prime ∧ X < q := by
    simp only [P,mem_sdiff,Nat.mem_primesLE] at h
    exact ⟨h.1.1,h.1.2,lt_of_not_ge (fun l => h.2 ⟨l,h.1.2⟩)⟩
  have dq (q) (h : q ∈ Q) : p*q ≤ n ∧ q.Prime ∧ Y < q := by
    simp only [Q,mem_sdiff,Nat.mem_primesLE] at h
    exact ⟨by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp.pos).mp h.1.1,
      h.1.2,lt_of_not_ge (fun l => h.2 ⟨l,h.1.2⟩)⟩
  have disj : Disjoint P (Q.image f) := by
    apply disjoint_left.mpr
    intro v h1 h2
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h2
    obtain ⟨_,pr,_⟩ := dp _ h1
    have eq := ((Nat.dvd_prime pr).mp (dvd_mul_right p q)).resolve_left hp.ne_one
    have lt := (Nat.mul_lt_mul_left hp.pos).mpr (dq q hq).2.1.one_lt
    rw [mul_one] at lt
    exact lt.ne eq
  have b := max_estimate n (by omega)
  have sub : P ∪ Q.image f ⊆ (Ioc 0 n \ (Ioc 0 n).image a) := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨le,pr,low⟩ := dp _ h
      refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pr.pos,le⟩,?_⟩
      intro used
      obtain ⟨i,hi,hit⟩ := mem_image.mp used
      obtain ⟨j,hj,jb⟩ := prior_prime pr (by omega) (mem_Ioc.mp hi).1 hit
      apply low.not_ge
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm v,mul_assoc]
      exact (Nat.mul_le_mul_left d jb).trans (b j (hj.le.trans (mem_Ioc.mp hi).2))
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨le,pr,low⟩ := dq _ hq
      refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos pr.pos,le⟩,?_⟩
      intro used
      obtain ⟨i,hi,hit⟩ := mem_image.mp used
      change a i=p*q at hit
      have far : N+4 ≤ i := by
        by_contra! small
        have up : a i ≤ u := le_sup (f:=a) (mem_range.mpr small)
        exact low.not_ge ((Nat.le_mul_of_pos_left q hp.pos).trans (hit.ge.trans (up.trans hy)))
      obtain ⟨j,hj,jb⟩ := prior_pair off hp pr far hit
      apply low.not_ge
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm q,mul_assoc]
      exact (Nat.mul_le_mul_left d jb).trans (b j (hj.le.trans (mem_Ioc.mp hi).2))
  have inj : Function.Injective f := fun _ _ => Nat.eq_of_mul_eq_mul_left hp.pos
  have total := card_le_card sub
  rw [card_union_of_disjoint disj,card_image_of_injective _ inj] at total
  have a1 := card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Nat.primesLE X)
  have a2 := card_le_card_sdiff_add_card (s:=Nat.primesLE (n/p)) (t:=Nat.primesLE Y)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at a1 a2
  change n.primeCounting + (n/p).primeCounting ≤ _ + X.primeCounting + Y.primeCounting
  unfold P Q at total
  omega

end Recur

open Finset Filter Topology OMA.S_oeis_a352976

/-- For each fixed prime p, arbitrarily late prefixes have arbitrarily
small share of semiprimes p*q among their missing values through n. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
    let X := Ioc 0 n \ (Ioc 0 n).image a
    ((X ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) ≤ ε*X.card

/-- The standard fixed-scale ratio consequence of the prime number theorem. -/
def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v →
  Tendsto (fun n : ℕ => ((u*n/v).primeCounting : ℝ) / n.primeCounting)
    atTop (𝓝 ((u:ℝ) / v))

theorem semiprime_density (ratios : H2) {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) :
    ∀ᶠ n : ℕ in atTop, let X := Ioc 0 n \ (Ioc 0 n).image a
    (1/(2*(p:ℝ)*(p+1)))*n.primeCounting <
      ((X ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) := by
  let d := 4*p
  have hd : 0 < d := Nat.mul_pos (by decide) hp.pos
  have diff : 1/(2*(p:ℝ)*(p+1)) < 1/(p:ℝ) - ((d:ℝ)+1)/(d*(p+1)) := by
    have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
    unfold d
    push_cast
    field_simp
    linarith
  have t := (ratios 1 p one_pos hp.pos).sub
    (ratios (d+1) (d*(p+1)) (by omega) (by positivity))
  simp only [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_add] at t
  obtain ⟨M,count⟩ := Recur.missing_row hp off d hd
  filter_upwards [t.eventually (lt_mem_nhds diff),eventually_ge_atTop M,
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n h hn hpi
  have pos : (0:ℝ) < n.primeCounting := by exact_mod_cast hpi
  have lower : 1/(2*(p:ℝ)*(p+1)) <
      ((n/p).primeCounting:ℝ) / n.primeCounting -
      (((d+1)*n/(d*(p+1))).primeCounting:ℝ) / n.primeCounting := h
  rw [← sub_div,lt_div_iff₀ pos] at lower
  have total : ((n/p).primeCounting:ℝ) ≤
      (((Ioc 0 n \ (Ioc 0 n).image a) ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) +
      ((d+1)*n/(d*(p+1))).primeCounting := by exact_mod_cast count n hn
  dsimp only
  linarith only [lower,total]

/-- Fixed semiprime rows cannot be negligible for an inactive prime.
No hypothesis is needed on the distribution of the other holes. -/
theorem persistent (ratios : H2) {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬ p ∣ max (a j) (a (j+1))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, ∀ n ≥ K, let X := Ioc 0 n \ (Ioc 0 n).image a
      ε*X.card < ((X ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) := by
  obtain ⟨C,M,pos,cap⟩ := Recur.top_holes
  have pp := hp.pos
  let d := 1/(2*(p:ℝ)*(p+1))
  have dp : 0 < d := by dsimp [d];positivity
  refine ⟨d/C,by positivity,eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop M,semiprime_density ratios hp off] with n hn h
  refine lt_of_le_of_lt ?_ h
  apply (mul_le_mul_of_nonneg_left (cap n hn) (div_pos dp pos).le).trans
  rw [←mul_assoc,div_mul_cancel₀ _ pos.ne']

theorem everywhere (thin : H1) (ratios : H2) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∃ i ≥ k, p ∣ max (a i) (a (i+1)) := by
  by_contra! off
  obtain ⟨ε,he,N,h⟩ := persistent ratios hp off
  obtain ⟨n,hn,h'⟩ := thin p hp ε he N
  exact (h n hn).not_ge h'

/-- A uniform asymptotic lower bound from prime holes, with room to
count the missing semiprimes from any prescribed row separately. -/
theorem half_lower (ratios : H2) (p : ℕ) (hp : p.Prime)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ N, ∀ n ≥ N, let X := Ioc 0 n \ (Ioc 0 n).image a
      (1/2-ε)*n.primeCounting + ((X ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) ≤ X.card := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have dp : 0 < (d:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans hd
  have dn : 0 < d := by exact_mod_cast dp
  have room : ((d:ℝ)+1)/(d*2) < 1/2+ε := by
    rw [div_lt_iff₀ (by positivity)] at hd ⊢
    linarith only [hd]
  have t := ratios (d+1) (d*2) (by omega) (by positivity)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at t
  obtain ⟨N,hN⟩ := Recur.prime_and_row hp d dn
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, t.eventually (gt_mem_nhds room),
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n hn h hpi
  have pos : (0:ℝ) < n.primeCounting := by exact_mod_cast hpi
  have up : (((d+1)*n/(d*2)).primeCounting:ℝ) / n.primeCounting < 1/2+ε := h
  rw [div_lt_iff₀ pos] at up
  have lower : (n.primeCounting:ℝ) +
      (((Ioc 0 n \ (Ioc 0 n).image a) ∩ ((n/p).primesLE.image (p * ·))).card:ℝ) ≤
      (Ioc 0 n \ (Ioc 0 n).image a).card + (((d+1)*n/(d*2)).primeCounting:ℝ) :=
    by exact_mod_cast hN n hn
  dsimp only
  linarith only [up,lower]

/-- The former half-constant condition implies the semiprime condition.
Thus a proof of that earlier estimate remains sufficient. -/
theorem of_half (ratios : H2)
    (small : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      ((Ioc 0 n \ (Ioc 0 n).image a).card : ℝ) / n.primeCounting < 1/2 + ε) : H1 := by
  intro p hp ε he K
  let δ := min (1/4) (ε/8)
  have dp : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N,lower⟩ := half_lower ratios p hp δ dp
  obtain ⟨M,prime⟩ := eventually_atTop.mp
      (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1))
  obtain ⟨n,hn,c⟩ := small δ dp (K+N+M)
  have pos : (0:ℝ) < n.primeCounting := by
    exact_mod_cast (show 0 < n.primeCounting from prime n (by omega))
  rw [div_lt_iff₀ pos] at c
  let X := Ioc 0 n \ (Ioc 0 n).image a
  let f := ((X ∩ ((n/p).primesLE.image (p * ·))).card:ℝ)
  have low : (1/2-δ)*n.primeCounting + f ≤ X.card := lower n (by omega)
  have a1 : δ ≤ 1/4 := min_le_left _ _
  have a2 : δ ≤ ε/8 := min_le_right _ _
  have fn : 0 ≤ f := by unfold f; positivity
  have l : (n.primeCounting:ℝ) ≤ 4*X.card := by
    linarith only [low,fn,mul_le_mul_of_nonneg_right a1 pos.le]
  refine ⟨n,by omega,?_⟩
  change f ≤ ε*X.card
  change (X.card:ℝ) < (1/2+δ)*n.primeCounting at c
  linarith only [low,c,mul_le_mul_of_nonneg_right a2 pos.le,
    mul_le_mul_of_nonneg_left l he.le]

lemma room {p d : ℕ} (hp : 0 < p) (dval : d = 4*(p+1)^2) :
    (1:ℝ)/2 < 1 + 1/(p:ℝ) - ((d:ℝ)+1)/(d*2) - ((d:ℝ)+1)/(d*(p+1)) := by
  subst d
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  push_cast
  field_simp
  nlinarith [sq_nonneg (p:ℝ)]

/-- The loss from any inactive p is bounded away from zero on the scale
of the prime count. In particular the obstruction cannot be confined to
a sparse subsequence of prefix lengths. -/
theorem excess (ratios : H2) {p N : ℕ} (hp : p.Prime)
    (off : ∀ j ≥ N, ¬p ∣ max (a j) (a (j+1))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀, ∀ n ≥ n₀, 1/2 + ε <
      ((Ioc 0 n \ (Ioc 0 n).image a).card : ℝ) / n.primeCounting := by
  let d := 4*(p+1)^2
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (1:ℝ) + 1/(p:ℝ) - ((d:ℝ)+1)/(d*2) - ((d:ℝ)+1)/(d*(p+1))
  have big : 1/2 < c := room hp.pos rfl
  let ε := (c-1/2)/2
  have he : 1/2+ε < c := by dsimp [ε];linarith
  refine ⟨ε,by dsimp [ε];linarith,?_⟩
  have cc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have u := cc.add (ratios 1 p (by decide) hp.pos)
  have t := (u.sub (ratios (d+1) (d*2) (by omega) (by positivity))).sub
    (ratios (d+1) (d*(p+1)) (by omega) (by positivity))
  simp only [Nat.cast_one,one_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at t
  obtain ⟨M,hM⟩ := Recur.obstruction hp off d hd
  apply eventually_atTop.1
  filter_upwards [t.eventually (lt_mem_nhds he), eventually_ge_atTop M,
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n h hn hpi
  have pos : (0:ℝ) < n.primeCounting := by exact_mod_cast hpi
  have count : (n.primeCounting:ℝ) + (n/p).primeCounting ≤
      ((Ioc 0 n \ (Ioc 0 n).image a).card:ℝ) + ((d+1)*n/(d*2)).primeCounting +
      ((d+1)*n/(d*(p+1))).primeCounting := by exact_mod_cast hM n hn
  refine lt_of_lt_of_le h ?_
  rw [←div_self pos.ne',←add_div,←sub_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [count]) pos.le

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H2 := by
  intro thin ratios _ p hp _ N
  exact everywhere thin ratios p hp N

end OMA.R_oeis_a352976_R1_H2_R1
