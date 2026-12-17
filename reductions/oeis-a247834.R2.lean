import OMAStatements.S_oeis_a247834

/-!
For a prime p, the class of p³ is π(⌊√(p³)⌋) − π(p−1). H1 asks for a prime
between the square roots of p³ and p²q, where q is the next prime. H2 says
that at least two primes lie between the square roots of consecutive prime
cubes. Together they dispose of every larger
candidate by comparing its least prime factor with p. The cases 2 and 3 are
proved directly.

H3 asks for a larger three-prime product only for numbers with at least four
prime factors in an explicit finite window. The lower end is already a class
member, and Chebyshev's bound gives the upper end. The three conditions are
necessary as well as sufficient, as proved below.
-/

namespace OMA.R_oeis_a247834_R2
open Finset OMA.S_oeis_a247834

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting < (p^2*q).sqrt.primeCounting

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

def H3 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → m ∈ candidates k → (k.nth Nat.Prime)^2-1 ≤ m →
    m < max (64^7) (64*k^3) → 4 ≤ m.primeFactorsList.length →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≤ b ∧ b ≤ c ∧
      m < a*b*c ∧ a*b*c ∈ candidates k

/-- A dyadic lower bound on the number of primes, from the binomial-coefficient
lower bound for Chebyshev's function and its upper bound by pi(x) log(x). -/
theorem count_dyadic (h : ℕ) :
    2^h ≤ h+1 + h*(2^h).primeCounting := by
  have lo := Chebyshev.psi_ge (2^h)
  have hi := Chebyshev.psi_le_primeCounting_mul_log (2^h)
  have hlog : Real.log ((2^h : ℕ) : ℝ) = (h : ℝ)*Real.log 2 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h1 : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have extra : Real.log (((2^h : ℕ) : ℝ)+1) ≤ ((h:ℝ)+1)*Real.log 2 := by
    calc Real.log (((2^h : ℕ) : ℝ)+1) ≤ Real.log ((2:ℝ)^(h+1)) := by
          apply Real.log_le_log (by positivity)
          push_cast
          rw [pow_succ]
          linarith
      _ = ((h:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  rw [hlog] at hi
  have comb : ((2^h : ℕ) : ℝ)*Real.log 2 ≤
      (((h+1+h*(2^h).primeCounting : ℕ) : ℝ))*Real.log 2 := by
    push_cast
    push_cast at lo hi extra
    nlinarith [lo,hi,extra]
  exact_mod_cast (le_of_mul_le_mul_right comb (Real.log_pos (by norm_num : (1:ℝ)<2)))

/-- A non-semiprime composite is at least the cube of its least prime factor. -/
theorem minFac_cube {m : ℕ} (hm : 1 < m) (hnp : ¬m.Prime)
    (hn2 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) : m.minFac^3 ≤ m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, hu⟩ := Nat.minFac_dvd m
  change m = p*u at hu
  have hu2 : 2≤u := by
    by_contra! h
    rcases (show u=0 ∨ u=1 by omega) with he|he
    · simp [he] at hu; omega
    · simp [he] at hu; exact hnp (hu ▸ hp)
  have hcomp : ¬u.Prime := fun h => hn2 ⟨p,u,hp,h,hu⟩
  have huD : u ∣ m := hu ▸ dvd_mul_left u p
  have hv : p ≤ u.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u≠1)).two_le
    ((Nat.minFac_dvd u).trans huD)
  have hs := (Nat.pow_le_pow_left hv 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  calc m.minFac^3 = p*p^2 := by change p^3 = _; ring
    _ ≤ p*u := Nat.mul_le_mul_left _ hs
    _ = m := hu.symm

/-- Splitting the primes below the square root at the least prime factor. -/
theorem count_le_rank_add (m k : ℕ)
    (hk : ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card=k) :
    m.sqrt.primeCounting ≤ k+m.minFac := by
  let s := Nat.primesLE m.sqrt
  have hsub : (s.filter fun p => ¬ m.minFac≤p) ⊆ range m.minFac := by
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hn : (s.filter fun p => ¬m.minFac≤p).card ≤ m.minFac := by
    simpa only [card_range] using card_le_card hsub
  have hsplit := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  have hpos : (s.filter fun p => m.minFac≤p).card = k := hk
  rw [←Nat.primesLE_card_eq_primeCounting]
  change s.card ≤ _
  omega

lemma power_dominates_linear (a : ℕ) (ha : 7 ≤ a) : 15*a+4 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

/-- The height bin [8^a,8^(a+1)) controls both the prime count and the least factor. -/
theorem height_bound {k m a : ℕ} (hm : m ∈ candidates k)
    (low : 8^a ≤ m.sqrt) (high : m.sqrt < 8^(a+1)) (ha : 7 ≤ a) : 4^a ≤ k := by
  obtain ⟨hm1,hnp,_,rank,hn2⟩ := hm
  have hs := minFac_cube hm1 hnp hn2
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le
    (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=(4^(a+1))^3 := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2, pow_mul, ←pow_mul 4, Nat.mul_comm (a+1) 3, pow_mul]
    norm_num
  have hs' : m.minFac < 4^(a+1) :=
    (Nat.pow_lt_pow_iff_left (by decide)).mp (hs.trans_lt (by simpa only [eqs] using upper))
  have h8 : (2:ℕ)^(3*a)=8^a := by rw [pow_mul]; norm_num
  have cnt := count_dyadic (3*a)
  rw [h8] at cnt
  have bound := (Nat.monotone_primeCounting low).trans (count_le_rank_add m k rank)
  have hc := cnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*a) bound) _)
  by_contra! hk
  rw [pow_succ] at hs'
  have h8' : (8:ℕ)^a=2^a*4^a := by rw [←mul_pow]; norm_num
  rw [h8'] at hc
  have hg := Nat.mul_le_mul_right (4^a) (power_dominates_linear a ha)
  have hpos : 0 < (4:ℕ)^a := by positivity
  have last : k + m.minFac ≤ 5*4^a-1 := by omega
  have hu := Nat.mul_le_mul_left (3*a) last
  have cancel : 5*4^a-1+1=5*4^a := by omega
  nlinarith [hc, hg, hu, congrArg (3*a * ·) cancel]


/-- Every eligible m in class k is below an explicit cubic bound in k. -/
theorem candidate_lt_cap {k m : ℕ} (hm : m ∈ candidates k) : m < max (64^7) (64*k^3) := by
  let a := Nat.log 8 m.sqrt
  have hm1 := hm.1
  have hy : 0 < m.sqrt := by
    apply lt_of_lt_of_le (by decide : 0 < 1)
    apply Nat.le_sqrt'.2
    omega
  have low : 8^a ≤ m.sqrt := Nat.pow_log_le_self _ hy.ne'
  have high : m.sqrt < 8^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le
    (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=64^(a+1) := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2, pow_mul]; norm_num
  rw [eqs] at upper
  by_cases small : a < 7
  · exact upper.trans_le ((Nat.pow_le_pow_right (by decide : 0<64) small).trans (le_max_left _ _))
  · have hk := height_bound hm low high (by omega)
    have eq' : (64:ℕ)^(a+1)=64*(4^a)^3 := by
      rw [pow_succ, ←pow_mul, Nat.mul_comm a 3, pow_mul]; ring
    rw [eq'] at upper
    exact upper.trans_le ((Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hk 3)).trans (le_max_right _ _))

/-- The largest even member in class k is one less than the square of its
next prime. In particular every positive class is nonempty. -/
theorem even_member {k : ℕ} (hk : 1≤k) :
    (k.nth Nat.Prime)^2-1 ∈ candidates k := by
  let q := k.nth Nat.Prime
  have hq : q.Prime := Nat.prime_nth_prime k
  have h3 : 3≤q := by
    change 3 ≤ Nat.nth Nat.Prime k
    rw [←Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  have hs : 1≤q^2 := Nat.one_le_pow _ _ (by omega)
  have identity : q^2-1 = (q-1)*(q+1) := by
    have h1 := Nat.sub_add_cancel (show 1≤q by omega)
    have h2 := Nat.sub_add_cancel hs
    nlinarith [congrArg (· * (q+1)) h1]
  have hd2 : 2 ∣ q^2-1 := by
    rw [identity]
    exact dvd_mul_of_dvd_left (show 2 ∣ q-1 from ⟨t,by omega⟩) _
  have hmin := (Nat.minFac_eq_two_iff _).2 hd2
  have root : (q^2-1).sqrt=q-1 := by
    have hlow : q-1≤(q^2-1).sqrt := Nat.le_sqrt'.2 (by
      have hh := Nat.sub_add_cancel (show 1≤q by omega)
      nlinarith [congrArg (· ^ 2) hh, Nat.sub_add_cancel hs])
    have hhigh : (q^2-1).sqrt<q := Nat.sqrt_lt'.2 (by omega)
    omega
  have hnot : ¬ (q^2-1).Prime := by
    rw [identity]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hm : 1 < q^2-1 := by nlinarith [Nat.sub_add_cancel hs]
  refine ⟨hm,hnot,by rw [hmin,root]; omega,?_,?_⟩
  · rw [root,hmin]
    have eqs : ((Nat.primesLE (q-1)).filter fun p => 2≤p) = Nat.primesLE (q-1) := by
      apply filter_true_of_mem
      exact fun _ hp => (Nat.mem_primesLE.mp hp).2.two_le
    rw [eqs,Nat.primesLE_card_eq_primeCounting,Nat.primeCounting_sub_one]
    exact Nat.primeCounting'_nth_eq k
  · rintro ⟨a,b,ha,hb,eqn⟩
    have h2d : 2 ∣ a*b := eqn ▸ hd2
    have ea : a=2 ∨ b=2 := by
      rcases Nat.prime_two.dvd_mul.mp h2d with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp h).symm
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp h).symm
    have hprod : q^2-1 = 2*(t*(q+1)) := by
      rw [identity]
      have ht' : q-1=2*t := by omega
      rw [ht']; ring
    have ht0 : 0<t := by omega
    have hne : ¬ (t*(q+1)).Prime := by
      by_cases h1 : t=1
      · subst t
        simp at ht
        rw [one_mul]
        have heven : 2∣q+1 := ⟨2, by omega⟩
        intro hprime
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp heven
        omega
      · exact Nat.not_prime_mul h1 (by omega)
    rcases ea with rfl|rfl
    · have h := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (eqn.symm.trans hprod)
      exact hne (h ▸ hb)
    · rw [Nat.mul_comm a 2] at eqn
      have h := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (eqn.symm.trans hprod)
      exact hne (h ▸ ha)

theorem rank_eq {m : ℕ} (h : m.minFac≤ m.sqrt) :
    ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card =
      m.sqrt.primeCounting-(m.minFac-1).primeCounting := by
  let s := Nat.primesLE m.sqrt
  have left : (s.filter fun p => ¬ m.minFac≤p) = Nat.primesBelow m.minFac := by
    ext p
    simp only [s,mem_filter,Nat.mem_primesLE,Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_,hp⟩,hn⟩
      exact ⟨lt_of_not_ge hn,hp⟩
    · rintro ⟨hn,hp⟩
      exact ⟨⟨hn.le.trans h,hp⟩,not_le.mpr hn⟩
  have both := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  rw [left,Nat.primesBelow_card_eq_primeCounting'] at both
  rw [Nat.primeCounting_sub_one]
  change (s.filter _).card = m.sqrt.primeCounting - m.minFac.primeCounting'
  have right : s.card = m.sqrt.primeCounting := Nat.primesLE_card_eq_primeCounting _
  omega

theorem semiprime_iff {m : ℕ} (hm : 1 < m) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) ↔ (m/m.minFac).Prime := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hd : (p*q).minFac.Prime := Nat.minFac_prime (by
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      nlinarith)
    rcases hd.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hd hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
      exact hq
    · rw [(Nat.prime_dvd_prime_iff_eq hd hq).mp h,Nat.mul_div_cancel _ hq.pos]
      exact hp
  · intro h
    exact ⟨m.minFac,m/m.minFac,Nat.minFac_prime (by omega), h, by
      rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.minFac_dvd _)]⟩

theorem class_positive {m k : ℕ} (hm : m ∈ candidates k) : 1≤k := by
  rw [←hm.2.2.2.1]
  apply card_pos.mpr
  exact ⟨m.minFac,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hm.2.2.1,
    Nat.minFac_prime (by have h := hm.1; omega)⟩,le_rfl⟩⟩

theorem cube_minimum {p : ℕ} (hp : p.Prime) : (p^3).minFac=p := by
  have hpbig : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
  have hl := Nat.minFac_prime (show p^3≠1 by omega)
  exact (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow (Nat.minFac_dvd _))

theorem cube_class {p : ℕ} (hp : p.Prime) :
    p^3 ∈ candidates ((p^3).sqrt.primeCounting-(p-1).primeCounting) := by
  have big : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
  have sq : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have lo := cube_minimum hp
  have comp : ¬(p^3).Prime := by
    rw [pow_succ]
    exact Nat.not_prime_mul sq.ne' hp.ne_one
  have root : (p^3).minFac ≤ (p^3).sqrt := by
    rw [lo]
    exact Nat.le_sqrt'.2 (Nat.pow_le_pow_right hp.pos (by decide : 2≤3))
  refine ⟨big,comp,root,(rank_eq root).trans (by rw [lo]),?_⟩
  rw [semiprime_iff big,lo,pow_succ,Nat.mul_div_cancel _ hp.pos,pow_two]
  exact Nat.not_prime_mul hp.ne_one hp.ne_one

theorem count_before_lt {s p : ℕ} (hs : s.Prime) (h : s<p) :
    (s-1).primeCounting < (p-1).primeCounting := by
  rw [Nat.primeCounting_sub_one,Nat.primeCounting_sub_one]
  exact (Nat.count_lt_count_succ_iff.2 hs).trans_le (Nat.monotone_primeCounting' h)

lemma next_prime_bounded {p : ℕ} (hp : p.Prime) :
    ∃ q, q.Prime ∧ p<q ∧ q≤p^2 ∧ ∀ r, r.Prime → p<r → q≤r := by
  obtain ⟨r,hr,hpr,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  let existsQ : ∃ q : ℕ, q.Prime ∧ p<q := ⟨r,hr,hpr⟩
  obtain ⟨prime,large⟩ := Nat.find_spec existsQ
  refine ⟨Nat.find existsQ,prime,large,?_,fun x hx hx' => Nat.find_min' existsQ ⟨hx,hx'⟩⟩
  exact (Nat.find_min' existsQ ⟨hr,hpr⟩).trans (hr2.trans (by nlinarith [Nat.mul_le_mul_right p hp.two_le]))

/-- At a fixed least factor p, the first possible non-semiprime after p³ is p²q,
where q is the next prime. -/
theorem next_at_fixed_factor {n k p q : ℕ} (hm : n ∈ candidates k) (hp : n.minFac=p)
    (qsmall : q≤p^2) (next : ∀ r, r.Prime → p<r → q≤r) (large : p^3<n) : p^2*q≤n := by
  have hn := hm.1
  have pr : p.Prime := hp ▸ Nat.minFac_prime (by omega : n≠1)
  obtain ⟨u,hu⟩ := Nat.minFac_dvd n
  rw [hp] at hu
  have pu : p^2 < u := by
    have eqp : p^3 = p*p^2 := by ring
    rw [eqp,hu] at large
    exact Nat.lt_of_mul_lt_mul_left large
  have us : 1<u := (one_lt_pow₀ pr.one_lt (by decide : (2:ℕ)≠0)).trans pu
  have uc : ¬u.Prime := fun h => hm.2.2.2.2 ⟨p,u,pr,h,hu⟩
  let b := u.minFac
  have bp : b.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v,hv⟩ := Nat.minFac_dvd u
  change u=b*v at hv
  have ud : u ∣ n := hu ▸ dvd_mul_left u p
  have bv : b ≤ v := by
    have bs := Nat.minFac_sq_le_self (by omega : 0<u) uc
    change b^2 ≤ u at bs
    rw [pow_two,hv] at bs
    exact Nat.le_of_mul_le_mul_left bs bp.pos
  have pb : p ≤ b := hp ▸ Nat.minFac_le_of_dvd bp.two_le ((Nat.minFac_dvd u).trans ud)
  have pv : p < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul (bv.trans bad) bad
    rw [←hv,←pow_two] at cmp
    omega
  have vd : v ∣ n := (show v ∣ u from hv ▸ dvd_mul_left v b).trans ud
  have qv : q ≤ v := by
    by_cases vp : v.Prime
    · exact next v vp pv
    · have vbig : 1<v := pr.one_lt.trans pv
      have vl : p ≤ v.minFac := hp ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        ((Nat.minFac_dvd v).trans vd)
      exact qsmall.trans ((Nat.pow_le_pow_left vl 2).trans (Nat.minFac_sq_le_self (by omega : 0<v) vp))
  rw [hu,hv,pow_two]
  nlinarith [Nat.mul_le_mul_left p (Nat.mul_le_mul pb qv)]

theorem cube_occurs_of_prime_counts
    (gap : ∀ p q : ℕ, p.Prime → q.Prime → 5≤p → p<q →
      (∀ r, r.Prime → p<r → q≤r) → (p^3).sqrt.primeCounting < (p^2*q).sqrt.primeCounting)
    (order : ∀ p s : ℕ, p.Prime → s.Prime → 5≤p → p<s →
      (p^3).sqrt.primeCounting-(p-1).primeCounting < (s^3).sqrt.primeCounting-(s-1).primeCounting)
    {p : ℕ} (hp : p.Prime) (h5 : 5≤p) : occurs (p^3) := by
  have cube := cube_class hp
  refine ⟨_,class_positive cube,cube,?_⟩
  intro n hn
  by_contra! large
  let s := n.minFac
  have sp : s.Prime := Nat.minFac_prime (by have h := hn.1; omega)
  have ranking := (rank_eq hn.2.2.1).symm.trans hn.2.2.2.1
  change n.sqrt.primeCounting-(s-1).primeCounting = (p^3).sqrt.primeCounting-(p-1).primeCounting at ranking
  have proot := cube.2.2.1
  rw [cube_minimum hp] at proot
  have base := Nat.monotone_primeCounting (show p-1 ≤ (p^3).sqrt by omega)
  have monotone := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt large.le)
  rcases lt_trichotomy s p with low|equal|high
  · have strict := count_before_lt sp low
    omega
  · obtain ⟨q,qp,qbig,qsmall,qnext⟩ := next_prime_bounded hp
    have big := next_at_fixed_factor hn equal qsmall qnext large
    have beyond := (gap p q hp qp h5 qbig qnext).trans_le
      (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt big))
    rw [equal] at ranking
    omega
  · have s3 : s^3 ≤ n := minFac_cube hn.1 hn.2.1 hn.2.2.2.2
    have sm := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt s3)
    have cmp := order p s hp sp h5 high
    omega

private lemma rank_one_gap {m q : ℕ} (hm : m ∈ candidates 1) (hq : q.Prime)
    (bigger : m.minFac < q) (upper : q ≤ m.sqrt) : False := by
  let f := (Nat.primesLE m.sqrt).filter (fun t => m.minFac≤t)
  have a : m.minFac ∈ f := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hm.2.2.1,
    Nat.minFac_prime (by have h := hm.1; omega)⟩,le_rfl⟩
  have b : q ∈ f := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨upper,hq⟩,bigger.le⟩
  exact bigger.ne (card_le_one_iff.mp hm.2.2.2.1.le a b)

theorem smallest_class : IsGreatest (candidates 1) 8 := by
  have eight := cube_class Nat.prime_two
  have eq : (2^3:ℕ).sqrt.primeCounting-(2-1:ℕ).primeCounting=1 := by decide +kernel
  rw [eq] at eight
  refine ⟨eight,?_⟩
  intro m hm
  by_contra! hi
  let p := m.minFac
  have pr : p.Prime := Nat.minFac_prime (by have h := hm.1; omega)
  have cube := minFac_cube hm.1 hm.2.1 hm.2.2.2.2
  change p^3 ≤ m at cube
  have small : p<4 := by
    by_contra! large
    obtain ⟨q,hq,hpq,hu⟩ := Nat.exists_prime_lt_and_le_two_mul p pr.ne_zero
    have hs : q^2 ≤ p^3 := (Nat.pow_le_pow_left hu 2).trans (by nlinarith [Nat.mul_le_mul_right (p^2) large])
    exact rank_one_gap hm hq hpq (Nat.le_sqrt'.2 (hs.trans cube))
  have lower := pr.two_le
  rcases (show p=2 ∨ p=3 by omega) with e|e
  · apply rank_one_gap (q:=3) hm Nat.prime_three (by change p<3; omega)
    apply Nat.le_sqrt'.2
    omega
  · apply rank_one_gap (q:=5) hm (by decide) (by change p<5; omega)
    apply Nat.le_sqrt'.2
    rw [e] at cube
    omega

theorem cube_27_excluded : ¬ occurs (3^3) := by
  rintro ⟨k,hk,hg⟩
  have r := hg.1.2.2.2.1
  have concrete : ((Nat.primesLE (3^3:ℕ).sqrt).filter (fun p => (3^3:ℕ).minFac≤p)).card=2 := by decide +kernel
  have ek := r.symm.trans concrete
  rw [ek] at hg
  have member : 45 ∈ candidates 2 := by
    refine ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    rw [semiprime_iff (by decide : 1<45)]
    decide +kernel
  exact (by decide : ¬ (45≤3^3)) (hg.2 member)

theorem triple_or_four {m k : ℕ} (hm : m ∈ candidates k) :
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧ m=p*q*r) ∨
    4 ≤ m.primeFactorsList.length := by
  have hm1 := hm.1
  have prod := Nat.prod_primeFactorsList (show m≠0 by omega)
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  have primes : ∀ p ∈ m.primeFactorsList, p.Prime := fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  generalize e : m.primeFactorsList=L at prod sorted primes ⊢
  rcases L with _|⟨a,_|⟨b,_|⟨c,_|⟨d,tail⟩⟩⟩⟩
  · simp at prod; omega
  · have ap := primes a (by simp)
    simp at prod
    exact False.elim (hm.2.1 (prod ▸ ap))
  · have ap := primes a (by simp)
    have bp := primes b (by simp)
    simp at prod
    exact False.elim (hm.2.2.2.2 ⟨a,b,ap,bp,prod.symm⟩)
  · left
    have ap := primes a (by simp)
    have bp := primes b (by simp)
    have cp := primes c (by simp)
    have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
    refine ⟨a,b,c,ap,bp,cp,ab,bc,?_⟩
    simpa [Nat.mul_assoc] using prod.symm
  · right; simp

theorem triple_of_displacement
    (displace : ∀ k m : ℕ, 1≤k → m ∈ candidates k → (k.nth Nat.Prime)^2-1 ≤ m →
      m < max (64^7) (64*k^3) → 4 ≤ m.primeFactorsList.length →
      ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a≤b ∧ b≤c ∧ m<a*b*c ∧ a*b*c ∈ candidates k)
    {m : ℕ} (ho : occurs m) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧ m=p*q*r := by
  obtain ⟨k,hk,hg⟩ := ho
  rcases triple_or_four hg.1 with success|four
  · exact success
  obtain ⟨a,b,c,_,_,_,_,_,strict,mem⟩ := displace k m hk hg.1 (hg.2 (even_member hk))
    (candidate_lt_cap hg.1) four
  exact False.elim (strict.not_ge (hg.2 mem))

/-- Checking two primes between consecutive cube square roots controls all ordered cube classes. -/
theorem cube_order_of_adjacent_counts
    (step : ∀ p q : ℕ, p.Prime → q.Prime → 5≤p → p<q →
      (∀ r : ℕ, r.Prime → p<r → q≤r) → (p^3).sqrt.primeCounting+2 ≤ (q^3).sqrt.primeCounting)
    {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (h5 : 5≤p) (hps : p<s) :
    (p^3).sqrt.primeCounting-(p-1).primeCounting < (s^3).sqrt.primeCounting-(s-1).primeCounting := by
  let P (i : ℕ) := Nat.nth Nat.Prime i
  let K (i : ℕ) := ((P i)^3).sqrt.primeCounting-i
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have next (i : ℕ) : ∀ r : ℕ, r.Prime → P i<r → P (i+1)≤r := by
    intro r hr large
    have eql : P r.primeCounting'=r := Nat.nth_count hr
    rw [←eql] at large ⊢
    exact mono.monotone (mono.lt_iff_lt.mp large)
  have adjacent (i : ℕ) (low : 5≤P i) : K i < K (i+1) := by
    have pi := Nat.prime_nth_prime i
    have qi := Nat.prime_nth_prime (i+1)
    have enough := step (P i) (P (i+1)) pi qi low (mono (Nat.lt_succ_self _)) (next i)
    have root : P i ≤ ((P i)^3).sqrt := by
      apply Nat.le_sqrt'.2
      exact Nat.pow_le_pow_right pi.pos (by decide : 2≤3)
    have count₀ := Nat.monotone_primeCounting (show P i-1 ≤ ((P i)^3).sqrt by omega)
    rw [Nat.primeCounting_sub_one] at count₀
    have idx : (P i).primeCounting'=i := Nat.primeCounting'_nth_eq i
    dsimp only [K]
    omega
  let i := p.primeCounting'
  let j := s.primeCounting'
  have ei : P i=p := Nat.nth_count hp
  have ej : P j=s := Nat.nth_count hs
  have ij : i<j := mono.lt_iff_lt.mp (by rwa [ei,ej])
  have start : 5≤P i := ei ▸ h5
  have chain (t : ℕ) (hit : i+1≤t) : K i<K t := by
    induction t,hit using Nat.le_induction with
    | base => exact adjacent i start
    | succ t ht ih => exact ih.trans (adjacent t (start.trans (mono.monotone (by omega))))
  have result := chain j ij
  dsimp only [K] at result
  rw [ei,ej] at result
  rwa [Nat.primeCounting_sub_one,Nat.primeCounting_sub_one]

theorem cube_greatest_at_rank {p : ℕ} (hp : p.Prime) (h : occurs (p^3)) :
    IsGreatest (candidates ((p^3).sqrt.primeCounting-(p-1).primeCounting)) (p^3) := by
  obtain ⟨k,_,g⟩ := h
  have eq := g.1.2.2.2.1.symm.trans (cube_class hp).2.2.2.1
  exact eq ▸ g

lemma mixed_cube_class {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q) :
    p^2*q ∈ candidates ((p^2*q).sqrt.primeCounting-(p-1).primeCounting) := by
  let n := p^2*q
  have fac : n=p*(p*q) := by dsimp only [n]; ring
  have p2 := hp.two_le
  have q2 := hq.two_le
  have n1 : 1<n := by rw [fac]; nlinarith [Nat.mul_le_mul p2 q2, Nat.mul_le_mul p2 (Nat.mul_le_mul p2 q2)]
  have mp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := ⟨_,fac⟩
  have lo : n.minFac=p := by
    have bound := Nat.minFac_le_of_dvd hp.two_le pd
    have div := Nat.minFac_dvd n
    change n.minFac ∣ p^2*q at div
    rcases mp.dvd_mul.mp div with left|right
    · exact (Nat.prime_dvd_prime_iff_eq mp hp).mp (mp.dvd_of_dvd_pow left)
    · have e := (Nat.prime_dvd_prime_iff_eq mp hq).mp right
      omega
  have quotient : n/n.minFac=p*q := by rw [lo,fac,Nat.mul_div_cancel_left _ hp.pos]
  have comp : ¬n.Prime := by
    rw [fac]; exact Nat.not_prime_mul hp.ne_one (by nlinarith [Nat.mul_le_mul p2 q2])
  have root : n.minFac ≤ n.sqrt := by
    rw [lo]
    apply Nat.le_sqrt'.2
    exact Nat.le_mul_of_pos_right _ hq.pos
  exact ⟨n1,comp,root,(rank_eq root).trans (by rw [lo]),fun sem =>
    Nat.not_prime_mul hp.ne_one hq.ne_one (quotient ▸ (semiprime_iff n1).1 sem)⟩

/-- The same-least-factor gap is forced for every larger prime q once p³ occurs. -/
theorem first_gap_necessary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (ho : occurs (p^3)) : (p^3).sqrt.primeCounting < (p^2*q).sqrt.primeCounting := by
  have greater : p^3<p^2*q := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left pq (pow_pos hp.pos _)
  have weak := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt greater.le)
  by_contra! bad
  have same := le_antisymm bad weak
  have m := mixed_cube_class hp hq pq.le
  rw [same] at m
  exact greater.not_ge ((cube_greatest_at_rank hp ho).2 m)

lemma consecutive_index {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (next : ∀ r : ℕ, r.Prime → p<r → q≤r) : q.primeCounting'=p.primeCounting'+1 := by
  let P (j : ℕ) := Nat.nth Nat.Prime j
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have a : P p.primeCounting'=p := Nat.nth_count hp
  have b : P q.primeCounting'=q := Nat.nth_count hq
  have ab : p.primeCounting'<q.primeCounting' := mono.lt_iff_lt.mp (by rwa [a,b])
  have small : p < P (p.primeCounting'+1) := by
    calc p = P p.primeCounting' := a.symm
         _ < P (p.primeCounting'+1) := mono (Nat.lt_succ_self _)
  have large := next (P (p.primeCounting'+1)) (Nat.prime_nth_prime _) small
  rw [←b] at large
  exact le_antisymm (mono.le_iff_le.mp large) ab

/-- Two successive occurring cubes force two primes between their square roots. -/
theorem second_gap_necessary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (next : ∀ r : ℕ, r.Prime → p<r → q≤r) (po : occurs (p^3)) (qo : occurs (q^3)) :
    (p^3).sqrt.primeCounting+2 ≤ (q^3).sqrt.primeCounting := by
  have mix : p^2*q≤q^3 := by rw [pow_succ q]; exact Nat.mul_le_mul_right q (Nat.pow_le_pow_left pq.le 2)
  have first := (first_gap_necessary hp hq pq po).trans_le (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt mix))
  by_contra! bad
  have idx := consecutive_index hp hq pq next
  have ranks : (p^3).sqrt.primeCounting-(p-1).primeCounting =
      (q^3).sqrt.primeCounting-(q-1).primeCounting := by
    rw [Nat.primeCounting_sub_one,Nat.primeCounting_sub_one]
    omega
  have pGreat := cube_greatest_at_rank hp po
  have qGreat := cube_greatest_at_rank hq qo
  rw [ranks] at pGreat
  have diff : p^3 < q^3 := Nat.pow_lt_pow_left pq (by decide)
  exact diff.ne (pGreat.unique qGreat)

/-- Conversely, if every maximum has three prime factors, every four-factor
member is strictly dominated by a three-prime product of the same class. -/
theorem displacement_necessary
    (triples : ∀ n, occurs n → ∃ p q r : ℕ,
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧ n=p*q*r)
    {k m : ℕ} (hk : 1≤k) (hm : m ∈ candidates k) (four : 4 ≤ m.primeFactorsList.length) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a≤b ∧ b≤c ∧ m<a*b*c ∧ a*b*c ∈ candidates k := by
  have fin : (candidates k).Finite :=
    (Set.finite_Iio (max (64^7) (64*k^3))).subset fun _ h => candidate_lt_cap h
  obtain ⟨n,hn,greatest⟩ := Set.exists_max_image (candidates k) id fin ⟨m,hm⟩
  have g : IsGreatest (candidates k) n := ⟨hn,greatest⟩
  obtain ⟨a,b,c,ap,bp,cp,ab,bc,eq⟩ := triples n ⟨k,hk,g⟩
  have ablen := (Nat.perm_primeFactorsList_mul ap.ne_zero bp.ne_zero).length_eq
  have len := (Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero ap.ne_zero bp.ne_zero) cp.ne_zero).length_eq
  simp only [List.length_append,Nat.primeFactorsList_prime ap,Nat.primeFactorsList_prime bp,
    Nat.primeFactorsList_prime cp,List.length_singleton] at ablen len
  have strict : m<n := lt_of_le_of_ne (g.2 hm) (by
    intro e
    rw [e,eq] at four
    omega)
  exact ⟨a,b,c,ap,bp,cp,ab,bc,eq ▸ strict,eq ▸ g.1⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a247834.main := by
  intro gap order displace
  constructor
  · intro p hp
    constructor
    · rintro h rfl
      exact cube_27_excluded h
    · intro h3
      by_cases h5 : 5 ≤ p
      · exact cube_occurs_of_prime_counts gap (fun _ _ a b h t => cube_order_of_adjacent_counts order a b h t) hp h5
      have h2 : p=2 := by
        by_contra! other
        have e : p=4 := by have h := hp.two_le; omega
        exact (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      subst p
      exact ⟨1,by decide,smallest_class⟩
  · intro m hm
    exact triple_of_displacement displace hm

theorem conditions_necessary
    (cubes : ∀ p : ℕ, p.Prime → (occurs (p^3) ↔ p≠3))
    (triples : ∀ m : ℕ, occurs m → ∃ p q r : ℕ,
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧ m=p*q*r) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro p q hp hq h5 pq _
    exact first_gap_necessary hp hq pq ((cubes p hp).2 (by omega))
  · intro p q hp hq h5 pq next
    exact second_gap_necessary hp hq pq next ((cubes p hp).2 (by omega)) ((cubes q hq).2 (by omega))
  · intro k m hk hm _ _ four
    exact displacement_necessary triples hk hm four

end OMA.R_oeis_a247834_R2
