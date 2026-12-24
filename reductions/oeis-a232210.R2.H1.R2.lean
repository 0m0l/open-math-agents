import OMAReductions.R_oeis_a232210_R2

-- Reduction oeis-a232210.R2.H1.R2 of step oeis-a232210.R2.H1
-- Credit: @kumagi
-- Motivation: @KishanBagaria, desk note 1681190 and PR 219330, on
-- private exponents and the lower bound 319 from exponent zero.
-- Here the probe at 72 may have several covering primes. The argument
-- counts a whole subfamily by testing orders against a composite R.
-- The imported finite_cover_contains_prefix and catalogue_does_not_cover
-- are due to @retiredrats.

namespace OMA.R_oeis_a232210_R2_H1_R2

open OMA.S_oeis_a232210
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma rough : Nat.Coprime (62532 : ℕ).factorial
    61178506071018716279834329995410056859629926345987521259447157879949 := by
  decide +kernel

/-- Binary modular powering with a simultaneous check of the exponent. -/
lemma pow_certificate (M n r : ℕ) (bits : List ℕ)
    (h : bits.foldl (fun (s : ℕ × ℕ) b =>
      (s.1+s.1+b, s.2*s.2*10^b % M)) (0,1) = (n,r)) :
    10^n ≡ r [MOD M] := by
  suffices ∀ (s : ℕ × ℕ), 10^s.1 ≡ s.2 [MOD M] →
      bits.foldl (fun (u : ℕ × ℕ) b =>
        (u.1+u.1+b, u.2*u.2*10^b % M)) s = (n,r) → 10^n ≡ r [MOD M] from
    this (0,1) (by rfl) h
  clear h
  induction bits with
  | nil =>
    intro s hs he
    simp only [List.foldl_nil] at he
    subst s
    exact hs
  | cons b bs ih =>
    intro s hs he
    apply ih (s.1+s.1+b, s.2*s.2*10^b % M) _ he
    simp only [pow_add]
    exact ((hs.mul hs).mul_right _).trans (Nat.mod_modEq _ _).symm

lemma append_eq (p k : ℕ) : 3 * append3 p k + 1 = (3*p+1)*10^k := by
  have h : (10:ℕ)^k ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ (10:ℕ)^k by
      exact Nat.succ_le_of_lt (by positivity))).mp h.symm
  have hp : 0 < (10:ℕ)^k := by positivity
  unfold append3 threes
  rw [Nat.mul_add, Nat.mul_div_cancel' hd, add_mul, one_mul, Nat.mul_assoc]
  omega

lemma hit_iff (p k q : ℕ) : q ∣ append3 p k ↔
    (3*p+1)*10^k ≡ 1 [MOD 3*q] := by
  rw [← append_eq, Nat.add_modEq_right_iff, Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]

lemma order_iff (q k : ℕ) : orderOf (10 : ZMod (3*q)) ∣ k ↔
    10^k ≡ 1 [MOD 3*q] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp

lemma repeated (p k d q : ℕ) (h : q ∣ append3 p k) (h' : q ∣ append3 p (k+d)) :
    orderOf (10 : ZMod (3*q)) ∣ d := by
  rw [hit_iff] at h h'
  rw [pow_add, ← mul_assoc] at h'
  rw [order_iff]
  exact (show 10^d ≡ (3*p+1)*10^k*10^d [MOD 3*q] by
    simpa using h.symm.mul_right (10^d)).trans h'

lemma shift_hit (p k d q : ℕ) (h : orderOf (10 : ZMod (3*q)) ∣ d) :
    q ∣ append3 p (k+d) ↔ q ∣ append3 p k := by
  rw [hit_iff, hit_iff, pow_add, ← mul_assoc]
  have h' := ((order_iff q d).mp h).mul_left ((3*p+1)*10^k)
  rw [mul_one] at h'
  exact ⟨fun he => h'.symm.trans he, fun he => h'.trans he⟩


/-- A certificate excluding *every* divisor with period prime to R, without
assuming primality of any factor in the numerical certificate. -/
lemma obstruction (A q R e v : ℕ) (hq : 1 < q) (hdiv : q ∣ A)
    (hpow : 10^(e*R) ≡ 1 [MOD 3*A])
    (hval : 10^e ≡ v [MOD 3*A]) (hg : Nat.gcd (3*A) (v-1) = 3)
    (hcop : Nat.Coprime (orderOf (10 : ZMod (3*q))) R) : False := by
  have hd := Nat.mul_dvd_mul_left 3 hdiv
  have hper := (order_iff q (e*R)).mpr (hpow.of_dvd hd)
  have hv := (hval.of_dvd hd).symm.trans ((order_iff q e).mp
    (hcop.dvd_of_dvd_mul_right hper))
  have h := Nat.dvd_gcd hd hv.symm.dvd'
  rw [hg] at h
  have := Nat.le_of_dvd (by decide : 0 < 3) h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma at_72 (q : ℕ) (hq : 1 < q) (hdiv : q ∣ append3 26293 72)
    (hcop : Nat.Coprime (orderOf (10 : ZMod (3*q)))
      61178506071018716279834329995410056859629926345987521259447157879949) : False := by
  apply obstruction _ q _ 214890286
    25000391624160618836427500373297941279496171258385580312914631331482753984134
    hq hdiv _ _ _ hcop
  · apply pow_certificate _ _ _
      [1,1,1,0,1,0,0,0,1,0,0,0,0,1,0,1,1,1,1,1,1,1,1,1,0,1,0,0,0,1,0,0,1,1,1,0,0,0,0,1,
       0,0,0,1,0,0,1,1,1,1,1,0,0,1,1,1,1,0,0,0,1,0,1,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,1,0,
       0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,1,1,0,1,0,1,1,
       1,0,0,0,0,0,1,1,0,0,1,0,1,0,1,0,0,1,1,0,0,1,0,0,1,1,0,0,1,1,0,1,1,0,0,0,0,0,0,1,
       1,0,0,0,0,0,1,0,1,1,0,1,0,1,1,1,0,0,1,0,0,0,0,1,0,1,1,0,0,1,1,1,0,1,1,1,0,0,1,1,
       0,1,0,0,1,1,1,0,0,1,0,0,1,1,1,0,1,1,1,1,1,0,1,1,0,1,1,0,1,0,1,0,0,0,1,0,0,1,1,1,
       1,1,1,0,0,0,1,0,1,0,1,1,0]
    decide +kernel
  · apply pow_certificate _ _ _
      [1,1,0,0,1,1,0,0,1,1,1,0,1,1,1,1,0,1,1,1,0,0,1,0,1,1,1,0]
    decide +kernel
  · decide +kernel


/-- If a class hitting m cannot have period coprime to R, any covering
needs more than B classes whose periods share a prime with R. -/
lemma many_periods (p m B R : ℕ) (hm : 0 < m) (D : Finset ℕ)
    (hr : Nat.Coprime B.factorial R)
    (cover : ∀ k : ℕ, 0 < k → ∃ q ∈ D, q ∣ append3 p k)
    (absent : ∀ q ∈ D, q ∣ append3 p m →
      Nat.Coprime (orderOf (10 : ZMod (3*q))) R → False) :
    B < (D.filter (fun q => ¬ Nat.Coprime (orderOf (10 : ZMod (3*q))) R)).card := by
  let good := fun q : ℕ => Nat.Coprime (orderOf (10 : ZMod (3*q))) R
  let T := ∏ q ∈ D.filter good, orderOf (10 : ZMod (3*q))
  have ht : T.Coprime R := Nat.Coprime.prod_left fun _ h => (mem_filter.mp h).2
  let bad := D.filter (fun q => ¬ good q)
  have pick (i : ℕ) : ∃ q ∈ bad, q ∣ append3 p (m + i*T) := by
    obtain ⟨q,hq,hd⟩ := cover (m + i*T) (by omega)
    refine ⟨q,mem_filter.mpr ⟨hq,?_⟩,hd⟩
    intro hg
    have hper : orderOf (10 : ZMod (3*q)) ∣ T :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨hq,hg⟩)
    exact absent q hq ((shift_hit p m (i*T) q (hper.trans (dvd_mul_left T i))).mp hd) hg
  choose f hf hd using pick
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ B) (he : f i = f j) : False := by
    have h2 := hd j
    have heq : m + j*T = m + i*T + (j-i)*T := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right T hij.le
      omega
    rw [← he, heq] at h2
    have hper := repeated _ _ _ _ (hd i) h2
    have hdvd := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ B by omega)
    exact (mem_filter.mp (hf i)).2 (Nat.Coprime.of_dvd_left hper
      ((Nat.Coprime.of_dvd_left hdvd hr).mul_left ht))
  by_contra! h
  have hcard : bad.card < (range (B+1)).card := by rw [card_range]; exact Nat.lt_succ_of_le h
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun i _ => hf i)
  rw [mem_range] at hi hj
  rcases ne.lt_or_gt with hlt|hlt
  · exact distinct i j hlt (by omega) eq
  · exact distinct j i hlt (by omega) eq.symm

lemma bound_26293 (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime)
    (cover : ∀ k : ℕ, 0 < k → ∃ q ∈ D, q ∣ append3 26293 k) :
    62533 ≤ D.card := by
  have h := many_periods 26293 72 62532 _ (by decide) D rough cover
    (fun q hq hd => at_72 q (hp q hq).one_lt hd)
  exact h.trans_le (card_filter_le _ _)


/-- Pass to a subcover in which each divisor has a private exponent. -/
lemma trim (p : ℕ) (D : Finset ℕ)
    (h : ∀ k : ℕ, 0 < k → ∃ q ∈ D, q ∣ append3 p k) :
    ∃ S ⊆ D, (∀ k : ℕ, 0 < k → ∃ q ∈ S, q ∣ append3 p k) ∧
      ∀ q ∈ S, ∃ k : ℕ, 0 < k ∧ ∀ r ∈ S, r ∣ append3 p k → r = q := by
  classical
  let F := D.powerset.filter (fun S => ∀ k : ℕ, 0 < k → ∃ q ∈ S, q ∣ append3 p k)
  have hd : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),h⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image F card ⟨D,hd⟩
  obtain ⟨hsd, hcov⟩ := mem_filter.mp hs
  rw [mem_powerset] at hsd
  refine ⟨S,hsd,hcov,?_⟩
  intro q hq
  by_contra! hn
  have hmem : S.erase q ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsd),?_⟩
    intro k hk
    obtain ⟨r,hr,hdv,hrq⟩ := hn k hk
    exact ⟨r,mem_erase.mpr ⟨hrq,hr⟩,hdv⟩
  exact (card_lt_card (erase_ssubset hq)).not_ge (hmin _ hmem)

/-- Every prime factor of a period recurs in at least that many periods.
Only the corresponding private exponent needs to be examined. -/
lemma multiplicity (p : ℕ) (S : Finset ℕ)
    (cover : ∀ k : ℕ, 0 < k → ∃ q ∈ S, q ∣ append3 p k)
    (priv : ∀ q ∈ S, ∃ k : ℕ, 0 < k ∧ ∀ r ∈ S, r ∣ append3 p k → r = q)
    (q : ℕ) (hq : q ∈ S) (l : ℕ) (hl : l.Prime)
    (hd : l ∣ orderOf (10 : ZMod (3*q))) :
    l ≤ (S.filter (fun r => l ∣ orderOf (10 : ZMod (3*r)))).card := by
  obtain ⟨m,hm,honly⟩ := priv q hq
  have hl' : Nat.Coprime (l-1).factorial l := by
    rw [Nat.coprime_comm, hl.coprime_iff_not_dvd, hl.dvd_factorial]
    have := hl.pos
    omega
  have h := many_periods p m (l-1) l hm S hl' cover (by
    intro r hr hrm hc
    rw [honly r hr hrm] at hc
    exact (hl.coprime_iff_not_dvd.mp hc.symm) hd)
  have hsub : (S.filter (fun r => ¬Nat.Coprime (orderOf (10 : ZMod (3*r))) l)) ⊆
      S.filter (fun r => l ∣ orderOf (10 : ZMod (3*r))) := by
    intro r hr
    obtain ⟨hr,hne⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hr, by
      by_contra hn
      exact hne (hl.coprime_iff_not_dvd.mpr hn).symm⟩
  have := h.trans_le (card_le_card hsub)
  omega

lemma common_period (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime ∧ Nat.Coprime 10 q) :
    ∃ N : ℕ, 0 < N ∧ ∀ q ∈ S, orderOf (10 : ZMod (3*q)) ∣ N := by
  refine ⟨∏ q ∈ S, (3*q).totient,prod_pos (fun q hq =>
    Nat.totient_pos.mpr (Nat.mul_pos (by decide) (hp q hq).1.pos)),?_⟩
  intro q hq
  have h : (10 : ℕ).Coprime (3*q) :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide,(hp q hq).2⟩
  exact ((order_iff q _).mpr (Nat.ModEq.pow_totient h)).trans (dvd_prod_of_mem _ hq)


/-- A positive representative of the same divisibility pattern. -/
lemma representative (p : ℕ) (S : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hn : ∀ q ∈ S, orderOf (10 : ZMod (3*q)) ∣ N)
    (k : ℕ) (hk : 0 < k) : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧
      ∀ q ∈ S, (q ∣ append3 p k ↔ q ∣ append3 p j) := by
  refine ⟨(k-1)%N + 1, by omega, Nat.mod_lt _ hN, ?_⟩
  intro q hq
  have h := shift_hit p ((k-1)%N+1) (N*((k-1)/N)) q
    ((hn q hq).trans (dvd_mul_right _ _))
  rwa [show (k-1)%N+1 + N*((k-1)/N) = k by
    have := Nat.mod_add_div (k-1) N
    omega] at h

/-- A prime term in a covered orbit must occur strictly before the period. -/
lemma early (p q k N : ℕ) (hp : 0 < p) (hN : 0 < N)
    (per : orderOf (10 : ZMod (3*q)) ∣ N) (eq : append3 p k = q) : k < N := by
  have ht := (order_iff q N).mp per
  have hpow : 1 < (10 : ℕ)^N := lt_of_lt_of_le (by decide) (Nat.le_pow hN)
  have hq := Nat.le_of_dvd (show 0 < 10^N - 1 by omega) ht.symm.dvd'
  by_contra! hn
  have h1 := Nat.pow_le_pow_right (by decide : (0:ℕ) < 10) hn
  have h2 := Nat.mul_le_mul_right (10^k) (show 1 ≤ p from hp)
  unfold append3 at eq
  rw [one_mul] at h2
  omega

/-- The proposed exceptional prefix requires a large subfamily of periods.
This is proved by verified modular powering at exponent 72. -/
def H1 : Prop := ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
  (∀ k : ℕ, 0 < k → ∃ q ∈ S, q ∣ append3 26293 k) →
  62533 ≤ (S.filter (fun q => ¬ Nat.Coprime (orderOf (10 : ZMod (3*q)))
    61178506071018716279834329995410056859629926345987521259447157879949)).card

/-- All coverage, private witnesses and primality checks are within one period. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let p := Nat.nth Nat.Prime (n-1)
  ∀ (S : Finset ℕ) (N : ℕ), 0 < N → p ∈ S →
    (∀ q ∈ S, q.Prime ∧ Nat.Coprime 10 q) →
    (∀ q ∈ S, orderOf (10 : ZMod (3*q)) ∣ N) →
    (∀ k : ℕ, 0 < k → k ≤ N → ∃ q ∈ S, q ∣ append3 p k) →
    (∀ q ∈ S, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∀ r ∈ S, r ∣ append3 p k → r = q) →
    (∀ q ∈ S, ∀ l : ℕ, l.Prime → l ∣ orderOf (10 : ZMod (3*q)) →
      l ≤ (S.filter (fun r => l ∣ orderOf (10 : ZMod (3*r)))).card) →
    (p = 26293 → 62533 ≤ (S.filter (fun q => ¬ Nat.Coprime (orderOf (10 : ZMod (3*q)))
      61178506071018716279834329995410056859629926345987521259447157879949)).card) →
    ∃ k : ℕ, 0 < k ∧ k < N ∧ (append3 p k).Prime

lemma certified : H1 := by
  intro S hp cover
  exact many_periods 26293 72 62532 _ (by decide) S rough cover
    (fun q hq hd => at_72 q (hp q hq).one_lt hd)

/-- Infer the private catalogue from the imported parent theorem. -/
lemma outside {C : List ℕ} {p : ℕ} {S : Finset ℕ}
    (hc : (∀ q ∈ S, q ∈ C) → ∃ k : ℕ, 0 < k ∧ ∀ q ∈ S, ¬ q ∣ append3 p k)
    (cover : ∀ k : ℕ, 0 < k → ∃ q ∈ S, q ∣ append3 p k) :
    ∃ q ∈ S, q ∉ C := by
  by_contra! hin
  obtain ⟨k,hk,ha⟩ := hc hin
  obtain ⟨q,hq,hd⟩ := cover k hk
  exact ha q hq hd

lemma necessary (h : OMA.R_oeis_a232210_R2.H1) : H2 := by
  intro n hn p S N hN hmem hp hper hcov _ _ _
  have cover (k : ℕ) (hk : 0 < k) : ∃ q ∈ S, q ∣ append3 p k := by
    obtain ⟨j,hj,hjN,he⟩ := representative p S N hN hper k hk
    obtain ⟨q,hq,hd⟩ := hcov j hj hjN
    exact ⟨q,hq,(he q hq).mpr hd⟩
  have hex := outside
    (OMA.R_oeis_a232210_R2.catalogue_does_not_cover p (hp p hmem).1 S hp) cover
  obtain ⟨k,hk,ha⟩ := h n hn S hmem hex hp
  obtain ⟨q,hq,hd⟩ := cover k hk
  have hpos : 0 < append3 p k := by
    have := (hp p hmem).1.pos
    unfold append3
    positivity
  have eq : append3 p k = q := le_antisymm (ha q hq hd) (Nat.le_of_dvd hpos hd)
  exact ⟨k,hk,early p q k N (hp p hmem).1.pos hN (hper q hq) eq,eq.symm ▸ (hp q hq).1⟩

theorem main : H1 → H2 → OMA.R_oeis_a232210_R2.H1 := by
  intro large residual n hn D _ _ primes
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  by_contra! bad
  have h (k : ℕ) (hk : 0 < k) : ∃ q ∈ D, q ∣ append3 p k := by
    obtain ⟨q,hq,hd,_⟩ := bad k hk
    exact ⟨q,hq,hd⟩
  obtain ⟨S,hs,cover,priv⟩ := trim p D h
  have hpr : ∀ q ∈ S, q.Prime ∧ Nat.Coprime 10 q := fun q hq => primes q (hs hq)
  have hmem := OMA.R_oeis_a232210_R2.finite_cover_contains_prefix p 0 hp S hpr cover
  obtain ⟨N,hN,hper⟩ := common_period S hpr
  have short (q : ℕ) (hq : q ∈ S) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
      ∀ r ∈ S, r ∣ append3 p k → r = q := by
    obtain ⟨k,hk,hu⟩ := priv q hq
    obtain ⟨j,hj,hjN,he⟩ := representative p S N hN hper k hk
    exact ⟨j,hj,hjN,fun r hr hd => hu r hr ((he r hr).mpr hd)⟩
  obtain ⟨k,hk,_,hprime⟩ := residual n hn S N hN hmem hpr hper
    (fun j hj _ => cover j hj) short (multiplicity p S cover priv)
    (fun he => large S (fun q hq => (hpr q hq).1) (by
      change p = 26293 at he
      rwa [he] at cover))
  obtain ⟨q,hq,hd,hl⟩ := bad k hk
  exact hl.ne ((Nat.prime_dvd_prime_iff_eq (primes q hq).1 hprime).mp hd)

end OMA.R_oeis_a232210_R2_H1_R2
