import OMAStatements.S_oeis_a162281

namespace OMA.R_oeis_a162281_R1
open OMA.S_oeis_a162281

-- The common-intercept case of the Maynard–Tao theorem for 50 linear forms.
-- Source: Sungjin Kim, J. Integer Seq. 23 (2020), Article 20.10.1, Lemma 5.
def H1 : Prop :=
  ∀ c : Fin 50 → ℕ, (∀ i, 0 < c i) → Function.Injective c → ∀ B : ℕ,
    ∃ t : ℕ, ∃ i j : Fin 50, i ≠ j ∧ B < c i * t - 1 ∧ (c i * t - 1).Prime ∧
      B < c j * t - 1 ∧ (c j * t - 1).Prime

-- Find repeated values among the geometric sums for odd semiprime divisor counts.
def H2 : Prop :=
  let geom := fun a k : ℕ => ∑ i ∈ Finset.range k, a ^ i
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → p * q ≠ 9 →
    let candidate := fun n v : ℕ =>
      (∃ a : ℕ, a.Prime ∧ n = a ^ (p*q-1) ∧ v = geom a (p*q)) ∨
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ n = a^(p-1) * b^(q-1) ∧ v = geom a p * geom b q
    ∃ x y v : ℕ, x < y ∧ candidate x v ∧ candidate y v

lemma lift_collision {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hpair : SamePair x y)
    {t : ℕ} (ht : 0 < t) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ SamePair a b ∧ a.divisors.card = t*x.divisors.card := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (y+1)
  let u := q^(t-1)
  have hu : 0 < u := pow_pos hp.pos _
  have hc (n : ℕ) (hn : 0 < n) (hn' : n ≤ y) : u.Coprime n := by
    have hqn : ¬ q ∣ n := fun h => by have hle := Nat.le_of_dvd hn h; omega
    exact (hp.coprime_iff_not_dvd.mpr hqn).pow_left _
  have hcx := hc x hx hxy.le
  have hcy := hc y (hx.trans hxy) (le_refl y)
  have hcard : u.divisors.card = t := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    omega
  refine ⟨u*x,u*y,Nat.mul_pos hu hx,Nat.mul_lt_mul_of_pos_left hxy hu,?_,?_⟩
  · constructor
    · rw [hcx.card_divisors_mul,hcy.card_divisors_mul,hpair.1]
    · rw [hcx.sum_divisors_mul,hcy.sum_divisors_mul,hpair.2]
  · rw [hcx.card_divisors_mul,hcard]

lemma least_of_collision {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hpair : SamePair x y) :
    ∃ a : ℕ, InA162279 a ∧ a.divisors.card = x.divisors.card := by
  classical
  let P (k : ℕ) := 0 < k ∧ SamePair k x
  have hex : ∃ k, P k := ⟨x,hx,rfl,rfl⟩
  let a := Nat.find hex
  obtain ⟨ha,hax⟩ := Nat.find_spec hex
  have haxle : a ≤ x := Nat.find_min' hex ⟨hx,rfl,rfl⟩
  refine ⟨a,⟨ha,?_,y,haxle.trans_lt hxy,⟨hax.1.trans hpair.1,hax.2.trans hpair.2⟩⟩,hax.1⟩
  intro k hk hka hak
  exact Nat.find_min hex hka ⟨hk,hak.1.symm.trans hax.1,hak.2.symm.trans hax.2⟩

lemma evenCollisionFromClusters {K : ℕ}
    (clusters : ∀ c : Fin K → ℕ, (∀ i, 0 < c i) → Function.Injective c → ∀ B : ℕ,
      ∃ t : ℕ, ∃ i j : Fin K, i ≠ j ∧ B < c i*t-1 ∧ (c i*t-1).Prime ∧
        B < c j*t-1 ∧ (c j*t-1).Prime)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ SamePair a b ∧ a.divisors.card = 2*k := by
  classical
  let P (i : Fin K) := Nat.nth Nat.Prime i.val
  have hpr (i : Fin K) : (P i).Prime := Nat.prime_nth_prime _
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpmono : StrictMono P := fun _ _ h => hm h
  let S (i : Fin K) := ∑ e ∈ Finset.range k, (P i)^e
  have hS (i : Fin K) : 0 < S i := Finset.sum_pos (fun e _ => pow_pos (hpr i).pos e) ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hSmono : StrictMono S := by
    intro i j hij
    apply Finset.sum_lt_sum (fun e _ => Nat.pow_le_pow_left (hpmono hij).le e)
    exact ⟨1, Finset.mem_range.mpr hk, by simpa using hpmono hij⟩
  let L := ∏ i, S i
  let c (i : Fin K) := ∏ j ∈ Finset.univ.erase i, S j
  have hc (i : Fin K) : 0 < c i := Finset.prod_pos (fun j _ => hS j)
  have hcL (i : Fin K) : S i * c i = L := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hinj : Function.Injective c := by
    intro i j hij
    apply hSmono.injective
    have he := (hcL i).trans (hcL j).symm
    rw [hij] at he
    exact Nat.eq_of_mul_eq_mul_right (hc j) he
  let B := Nat.nth Nat.Prime K
  have hB (i : Fin K) : P i < B := hm i.isLt
  obtain ⟨t,i,j,hij,hi,hqi,hj,hqj⟩ := clusters c hc hinj B
  let q (s : Fin K) := c s*t-1
  let N (s : Fin K) := P s^(k-1)*q s
  have info (s : Fin K) (hs : B < q s) (hqs : (q s).Prime) :
      0 < N s ∧ (N s).divisors.card = 2*k ∧ (∑ x ∈ (N s).divisors, x) = L*t := by
    have hcop : (P s^(k-1)).Coprime (q s) := ((Nat.coprime_primes (hpr s) hqs).mpr (ne_of_lt ((hB s).trans hs))).pow_left _
    have hk' : k-1+1=k := by omega
    refine ⟨mul_pos (pow_pos (hpr s).pos _) hqs.pos, ?_, ?_⟩
    · change (P s^(k-1)*q s).divisors.card = 2*k
      rw [hcop.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (hpr s), hk', hqs.divisors]
      simp [Ne.symm hqs.ne_one, mul_comm]
    · change (∑ x ∈ (P s^(k-1)*q s).divisors, x) = L*t
      rw [hcop.sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hpr s), hk', hqs.divisors]
      have he : 1 + q s = c s*t := by dsimp [q] at *; omega
      change S s * (∑ x ∈ ({1, q s} : Finset ℕ), x) = L*t
      simp [Ne.symm hqs.ne_one, he, ← mul_assoc, hcL]
  obtain ⟨hNi,hCi,hSi⟩ := info i hi hqi
  obtain ⟨hNj,hCj,hSj⟩ := info j hj hqj
  have hne : N i ≠ N j := by
    intro h
    have hd : P i ∣ N i := (dvd_pow_self (P i) (by omega : k-1 ≠ 0)).trans (dvd_mul_right _ _)
    rw [h] at hd
    rcases (hpr i).dvd_mul.mp hd with hpow | hq
    · exact hij (hpmono.injective ((Nat.prime_dvd_prime_iff_eq (hpr i) (hpr j)).mp ((hpr i).dvd_of_dvd_pow hpow)))
    · exact (ne_of_lt ((hB i).trans hj)) ((Nat.prime_dvd_prime_iff_eq (hpr i) hqj).mp hq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_,_,hNi,h,⟨hCi.trans hCj.symm,hSi.trans hSj.symm⟩,hCi⟩
  · exact ⟨_,_,hNj,h,⟨hCj.trans hCi.symm,hSj.trans hSi.symm⟩,hCj⟩

lemma prime_power_statistics {a k : ℕ} (ha : a.Prime) (hk : 0 < k) :
    (a ^ (k-1)).divisors.card = k ∧ (∑ i ∈ (a ^ (k-1)).divisors, i) = ∑ j ∈ Finset.range k, a^j := by
  have he : k - 1 + 1 = k := by omega
  constructor
  · rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow ha, he]
  · rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow ha, he]

lemma odd_collision (oddCase : H2) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd : 3 ≤ p)
    (hle : p ≤ q) (hnine : p*q ≠ 9) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ SamePair x y ∧ x.divisors.card = p*q := by
  let G := fun a k : ℕ => ∑ i ∈ Finset.range k, a^i
  let candidate := fun n v : ℕ =>
    (∃ a : ℕ, a.Prime ∧ n = a^(p*q-1) ∧ v = G a (p*q)) ∨
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ n = a^(p-1) * b^(q-1) ∧ v = G a p * G b q
  have stats {n v : ℕ} (h : candidate n v) : 0 < n ∧ n.divisors.card = p*q ∧ ∑ i ∈ n.divisors, i = v := by
    rcases h with ⟨a, ha, rfl, rfl⟩ | ⟨a, b, ha, hb, hab, rfl, rfl⟩
    · exact ⟨pow_pos ha.pos _, prime_power_statistics ha (Nat.mul_pos hp.pos hq.pos)⟩
    · obtain ⟨aca,asum⟩ := prime_power_statistics ha hp.pos
      obtain ⟨bca,bsum⟩ := prime_power_statistics hb hq.pos
      have cop := ((Nat.coprime_primes ha hb).mpr hab).pow_left (p-1) |>.pow_right (q-1)
      exact ⟨mul_pos (pow_pos ha.pos _) (pow_pos hb.pos _), by rw [cop.card_divisors_mul,aca,bca],
        by simp only [cop.sum_divisors_mul,asum,bsum,G]⟩
  obtain ⟨x, y, v, hxy, hx, hy⟩ := oddCase p q hp hq hodd hle hnine
  obtain ⟨hxpos,hxc,hxs⟩ := stats hx
  obtain ⟨_,hyc,hys⟩ := stats hy
  exact ⟨x, y, hxpos, hxy, ⟨hxc.trans hyc.symm,hxs.trans hys.symm⟩, hxc⟩

lemma nine_collision : ∃ x y : ℕ, 0 < x ∧ x < y ∧ SamePair x y ∧ x.divisors.card = 9 := by
  have stats (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
      (a^2*b^2).divisors.card = 9 ∧ (∑ d ∈ (a^2*b^2).divisors, d) =
        (1+a+a^2) * (1+b+b^2) := by
    obtain ⟨hac,has⟩ := prime_power_statistics ha (by decide : 0 < 3)
    obtain ⟨hbc,hbs⟩ := prime_power_statistics hb (by decide : 0 < 3)
    have cop := ((Nat.coprime_primes ha hb).mpr hab).pow_left 2 |>.pow_right 2
    constructor
    · rw [cop.card_divisors_mul,hac,hbc]
    · rw [cop.sum_divisors_mul,has,hbs]; simp [Finset.sum_range_succ]
  have h1 := stats 2 163 (by norm_num) (by norm_num) (by decide)
  have h2 := stats 11 37 (by norm_num) (by norm_num) (by decide)
  refine ⟨2^2 * 163^2, 11^2 * 37^2, by decide, by decide, ⟨h1.1.trans h2.1.symm, ?_⟩, h1.1⟩
  exact h1.2.trans ((by decide : (1+2+2^2)*(1+163+163^2) = (1+11+11^2)*(1+37+37^2)).trans h2.2.symm)

-- The odd search is necessary as well: these are all factorizations with p*q divisors.
lemma card_divisors_gt_one {n : ℕ} (h : 1 < n) : 1 < n.divisors.card := by
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with he | he <;> subst a <;> simp [Nat.mem_divisors, Nat.ne_of_gt (by omega : 0 < n)]
  have hc := Finset.card_le_card hsub
  have : 2 ≤ n.divisors.card := by simpa [ne_of_lt h] using hc
  omega

lemma card_prime_power_shape {n p : ℕ} (hp : p.Prime) (hc : n.divisors.card = p) :
    ∃ a : ℕ, a.Prime ∧ n = a^(p-1) := by
  have hprime := hp.one_lt
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, Finset.card_empty] at hc; omega
  | one => simp at hc; have := hp.one_lt; omega
  | prime_pow a i ha hi =>
    have he : i+1 = p := by
      simpa only [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow ha] using hc
    exact ⟨a,ha,by rw [show p-1=i by omega]⟩
  | coprime a b ha hb hab _ _ =>
    rw [hab.card_divisors_mul] at hc
    exact (Nat.not_prime_mul (ne_of_gt (card_divisors_gt_one ha)) (ne_of_gt (card_divisors_gt_one hb)) (hc ▸ hp)).elim

lemma semiprime_factors {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (he : a*b=p*q) : (a=p ∧ b=q) ∨ (a=q ∧ b=p) := by
  have aux {u v : ℕ} (hv : 1 < v) (h : p ∣ u) (e : u*v=p*q) : u=p ∧ v=q := by
    obtain ⟨k,rfl⟩ := h
    rw [Nat.mul_assoc] at e
    have hkv := Nat.eq_of_mul_eq_mul_left hp.pos e
    have hk := Nat.prime_mul_iff.mp (show (k*v).Prime by rwa [hkv])
    rcases hk with h | h
    · omega
    · simp_all
  have hd : p ∣ a*b := he ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl (aux hb h he)
  · exact Or.inr (aux ha h ((mul_comm b a).trans he)).symm

lemma card_semiprime_shape {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : n.divisors.card = p*q) :
    (∃ a : ℕ, a.Prime ∧ n = a^(p*q-1)) ∨
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ n = a^(p-1)*b^(q-1)) := by
  have hpq : 1 < p*q := one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
  induction n using Nat.recOnPrimePow with
  | zero => simp only [Nat.divisors_zero, Finset.card_empty] at hc; omega
  | one => simp at hc; omega
  | prime_pow_mul c a j ha hac hj _ =>
    have hcop := (ha.coprime_iff_not_dvd.mpr hac).pow_left j
    rw [hcop.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply (a^j), ArithmeticFunction.sigma_zero_apply_prime_pow ha] at hc
    by_cases he : c=1
    · subst c
      simp at hc ⊢
      exact Or.inl ⟨a,ha,by rw [← hc]; simp⟩
    have hcn : c ≠ 0 := by rintro rfl; simp at hac
    have hcard := card_divisors_gt_one (show 1 < c by omega)
    rcases semiprime_factors hp hq (by omega) hcard hc with ⟨hj',hcard⟩ | ⟨hj',hcard⟩
    · obtain ⟨b,hb,heq⟩ := card_prime_power_shape hq hcard
      have hne : a ≠ b := by
        rintro rfl
        exact hac (heq ▸ dvd_pow_self _ (by have := hq.one_lt; omega))
      exact Or.inr ⟨a,b,ha,hb,hne,by rw [heq,show p-1=j by omega]⟩
    · obtain ⟨b,hb,heq⟩ := card_prime_power_shape hp hcard
      have hne : b ≠ a := by
        rintro rfl
        exact hac (heq ▸ dvd_pow_self _ (by have := hp.one_lt; omega))
      exact Or.inr ⟨b,a,hb,ha,hne,by rw [heq,show q-1=j by omega,mul_comm]⟩

lemma odd_case_of_record_list (h : type_of% @OMA.S_oeis_a162281.main) : H2 := by
  intro p q hp hq _ _ _
  let geom := fun a k : ℕ => ∑ i ∈ Finset.range k, a ^ i
  let candidate := fun n v : ℕ =>
    (∃ a : ℕ, a.Prime ∧ n = a ^ (p*q-1) ∧ v = geom a (p*q)) ∨
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ n = a^(p-1)*b^(q-1) ∧ v = geom a p * geom b q
  have describe (n : ℕ) (hn : n.divisors.card = p*q) : candidate n (∑ i ∈ n.divisors, i) := by
    rcases card_semiprime_shape hp hq hn with ⟨a,ha,rfl⟩ | ⟨a,b,ha,hb,hab,rfl⟩
    · exact Or.inl ⟨a,ha,rfl,(prime_power_statistics ha (Nat.mul_pos hp.pos hq.pos)).2⟩
    · refine Or.inr ⟨a,b,ha,hb,hab,rfl,?_⟩
      have cop := ((Nat.coprime_primes ha hb).mpr hab).pow_left (p-1) |>.pow_right (q-1)
      rw [cop.sum_divisors_mul,(prime_power_statistics ha hp.pos).2,(prime_power_statistics hb hq.pos).2]
  obtain ⟨x,hx,hc⟩ := h (p*q) (one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt)
    (Nat.not_prime_mul hp.ne_one hq.ne_one)
  obtain ⟨y,hxy,hpair⟩ := hx.2.2
  change ∃ x y v : ℕ, x < y ∧ candidate x v ∧ candidate y v
  refine ⟨x,y,_,hxy,describe x hc,?_⟩
  rw [hpair.2]
  exact describe y (hpair.1.symm.trans hc)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162281.main := by
  intro clusters geometric m hm hcomp
  have finish {x y : ℕ} (h : 0 < x ∧ x < y ∧ SamePair x y ∧ x.divisors.card = m) :
      ∃ n, InA162279 n ∧ n.divisors.card = m := by
    obtain ⟨n,hn,hc⟩ := least_of_collision h.1 h.2.1 h.2.2.1
    exact ⟨n,hn,hc.trans h.2.2.2⟩
  by_cases heven : 2 ∣ m
  · obtain ⟨k,hk⟩ := heven
    have hk2 : 2 ≤ k := by
      by_contra! hs
      have : k = 1 := by omega
      simp [this] at hk
      exact hcomp (hk ▸ Nat.prime_two)
    obtain ⟨x,y,hx,hxy,hpair,hcount⟩ := evenCollisionFromClusters clusters k hk2
    exact finish ⟨hx,hxy,hpair,hcount.trans hk.symm⟩
  obtain ⟨p, hp, d, hmd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hd : d ≠ 1 := by rintro rfl; simp at hmd; exact hcomp (hmd ▸ hp)
  obtain ⟨q, hq, t, ht⟩ := Nat.exists_prime_and_dvd hd
  have hmprod : m = p*q*t := by rw [hmd,ht,mul_assoc]
  have htpos : 0 < t := by by_contra! h; simp [show t = 0 by omega] at hmprod; omega
  have p3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    exact heven ⟨q*t,by simpa [show p = 2 by omega, Nat.mul_assoc] using hmprod⟩
  have q3 : 3 ≤ q := by
    have := hq.two_le
    by_contra! h
    exact heven ⟨p*t,by simpa [show q = 2 by omega, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hmprod⟩
  have pair : ∃ x y : ℕ, 0 < x ∧ x < y ∧ SamePair x y ∧ x.divisors.card = p*q := by
    by_cases nine : p*q = 9
    · rw [nine]; exact nine_collision
    by_cases order : p ≤ q
    · exact odd_collision geometric hp hq p3 order nine
    · rw [Nat.mul_comm p q]
      exact odd_collision geometric hq hp q3 (by omega) (by simpa only [Nat.mul_comm q p] using nine)
  obtain ⟨x,y,hx,hxy,hpair,hcount⟩ := pair
  obtain ⟨a,b,ha,hab,hpair',hcount'⟩ := lift_collision hx hxy hpair htpos
  apply finish ⟨ha,hab,hpair',?_⟩
  rw [hcount',hcount,hmprod,Nat.mul_comm t]

end OMA.R_oeis_a162281_R1
