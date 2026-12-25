import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1_H2_R1

/-
Erdős 470, Fang's bound below 10^21: fourth prime 127 or 151.
Adapted from Ivan Gridin (@survexman), #336465 (the case 277):
https://github.com/lefttosolve2/open-math-agents/pull/336465

Reserve the fourth prime a in the divisor chain.
At each step use the coverage at a*u to reach p*u, then use the
coverage at p*u to reach a*p*u. For small excesses, when the size bound
forces the final two powers to be primes p and s and 11 divides both
c and σ(c), only excess 22 remains. Then ((2c-σ(c))p-σ(c))s = σ(c)(p+1)-22.
We check the resulting necessary divisibility instead of looping over s.
-/

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧
      (d ≤ K ∨ d+2*L ≤ u ∨ (d ≤ K+L ∧ d+L ≤ u))) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (seed : K+3*L ≤ wt z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a|⟨b,a⟩
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
      · -- The unscaled seed covers 33. At scale two or larger the preceding coins suffice.
        by_cases hv : v = 1
        · rw [hv,mul_one]; omega
        have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left L (show 2 ≤ v by omega)
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+3*L ≤ wt z) (step : ∃ a, a ∣ M ∧ K*a+2*L ≤ S ∧ K*W+2*L ≤ S*a)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  obtain ⟨a, ha, small, large⟩ := step
  suffices ∀ v, a*v ∣ M → S*(a*v) ≤ wt z by
    obtain ⟨v, e⟩ := ha
    rw [e]
    exact this v (by rw [← e])
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have av := Nat.pos_of_dvd_of_pos hv hp
    have vp := Nat.pos_of_mul_pos_left av
    refine chain includeCoin init hv av hp ?_ ds cert
    suffices sm : S*v ≤ wt z by
      have t := Nat.mul_le_mul_right v small
      rw [add_mul,mul_assoc] at t
      have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from vp)
      rw [mul_one] at extra
      omega
    have vd := dvd_trans (dvd_mul_left v a) hv
    refine chain includeCoin init vd vp hp ?_ ds cert
    by_cases one : v = 1
    · rw [one,mul_one]; omega
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv vd)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (mul_dvd_mul_left a (dvd_mul_left _ _)) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans large)
    rw [add_mul,mul_assoc, mul_assoc S] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

/-- sum of divisors of a prime power, peeled once. -/
private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

/-- sigma (B*M) ≥ sigma B * M. -/
private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma concludeTop {B K L S M W s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 103 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : ∃ a, a ∣ M ∧ K*a+2*L ≤ S ∧ K*W+2*L ≤ S*a) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 104*L ≤ 102*S)
    (big : (s+2)*L ≤ S*M)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+3*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  -- maximal band among proper divisors of m
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
  -- every proper divisor of m is in z
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  -- P ≥ S*M
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  -- excess
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  -- hE : Q = n + E + 1
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  -- deficiency of n' = m * s^(h-1)
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have Ebound : E1 + s ≤ sig (B*M) := by
    have t1 := Nat.mul_le_mul_left s sign'
    have t2 : s*(2*n') = 2*n := by rw [nn]; ring
    rw [mul_add, mul_one, t2] at t1
    omega
  change sig (B*M) = P + B*M at hsm
  -- representation of E1 by proper divisors of n
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    -- large case: E1 = x + s*y
    push Not at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        -- s*y0 ≤ P + m + L ≤ s*(P - L)
        have m_le : B*M + 104*L ≤ 102*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (104*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 104*L)*M = B*M + 104*L*M := by ring
          have : 102*S*M = 102*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 103*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)



private def start : Finset ℕ := {1,3,5,9,11,15,25,33,45,55}
private lemma initial : band start 23 := by
  intro i lo hi
  change i+23 ≤ 202 at hi
  have u : i ≤ 179 := by omega
  interval_cases i
  · exact ⟨{3,9,11},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{11,15},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{5,11,15},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{9,11,15},by decide,by decide⟩
  · exact ⟨{11,25},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{5,33},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{5,11,25},by decide,by decide⟩
  · exact ⟨{9,33},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{5,9,33},by decide,by decide⟩
  · exact ⟨{15,33},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{11,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{9,11,33},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{55},by decide,by decide⟩
  · exact ⟨{11,45},by decide,by decide⟩
  · exact ⟨{9,15,33},by decide,by decide⟩
  · exact ⟨{25,33},by decide,by decide⟩
  · exact ⟨{11,15,33},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{3,25,33},by decide,by decide⟩
  · exact ⟨{5,9,15,33},by decide,by decide⟩
  · exact ⟨{5,25,33},by decide,by decide⟩
  · exact ⟨{9,55},by decide,by decide⟩
  · exact ⟨{9,11,45},by decide,by decide⟩
  · exact ⟨{11,55},by decide,by decide⟩
  · exact ⟨{9,25,33},by decide,by decide⟩
  · exact ⟨{9,11,15,33},by decide,by decide⟩
  · exact ⟨{11,25,33},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{11,15,45},by decide,by decide⟩
  · exact ⟨{5,9,25,33},by decide,by decide⟩
  · exact ⟨{15,25,33},by decide,by decide⟩
  · exact ⟨{5,11,25,33},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,33},by decide,by decide⟩
  · exact ⟨{3,5,11,25,33},by decide,by decide⟩
  · exact ⟨{33,45},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{25,55},by decide,by decide⟩
  · exact ⟨{11,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,33},by decide,by decide⟩
  · exact ⟨{5,33,45},by decide,by decide⟩
  · exact ⟨{11,15,25,33},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{5,11,25,45},by decide,by decide⟩
  · exact ⟨{9,33,45},by decide,by decide⟩
  · exact ⟨{33,55},by decide,by decide⟩
  · exact ⟨{11,33,45},by decide,by decide⟩
  · exact ⟨{9,11,25,45},by decide,by decide⟩
  · exact ⟨{11,25,55},by decide,by decide⟩
  · exact ⟨{5,9,33,45},by decide,by decide⟩
  · exact ⟨{15,33,45},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{15,25,55},by decide,by decide⟩
  · exact ⟨{11,15,25,45},by decide,by decide⟩
  · exact ⟨{9,33,55},by decide,by decide⟩
  · exact ⟨{9,11,33,45},by decide,by decide⟩
  · exact ⟨{11,33,55},by decide,by decide⟩
  · exact ⟨{45,55},by decide,by decide⟩
  · exact ⟨{1,45,55},by decide,by decide⟩
  · exact ⟨{9,15,33,45},by decide,by decide⟩
  · exact ⟨{25,33,45},by decide,by decide⟩
  · exact ⟨{11,15,33,45},by decide,by decide⟩
  · exact ⟨{5,45,55},by decide,by decide⟩
  · exact ⟨{3,25,33,45},by decide,by decide⟩
  · exact ⟨{5,9,15,33,45},by decide,by decide⟩
  · exact ⟨{5,25,33,45},by decide,by decide⟩
  · exact ⟨{9,45,55},by decide,by decide⟩
  · exact ⟨{1,9,45,55},by decide,by decide⟩
  · exact ⟨{11,45,55},by decide,by decide⟩
  · exact ⟨{9,25,33,45},by decide,by decide⟩
  · exact ⟨{25,33,55},by decide,by decide⟩
  · exact ⟨{11,25,33,45},by decide,by decide⟩
  · exact ⟨{15,45,55},by decide,by decide⟩
  · exact ⟨{3,25,33,55},by decide,by decide⟩
  · exact ⟨{5,9,25,33,45},by decide,by decide⟩
  · exact ⟨{15,25,33,45},by decide,by decide⟩
  · exact ⟨{5,11,25,33,45},by decide,by decide⟩
  · exact ⟨{9,11,45,55},by decide,by decide⟩
  · exact ⟨{3,15,25,33,45},by decide,by decide⟩
  · exact ⟨{9,25,33,55},by decide,by decide⟩
  · exact ⟨{9,11,25,33,45},by decide,by decide⟩
  · exact ⟨{11,25,33,55},by decide,by decide⟩
  · exact ⟨{25,45,55},by decide,by decide⟩
  · exact ⟨{11,15,45,55},by decide,by decide⟩
  · exact ⟨{9,15,25,33,45},by decide,by decide⟩
  · exact ⟨{15,25,33,55},by decide,by decide⟩
  · exact ⟨{11,15,25,33,45},by decide,by decide⟩
  · exact ⟨{5,25,45,55},by decide,by decide⟩
  · exact ⟨{3,15,25,33,55},by decide,by decide⟩
  · exact ⟨{5,9,15,25,33,45},by decide,by decide⟩
  · exact ⟨{33,45,55},by decide,by decide⟩
  · exact ⟨{9,25,45,55},by decide,by decide⟩
  · exact ⟨{9,11,15,45,55},by decide,by decide⟩
  · exact ⟨{11,25,45,55},by decide,by decide⟩
  · exact ⟨{9,15,25,33,55},by decide,by decide⟩
  · exact ⟨{5,33,45,55},by decide,by decide⟩
  · exact ⟨{11,15,25,33,55},by decide,by decide⟩
  · exact ⟨{15,25,45,55},by decide,by decide⟩
  · exact ⟨{5,11,25,45,55},by decide,by decide⟩
  · exact ⟨{9,33,45,55},by decide,by decide⟩
  · exact ⟨{3,15,25,45,55},by decide,by decide⟩
  · exact ⟨{11,33,45,55},by decide,by decide⟩
  · exact ⟨{9,11,25,45,55},by decide,by decide⟩
  · exact ⟨{1,9,11,25,45,55},by decide,by decide⟩
  · exact ⟨{5,9,33,45,55},by decide,by decide⟩
  · exact ⟨{15,33,45,55},by decide,by decide⟩
  · exact ⟨{9,15,25,45,55},by decide,by decide⟩
  · exact ⟨{5,9,11,25,45,55},by decide,by decide⟩
  · exact ⟨{11,15,25,45,55},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,55},by decide,by decide⟩
  · exact ⟨{9,11,33,45,55},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,55},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,55},by decide,by decide⟩
  · exact ⟨{5,11,15,25,45,55},by decide,by decide⟩
  · exact ⟨{9,15,33,45,55},by decide,by decide⟩
  · exact ⟨{25,33,45,55},by decide,by decide⟩
  · exact ⟨{11,15,33,45,55},by decide,by decide⟩
  · exact ⟨{9,11,15,25,45,55},by decide,by decide⟩
  · exact ⟨{3,25,33,45,55},by decide,by decide⟩
  · exact ⟨{5,9,15,33,45,55},by decide,by decide⟩
  · exact ⟨{5,25,33,45,55},by decide,by decide⟩
  · exact ⟨{5,11,15,33,45,55},by decide,by decide⟩
  · exact ⟨{5,9,11,15,25,45,55},by decide,by decide⟩
  · exact ⟨{3,5,25,33,45,55},by decide,by decide⟩
  · exact ⟨{9,25,33,45,55},by decide,by decide⟩
  · exact ⟨{9,11,15,33,45,55},by decide,by decide⟩
  · exact ⟨{11,25,33,45,55},by decide,by decide⟩
  · exact ⟨{3,9,25,33,45,55},by decide,by decide⟩
  · exact ⟨{3,9,11,15,33,45,55},by decide,by decide⟩
  · exact ⟨{5,9,25,33,45,55},by decide,by decide⟩
  · exact ⟨{15,25,33,45,55},by decide,by decide⟩
  · exact ⟨{5,11,25,33,45,55},by decide,by decide⟩
  · exact ⟨{3,5,9,25,33,45,55},by decide,by decide⟩
  · exact ⟨{3,15,25,33,45,55},by decide,by decide⟩
  · exact ⟨{3,5,11,25,33,45,55},by decide,by decide⟩
  · exact ⟨{9,11,25,33,45,55},by decide,by decide⟩
  · exact ⟨{1,9,11,25,33,45,55},by decide,by decide⟩

private lemma cop_small {x i : ℕ} (X : x.Prime) (lo : 0 < i) (hi : i < x) : i.Coprime x :=
  (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; omega)).symm

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma sig_pow_geo {q : ℕ} (hq : q.Prime) : ∀ e, sig (q^e) = geo q e
  | 0 => by simp [sig, geo]
  | e+1 => by rw [sig_pow_succ hq, sig_pow_geo hq e, geo]; ring

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q - 1) * geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q-1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    simp only [geo]
    rw [pow_succ, ← ih]; ring

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    have := pow_le_geo q e
    rw [geo, pow_succ]; nlinarith

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

/-- near-perfect inequality: abundance of `m*s^h` forces `2m(s-1) < s*sig m`. -/
private lemma nearPerfect {m s h : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (ab : 2*(m*s^h) < sig (m*s^h)) : 2*m*(s-1) < s * sig m := by
  have s2 : 2 ≤ s := sP.two_le
  have copp : Nat.Coprime m (s^h) := Nat.Coprime.pow_right _ cop
  rw [sig_mul copp, sig_pow_geo sP] at ab
  have g := geo_mul s (by omega) h
  rw [pow_succ] at g
  set A := geo s h
  set T := s^h
  set sm := sig m
  have k1 : 2*(m*T)*(s-1) < sm*A*(s-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
  have k2 : sm*A*(s-1) ≤ sm*(s*T) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm A]
    have : T*s = s*T := mul_comm _ _
    omega
  have k3 : (2*m*(s-1))*T < (s*sm)*T := by
    calc (2*m*(s-1))*T = 2*(m*T)*(s-1) := by ring
      _ < sm*A*(s-1) := k1
      _ ≤ sm*(s*T) := k2
      _ = (s*sm)*T := by ring
  exact Nat.lt_of_mul_lt_mul_right k3

/- ## leaf check for excess E (largest prime s ≥ p) -/

private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true else
  if 2*m ≤ p*(2*m - sm) then true else
  (decide (sm ≤ E) || ((sm - E) % (2*m - sm) != 0) || decide ((sm - E)/(2*m - sm) < p) ||
      decide (Bd ≤ m * ((sm-E)/(2*m - sm)))) &&
  (decide (sm/(2*m - sm) + 1 < p) || decide (Bd ≤ m*(sm/(2*m - sm) + 1)*(sm/(2*m - sm) + 1)) ||
      decide (sm ≤ E) || ((sm - E) % (sm/(2*m - sm) + 1) != 0) ||
      (((sm-E)/(sm/(2*m - sm) + 1) + E) % (sm/(2*m - sm) + 1) != 0))

private lemma chkE_sound {Bd m s h p E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hh : 0 < h)
    (hps : p ≤ s) (top : m * s^h < Bd)
    (eqn : sig (m*s^h) = 2*(m*s^h) + E) (Epos : 0 < E)
    (defm : sig m < 2*m) (defn : sig (m*s^(h-1)) < 2*(m*s^(h-1)))
    (chk : chkE Bd m (sig m) p E = true) : False := by
  have np := nearPerfect sP cop (by omega : 2*(m*s^h) < sig (m*s^h))
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at defn
  rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_succ sP] at eqn
  rw [sig_mul (Nat.Coprime.pow_right _ cop)] at defn
  set sm := sig m with hsm
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eqn top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  have r1 : 1 ≤ r := by have := sP.one_lt; omega
  simp only [Nat.add_sub_cancel] at np
  have key : sm = E + (r+1)*Dn := by
    have e1 : sm * (1 + (r+1)*A) = sm + (r+1)*(sm*A) := by ring
    have e2 : 2*(m*((r+1)*T)) = (r+1)*(2*(m*T)) := by ring
    have e3 : (r+1)*(2*(m*T)) = (r+1)*(sm*A) + (r+1)*Dn := by rw [hDn]; ring
    omega
  have e4 : 2*m*r = sm*r + D*r := by rw [hD]; ring
  have rD : D*r < sm := by
    have : sm*r + D*r < (r+1)*sm := by rw [← e4]; exact np
    have e5 : (r+1)*sm = sm*r + sm := by ring
    omega
  unfold chkE at chk
  rw [if_neg (by omega)] at chk
  have hD' : 2*m - sm = D := by omega
  rw [hD'] at chk
  have pD : p*D < 2*m := by
    have : p*D ≤ (r+1)*D := Nat.mul_le_mul_right D (by omega)
    have e6 : (r+1)*D = D*r + D := by ring
    omega
  rw [if_neg (by omega)] at chk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨c1, c2⟩ := chk
  have s30 : sm - E = (r+1)*Dn := by omega
  have rDn : 0 < (r+1)*Dn := Nat.mul_pos (by omega) Dnpos
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · -- h = 1
    subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      rw [T1] at top; simp only [mul_one] at top; omega
  · -- h ≥ 2
    obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by
      rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
    have T'pos : 0 < T' := by rw [hT']; positivity
    have hA3 : A = A' + (r+1)*T' := by
      rw [hA2]
      have : (r+1)*A' = r*A' + A' := by ring
      have : T'*(r+1) = (r+1)*T' := by ring
      omega
    have lower : sm < (r+1)*D := by
      have e7 : 2*(m*T) = (sm + D)*((r+1)*T') := by rw [hTT, ← hD]; ring
      have e8 : (sm + D)*((r+1)*T') = sm*((r+1)*T') + D*(r+1)*T' := by ring
      have e9 : sm*A = sm*A' + sm*((r+1)*T') := by rw [hA3]; ring
      have e10 : sm*T' ≤ sm*A' := Nat.mul_le_mul_left _ A'ge
      have e11 : sm*T' < ((r+1)*D)*T' := by
        have : D*(r+1)*T' = ((r+1)*D)*T' := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right e11
    have sdiv : sm / D = r := by
      apply Nat.div_eq_of_lt_le
      · have : r*D = D*r := by ring
        omega
      · omega
    rw [sdiv] at c2
    have s30' : (sm - E) / (r+1) = Dn := by rw [s30, Nat.mul_div_cancel_left _ (by omega)]
    rcases c2 with ((((c | c) | c) | c) | c)
    · omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      omega
    · omega
    · apply c; rw [s30]; simp
    · apply c
      rw [s30']
      have e12 : 2*(m*T) = sm*A + Dn := hDn
      rw [hTT, hA2, key] at e12
      have e13 : Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (r+1)*(2*m*T') := by
        rw [show Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (E + (r+1)*Dn)*(1 + (r+1)*A') + Dn by ring,
          ← e12]
        ring
      have e14 : (Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A')) % (r+1) = 0 := by
        rw [e13]; simp
      rwa [Nat.add_mul_mod_self_left] at e14

/-- generic exponent loop: `W*q^e < T` bound, continuation gets `F*q^e`, `S*geo q e`. -/
private def eLoop (T W q F S : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, qk, sq => if W*qk < T then k (F*qk) (S*sq) && eLoop T W q F S k f (qk*q) (sq*q+1) else true

private lemma eLoop_sound {T W q F S : ℕ} {k : ℕ → ℕ → Bool} (hq : 1 ≤ q) :
    ∀ f e, eLoop T W q F S k f (q^e) (geo q e) = true →
      ∀ j, W*q^(e+j) < T → k (F*q^(e+j)) (S*geo q (e+j)) = true := by
  intro f
  induction f with
  | zero => intro e h; simp [eLoop] at h
  | succ f ih =>
    intro e h j hj
    simp only [eLoop] at h
    by_cases hb : W*q^e < T
    · rw [if_pos hb] at h
      simp only [Bool.and_eq_true] at h
      rcases j with _ | j
      · simpa using h.1
      · have h2 : eLoop T W q F S k f (q^(e+1)) (geo q (e+1)) = true := by
          rw [pow_succ]; exact h.2
        have := ih (e+1) h2 j (by rw [show e+1+j = e+(j+1) by omega]; exact hj)
        rwa [show e+1+j = e+(j+1) by omega] at this
    · exfalso; apply hb
      have : q^e ≤ q^(e+j) := Nat.pow_le_pow_right hq (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W this) hj

/- ## congruence filter: 3, 5 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 15 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 22) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨?_, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/- ## primes ≥ 127 are coprime to the product of the odd primes 5..113 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 127 ≤ p) :
    Nat.gcd p 5268342440069601298024201048590610415545781165 = 1 := by
  have e : PL.prod = 5268342440069601298024201048590610415545781165 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 127 := by decide
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

/- ## the remaining part: j+1 prime powers with increasing primes ≥ p0 -/

private def Rest : ℕ → ℕ → ℕ → Prop
  | 0, p0, R => ∃ s h, s.Prime ∧ p0 ≤ s ∧ 0 < h ∧ R = s^h
  | j+1, p0, R => ∃ p e R', p.Prime ∧ p0 ≤ p ∧ 0 < e ∧ Rest j (p+2) R' ∧ R = p^e * R'

private lemma rest_zero {s h p0 : ℕ} (sP : s.Prime) (hs : p0 ≤ s) (hh : 0 < h) :
    Rest 0 p0 (s^h) := by
  simp only [Rest]; exact ⟨s, h, sP, hs, hh, rfl⟩

private lemma rest_succ {j p0 p e R' : ℕ} (pP : p.Prime) (hp : p0 ≤ p) (he : 0 < e)
    (hR : Rest j (p+2) R') : Rest (j+1) p0 (p^e*R') := by
  simp only [Rest]; exact ⟨p, e, R', pP, hp, he, hR, rfl⟩

private lemma rest_ndvd : ∀ j p0 R, Rest j p0 R → ∀ q, q.Prime → q < p0 → ¬ q ∣ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, _, rfl⟩ := h
    have := (Nat.prime_dvd_prime_iff_eq qP sP).mp (qP.dvd_of_dvd_pow hd)
    omega
  | succ j ih =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    rcases (Nat.Prime.dvd_mul qP).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq qP pP).mp (qP.dvd_of_dvd_pow h1); omega
    · exact ih (p+2) R' hR' q qP (by omega) h1

private lemma rest_ge : ∀ j p0 R, Rest j p0 R → p0^(j+1) ≤ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := h
    have : s ≤ s^h := Nat.le_self_pow (by omega) s
    simpa using hs.trans this
  | succ j ih =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := h
    have a1 := ih (p+2) R' hR'
    have a2 : p0^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
    have a3 : p ≤ p^e := Nat.le_self_pow (by omega) p
    rw [pow_succ']
    exact Nat.mul_le_mul (hp.trans a3) (a2.trans a1)

private lemma pp_bound {p x : ℕ} (pP : p.Prime) (hx : 2 ≤ x) (hxp : x ≤ p) (e : ℕ) :
    sig (p^e) * (x-1) ≤ x * p^e := by
  rw [sig_pow_geo pP]
  have gm := geo_mul p (by omega) e
  rw [pow_succ] at gm
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p-1, by have := pP.two_le; omega⟩
  simp only [Nat.add_sub_cancel] at gm ⊢
  set G := geo (r+1) e
  set u := (r+1)^e
  have hyr : y ≤ r := by omega
  have h1 : G*y*(r+1) ≤ (G*r)*(y+1) := by
    have := Nat.mul_le_mul_left G hyr
    nlinarith
  have e1 : (G*r)*(y+1) + (y+1) = ((y+1)*u)*(r+1) := by
    calc (G*r)*(y+1) + (y+1) = (r*G+1)*(y+1) := by ring
      _ = (u*(r+1))*(y+1) := by rw [gm]
      _ = ((y+1)*u)*(r+1) := by ring
  have h3 : G*y*(r+1) < ((y+1)*u)*(r+1) := by omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private lemma rest_sig : ∀ j p0 R, Rest j p0 R → ∀ x, 2 ≤ x → x ≤ p0 →
    sig R * (x-1)^(j+1) ≤ x^(j+1) * R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨s, k, sP, hs, _, rfl⟩ := h
    simpa using pp_bound sP hx (by omega) k
  | succ j ih =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    have cop : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cop]
    have a1 := pp_bound pP hx (by omega) e
    have a2 := ih (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^(j+1+1)
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
      _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
      _ = x^(j+1+1) * (p^e * R') := by ring

/- ## prime loop over one residue class mod 6, with cap -/

private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 5268342440069601298024201048590610415545781165 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 127 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 5268342440069601298024201048590610415545781165 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 127 ≤ y → Cover Bd c sc j k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold Concl
    simp only [pL] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hp with rfl | hlt
      · right
        rcases h.1 with g | g
        · left; exact g
        · right
          intro i hi
          exact eLoop_sound (k := fun c' sc' => !okm sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private lemma glue {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} {y z : ℕ}
    (hz : z % 6 = y % 6) (h1 : Cover Bd c sc j k z y) (h2 : Cover Bd c sc j k cap z) :
    Cover Bd c sc j k cap y := by
  intro p hp hpc hmod
  by_cases hpz : p < z
  · exact h1 p hp hpz hmod
  · exact h2 p (by omega) hpc (by omega)

/- ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 22)

private def scan (sc D bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, p => if bound < p then true else
      ((sc*(p+1)-22) % (D*p-sc) != 0) && scan sc D bound k (p+6)

private def quick (Bd c sc p0 : ℕ) : Bool :=
  decide (11 ∣ c ∧ 11 ∣ sc ∧ Bd ≤ c * (max p0 (sc/(2*c-sc)+1))^3) &&
    scan sc (2*c-sc) (min (2*sc/(2*c-sc)) (Nat.sqrt (Bd/c))) 5000 (st 1 p0 c sc)

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || ((decide (j = 0) && quick Bd c sc p0) ||
    (pL Bd c sc j g Bd 11000 (st 1 p0 c sc) && pL Bd c sc j g Bd 11000 (st 5 p0 c sc)))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 127 ≤ p0 → 0 < c → 15 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 22) : Good Bd E 0 (leafB Bd) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [Rest] at hR
  obtain ⟨s, h, sP, hps, hh, rfl⟩ := hR
  have s2 := sP.two_le
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have defm : sig c < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have cs : Nat.Coprime c s := Nat.Coprime.coprime_dvd_right (dvd_pow_self s (by omega)) cop
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  have defn : sig (c*s^(h'+1-1)) < 2*(c*s^(h'+1-1)) := by
    simp only [Nat.add_sub_cancel]
    apply defi
    apply mem_pd
    · exact mul_dvd_mul_left c (pow_dvd_pow s (by omega))
    · have : c*s^h' * 1 < c*s^h' * s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      rw [pow_succ, ← mul_assoc]; simpa using this
  simp only [leafB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨⟨h2, h7⟩, h22⟩
  · omega
  · rcases hE with rfl | rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h7
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h22

private lemma scan_sound {sc D bound p : ℕ} (ub : p ≤ bound) : ∀ k y,
    scan sc D bound k y = true → y ≤ p → y % 6 = p % 6 →
    (sc*(p+1)-22) % (D*p-sc) ≠ 0 := by
  intro k
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    intro y chk lo hy
    simp only [scan, if_neg (by omega : ¬bound < y), Bool.and_eq_true, bne_iff_ne] at chk
    rcases lo.eq_or_lt with rfl|lt
    · exact chk.1
    · exact ih (y+6) chk.2 (by omega) (by omega)

set_option maxHeartbeats 1200000 in
private lemma quick_sound {Bd E c p0 p e R : ℕ}
    (hE : E = 2 ∨ E = 7 ∨ E = 22) (cp : 0 < c) (dc : 15 ∣ c)
    (P : p.Prime) (p6 : p % 6 = 1 ∨ p % 6 = 5) (he : 0 < e) (hr : Rest 0 (p+2) R)
    (cop : Nat.Coprime c (p^e*R)) (top : c*(p^e*R) < Bd)
    (eqn : sig (c*(p^e*R)) = 2*(c*(p^e*R)) + E)
    (defm : sig c < 2*c) (hmx : max p0 (sig c/(2*c-sig c)+1) ≤ p)
    (chk : quick Bd c (sig c) p0 = true) : False := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨hc,hsig,cap⟩,pass⟩ := chk
  simp only [Rest] at hr
  obtain ⟨s,h,S,hs,hh,rfl⟩ := hr
  have size := cap.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hmx 3))
  have small : p^e*s^h < p^3 := Nat.lt_of_mul_lt_mul_left (top.trans_le size)
  have pe := Nat.le_self_pow (by omega : e ≠ 0) p
  have sh := Nat.le_self_pow (by omega : h ≠ 0) s
  have e1 : e = 1 := by
    by_contra ne
    rw [show p^3 = p^2*p by ring] at small
    exact small.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right P.pos (by omega)) (by omega))
  have h1 : h = 1 := by
    by_contra ne
    rw [show p^3 = p*p^2 by ring] at small
    exact small.not_ge (Nat.mul_le_mul pe ((Nat.pow_le_pow_left (by omega : p ≤ s) 2).trans
      (Nat.pow_le_pow_right S.pos (by omega))))
  subst e h
  simp only [pow_one] at top cop eqn
  have ps := (Nat.coprime_primes P S).mpr (by omega)
  rw [sig_mul cop, sig_mul ps, sig_prime P, sig_prime S] at eqn
  have d11 : 11 ∣ 2*(c*(p*s)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hc _) _
  have e11 : 11 ∣ 2*(c*(p*s))+E := eqn ▸ dvd_mul_of_dvd_left hsig _
  have e22 : E = 22 := by omega
  subst E
  have p1 : p % 6 = 1 := by
    rcases p6 with a|a
    · exact a
    have d3 : 3 ∣ c := dvd_trans (by decide : 3 ∣ 15) dc
    have m3 : 3 ∣ 2*(c*(p*s)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d3 _) _
    have t3 : 3 ∣ sig c * ((1+p)*(1+s)) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by omega : 3 ∣ 1+p) _) _
    omega
  set sc := sig c
  set D := 2*c-sc
  have de : 2*c = sc+D := by omega
  have dpos : 0 < D := by omega
  have ab : D*p*s + 22 = sc*(s+p+1) := by nlinarith only [eqn, congrArg (· * (p*s)) de]
  have ub : p ≤ 2*sc/D := by
    apply (Nat.le_div_iff_mul_le dpos).mpr
    apply Nat.le_of_mul_le_mul_right _ S.pos
    have := Nat.mul_le_mul_left sc (show s+p+1 ≤ 2*s by omega)
    nlinarith only [ab,this]
  have root : p ≤ Nat.sqrt (Bd/c) := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le cp).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p (by omega : p ≤ s))).trans top.le
  change max p0 (sc/(2*c-sc)+1) ≤ p at hmx
  have nz := scan_sound (le_min ub root) 5000 _ pass (by unfold st; omega) (by unfold st; omega)
  have val : sc*(p+1)-22 = (D*p-sc)*s := by
    rw [Nat.sub_mul]
    have : D*p*s + 22 = sc*s + sc*(p+1) := by rw [ab]; ring
    omega
  exact nz (by rw [val]; simp)

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 7 ∨ E = 22)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov : (j = 0 ∧ quick Bd c (sig c) p0 = true) ∨
      (Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)) ∧ Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c))))
    (hp0 : 127 ≤ p0) (cpos : 0 < c) (dc : 15 ∣ c) (cop : Nat.Coprime c R)
    (hR : Rest (j+1) p0 R) (top : c*R < Bd) (eqn : sig (c*R) = 2*(c*R) + E)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d) : False := by
  simp only [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have R'ge := rest_ge j (p+2) R' hR'
  have p2 := pP.two_le
  have pR'1 : p+2 ≤ (p+2)^(j+1) := Nat.le_self_pow (by omega) _
  have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
  set sc := sig c with hsc
  have bigR : 2*p ≤ p^e*R' := by nlinarith
  have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have copp : Nat.Coprime c p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R') cop
  have hjump : sc/(2*c - sc) + 1 ≤ p := by
    by_contra hlt
    push Not at hlt
    obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
    rw [show 2*c - sc = D by omega] at hlt
    have hpD : p*D ≤ sc := by
      have h1 := Nat.div_mul_le_self sc D
      have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega)
      omega
    have dcp : sig (c*p) < 2*(c*p) := by
      apply defi
      apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R'))
      have : p < p^e*R' := by omega
      exact Nat.mul_lt_mul_of_pos_left this cpos
    rw [sig_mul copp, sig_prime pP] at dcp
    change sc * (1+p) < 2*(c*p) at dcp
    have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
    have e2 : sc*(1+p) = sc + sc*p := by ring
    omega
  have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pP).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pP).mp hd; omega
    omega
  have pBd : p < Bd := by
    have : p ≤ c*(p^e*R') := by nlinarith
    omega
  have hmx : max p0 (sc/(2*c - sc) + 1) ≤ p := max_le hp hjump
  rcases cov with ⟨rfl,pass⟩|⟨cov1,cov5⟩
  · exact quick_sound hE cpos dc pP p6 he hR' cop top eqn defm hmx pass
  have conc : Concl Bd c sc j g p := by
    rcases p6 with h | h
    · exact cov1 p (by unfold st; omega) pBd (by unfold st; omega)
    · exact cov5 p (by unfold st; omega) pBd (by unfold st; omega)
  unfold Concl at conc
  rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
  · -- abundancy cutoff
    have rs : sig (p^e*R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e*R') :=
      rest_sig (j+1) p (p^e*R') (rest_succ pP le_rfl he hR') x (by omega) hx2
    have Ypos : 0 < (x-1)^(j+2) := pow_pos (by omega) _
    have e1 : sig (c*(p^e*R')) = sc * sig (p^e*R') := sig_mul cop
    have k1 : sc * sig (p^e*R') * (x-1)^(j+2) ≤ sc * (x^(j+2) * (p^e*R')) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left sc rs
    have k2 : sc * (x^(j+2) * (p^e*R')) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      have := Nat.mul_le_mul_right (p^e*R') hx3
      calc sc * (x^(j+2) * (p^e*R')) = sc*x^(j+2)*(p^e*R') := by ring
        _ ≤ 2*c*(x-1)^(j+2)*(p^e*R') := this
    have k3 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      rw [← eqn, e1]; exact k1.trans k2
    have k4 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2)
        = 2*c*(x-1)^(j+2)*(p^e*R') + E*(x-1)^(j+2) := by ring
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by rcases hE with h|h|h <;> omega) Ypos
    omega
  · -- size cutoff
    have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
    have a2 : x ≤ p^e := hx2.trans pe1
    have a3 : x^(j+2) ≤ p^e*R' := by
      rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
    have := Nat.mul_le_mul_left c a3
    omega
  · exact hg' (cop_PRM pP (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    have hb : c*(p+2)^(j+1)*p^(1+i) < Bd := by
      have h1 : (p+2)^(j+1)*p^(1+i) ≤ p^(1+i)*R' := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ R'ge
      have h2 := Nat.mul_le_mul_left c h1
      calc c*(p+2)^(j+1)*p^(1+i) = c*((p+2)^(j+1)*p^(1+i)) := by ring
        _ ≤ c*(p^(1+i)*R') := h2
        _ < Bd := top
    have hl := hloop i hb
    have copp' : Nat.Coprime c (p^(1+i)) := Nat.Coprime.pow_right _ copp
    have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
    have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
    have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
    rw [hN] at top eqn defi
    have hok : okm (sc * geo p (1+i)) = true := by
      apply okm_true (N := c*p^(1+i)*R') (sR := sig R')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
      rw [← hsig, ← sig_mul cop2]; exact eqn
    rw [hok] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [← hsig] at hl
    exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
      (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 7 ∨ E = 22)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | hs
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · refine step_core hE hg ?_ hp0 cpos dc cop hR top eqn defi
    rcases hs with fast|⟨h1,h5⟩
    · exact Or.inl fast
    have st1 : 127 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 127 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact Or.inr ⟨pL_sound 11000 _ h1 st1, pL_sound 11000 _ h5 st5⟩

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 22) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)


private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig9 : sig 9 = 13 := by decide
private lemma sig125 : sig 125 = 156 := by decide
private lemma sig121 : sig 121 = 133 := by decide

private def chainB : List ℕ := [1,3,5,9,11,15,25,33,45,55,75,99,121,125,165,225,275,363,375,495,605,825,1089,1125,1375,1815,2475,3025,4125,5445,9075,12375,15125,27225,45375]

-- Split the largest prefix into residue-class intervals to bound kernel memory.
private def SplitCover : Prop :=
  Cover (10^21) 86439375 172844672 1 (srch (10^21) 1) (10^21) 5077 ∧
  Cover (10^21) 86439375 172844672 1 (srch (10^21) 1) (10^21) 5075

set_option maxHeartbeats 0 in
private lemma parts : SplitCover := by
  constructor
  · refine glue (z:=6601) (by decide) ?_ ?_
    · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
    refine glue (z:=7801) (by decide) ?_ ?_
    · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
    refine glue (z:=9001) (by decide) ?_ ?_
    · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
    refine glue (z:=10801) (by decide) ?_ ?_
    · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
    refine glue (z:=12601) (by decide) ?_ ?_
    · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
    exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)
  · exact pL_sound 3000 _ (by as_aux_lemma => decide +kernel) (by decide)

private lemma prefix_good {c v E R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 22)
    (special : v = 127 ∧ c = 86439375 ∧ sig c = 172844672)
    (cop : Nat.Coprime c R) (hR : Rest 2 (v+2) R) (top : c*R < 10^21)
    (eqn : sig (c*R) = 2*(c*R) + E) (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d) : False := by
  obtain ⟨rfl,rfl,hs⟩ := special
  refine step_core hE (srch_good hE 1) ?_ (by decide) (by decide) (by decide) cop hR top eqn defi
  rw [hs]
  exact Or.inr parts

private def tupc (v : ℕ) : Bool :=
  eLoop (10^21) (9*121*v*(v+2)^3) 5 9 13 (fun F1 S1 =>
    eLoop (10^21) (F1*v*(v+2)^3) 11 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*(v+2)^3) v F2 S2 (fun F3 S3 =>
        !okm S3 || decide (v = 127 ∧ F3 = 86439375 ∧ S3 = 172844672) ||
          srch (10^21) 2 F3 S3 (v+2)) 40 (v^1) (geo v 1)) 40 (11^2) (geo 11 2))
    40 (5^3) (geo 5 3)

set_option maxHeartbeats 1600000 in
private lemma excl {v : ℕ} (V : v.Prime) (vlo : 127 ≤ v) (t0 : tupc v = true)
    {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 22) (hR : Rest 2 (v+2) R)
    (top : 9*5^(3+x)*11^(2+y)*v^(1+z) * R < 10^21)
    (eqn : sig (9*5^(3+x)*11^(2+y)*v^(1+z) * R) = 2*(9*5^(3+x)*11^(2+y)*v^(1+z) * R) + E)
    (defi : ∀ d ∈ (9*5^(3+x)*11^(2+y)*v^(1+z) * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < (v+2) → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 2 (v+2) R hR q hq hlt)
  have c9 : Nat.Coprime 9 R := by
    rw [show (9:ℕ) = 3^2 by norm_num]
    exact Nat.Coprime.pow_left 2 (cpR 3 (by norm_num) (by omega))
  have c5 : Nat.Coprime 9 (5^(3+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c11 : Nat.Coprime (9*5^(3+x)) (11^(2+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have cv : Nat.Coprime (9*5^(3+x)*11^(2+y)) (v^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_small V (by decide) (by omega))
      (Nat.Coprime.pow_left _ (cop_small V (by decide) (by omega))))
      (Nat.Coprime.pow_left _ (cop_small V (by decide) (by omega))))
  have hsig : sig (9*5^(3+x)*11^(2+y)*v^(1+z))
      = 13*geo 5 (3+x)*geo 11 (2+y)*geo v (1+z) := by
    rw [sig_mul cv, sig_mul c11, sig_mul c5, sig9, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo V]
  have cop : Nat.Coprime (9*5^(3+x)*11^(2+y)*v^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c9
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR 11 (by norm_num) (by omega))))
      (Nat.Coprime.pow_left _ (cpR v V (by omega)))
  have Rge : (v+2)^(2+1) ≤ R := rest_ge 2 (v+2) R hR
  have p11 : 121 ≤ 11^(2+y) := by
    calc 121 = 11^2 := by norm_num
      _ ≤ 11^(2+y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pv : v ≤ v^(1+z) := Nat.le_self_pow (by omega) v
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 3 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(3+x)) p11) pv) Rge
    calc 9*121*v*(v+2)^3*5^(3+x) = 9*5^(3+x)*121*v*(v+2)^(2+1) := by ring
      _ ≤ 9*5^(3+x)*11^(2+y)*v^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 2 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^(3+x)*11^(2+y)) pv) Rge
    calc 9*5^(3+x)*v*(v+2)^3*11^(2+y) = 9*5^(3+x)*11^(2+y)*v*(v+2)^(2+1) := by ring
      _ ≤ 9*5^(3+x)*11^(2+y)*v^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by omega) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (9*5^(3+x)*11^(2+y)*v^(1+z)) Rge
    calc 9*5^(3+x)*11^(2+y)*(v+2)^3*v^(1+z) = 9*5^(3+x)*11^(2+y)*v^(1+z)*(v+2)^(2+1) := by ring
      _ ≤ 9*5^(3+x)*11^(2+y)*v^(1+z)*R := this
      _ < 10^21 := top)
  have d15 : 15 ∣ 9*5^(3+x)*11^(2+y)*v^(1+z) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
      (by decide : (3:ℕ) ∣ 9) (dvd_pow_self 5 (by omega))) _) _
  have hok : okm (13*geo 5 (3+x)*geo 11 (2+y)*geo v (1+z)) = true := by
    apply okm_true (N := 9*5^(3+x)*11^(2+y)*v^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left d15 _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t3
  rcases t3 with special|general
  · exact prefix_good hE special cop hR top eqn defi
  · exact srch_good hE 2 _ (v+2) R general (by omega) (by positivity) d15 cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f h v p q s : ℕ) (checked : tupc v = true) (vmax : v < 181)
    (V : v.Prime) (P : p.Prime) (Q : q.Prime) (Sp : s.Prime)
    (oV : Odd v) (oP : Odd p) (oQ : Odd q)
    (hv : 127 ≤ v) (hp : v+2 ≤ p) (hq : p+2 ≤ q) (hs : q+2 ≤ s)
    (ha : 3 ≤ a) (hb : 2 ≤ b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hh : 0 < h) :
    let n := 9*5^a*11^b*v^c*p^e*q^f*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  let B : ℕ := 136125
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+3 := ⟨a-3, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+2 := ⟨b-2, by omega⟩
  set M := 5^a'*11^b'*v^c*p^e*q^f with hM
  have en : n = B * M * s^h := by simp only [n, hM, B]; ring
  rw [en] at top hw hdef
  have top' : 136125*M*s < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) s)) top
  have mlo : 127*129*q ≤ M := by
    have k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 1 ≤ 5^a'*11^b' by exact Nat.succ_le_of_lt (by positivity))
      (hv.trans (Nat.le_self_pow (by omega : c ≠ 0) v)))
      ((show 129 ≤ p by omega).trans (Nat.le_self_pow (by omega : e ≠ 0) p)))
      (Nat.le_self_pow (by omega : f ≠ 0) q)
    simpa only [one_mul] using k
  have qW : q ≤ 670000 := by
    by_contra! bad
    have k : 136125*(127*129*670000)*670000 ≤ 136125*M*s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega : 670000 ≤ q)).trans mlo)) (by omega)
    omega
  have big : (s+2)*23 ≤ 133599*M := by
    have k : 136125*2100000*s ≤ 136125*M*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have mx : bounded 670000 M := by
    exact bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr V (by omega) c)) (bound_pwr P (by omega) e)) (bound_pwr Q qW f)
  have cop : Nat.Coprime (B * M) s := by
    change Nat.Coprime (9*125*121 * (5^a'*11^b'*v^c*p^e*q^f)) s
    simp only [Nat.coprime_mul_iff_left]
    repeat' first | constructor | apply Nat.Coprime.pow_left | exact cop_small Sp (by omega) (by omega)
  have oddM : Odd M := by
    exact (((((show Odd 5 by decide).pow).mul (show Odd 11 by decide).pow).mul oV.pow).mul oP.pow).mul oQ.pow
  have oddm : Odd (B * M) := (show Odd 136125 by decide).mul oddM
  have vd : v ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _) _) _
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 22 → False := by
      intro h3
      have eN : B*M*s^h = 9*5^(3+a')*11^(2+b')*v^(1+(c-1)) * (p^e*(q^f*s^h)) := by
        rw [hM, show 1+(c-1) = c by omega]; unfold B; ring
      rw [eN] at hE top hdef
      exact excl V hv checked h3 (rest_succ P hp he (rest_succ Q hq hf (rest_zero Sp hs hh)))
        top hE.symm (fun d hd => deficient_sig (hdef d hd))
    interval_cases E
    · exact ⟨{1}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1,3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1,5}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,5}, by decide, by decide⟩
    · exact ⟨{9}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact ⟨{11}, by decide, by decide⟩
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{15}, by decide, by decide⟩
    · exact ⟨{5,11}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{3,15}, by decide, by decide⟩
    · exact ⟨{3,5,11}, by decide, by decide⟩
    · exact ⟨{9,11}, by decide, by decide⟩
    · exact ⟨{1,9,11}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  have sigB : sig B = 269724 := by
    change sig (9*125*121) = _
    rw [sig_mul (by decide : Nat.Coprime (9*125) 121), sig_mul (by decide : Nat.Coprime 9 125),
      sig9, sig125, sig121]
  exact concludeTop (B:=B) (K:=25) (L:=23) (S:=133599) (W:=670000) Sp cop hh (by omega)
    mx (by omega) oddm (by decide) ⟨v,vd,by omega,by omega⟩ (by rw [sigB]; unfold B; decide)
    (by unfold B; decide) (by unfold B; decide) big chainB (by unfold B; decide +kernel)
    start (by unfold B; decide) initial (by decide) small hw hdef

private lemma caseH {v : ℕ} (choice : v = 127 ∨ v = 151) (checked : tupc v = true) :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,3,false),(11,2,false),(v,1,false)] (v+2) 3 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨s,k⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hs,_,S,oS,hk,_⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 9*5^e1*11^e2*v^e3*p^a*q^b*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  have V : v.Prime := by rcases choice with rfl|rfl <;> decide
  exact boxH e1 e2 e3 a b k v p q s checked (by omega) V P Q S (V.odd_of_ne_two (by omega))
    oP oQ (by omega) hp hq hs he1 he2 he3 ha hb hk top hw hdd

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  constructor
  · exact caseH (Or.inl rfl) (by decide +kernel)
  · exact caseH (Or.inr rfl) (by decide +kernel)
