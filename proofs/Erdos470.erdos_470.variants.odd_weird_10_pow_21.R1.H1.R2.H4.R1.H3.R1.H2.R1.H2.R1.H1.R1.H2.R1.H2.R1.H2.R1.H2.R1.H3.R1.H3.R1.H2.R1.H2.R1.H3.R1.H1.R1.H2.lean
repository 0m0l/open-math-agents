import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1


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
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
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
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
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
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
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
    push_neg at c1 c2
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
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 55*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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

/-! ## leaf check for excess E (largest prime s ≥ p) -/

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

/-! ## congruence filter: slot primes other than 3, 5 do not divide sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 13 != 0 && x % 23 != 0 && x % 31 != 0 && x % 43 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 398567 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 30) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ P0 are coprime to the product of the odd primes below P0 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) :
    Nat.gcd p 2180460221945005 = 1 := by
  have e : PL.prod = 2180460221945005 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 45 := by decide
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

/-! ## the remaining part: j+1 prime powers with increasing primes ≥ p0 -/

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

/-! ## prime loop over one residue class mod 6, with cap -/

private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 2180460221945005 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 45 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 2180460221945005 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 45 ≤ y → Cover Bd c sc j k cap y := by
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

/-! ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 30

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 45 ≤ p0 → 0 < c → 398567 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 30) : Good Bd E 0 (leafB Bd) := by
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
  simp only [leafB, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h30
  · omega
  · subst hE
    exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h30

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 30)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 45 ≤ p0) (cpos : 0 < c) (dc : 398567 ∣ c) (cop : Nat.Coprime c R)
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
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by omega) Ypos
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

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 30)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 45 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 45 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 30) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## box [(3, 1, True), (5, 1, True), (13, 1, True), (23, 1, True), (31, 1, True), (43, 1, True)] + 5 free primes ≥ 45 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private def chainB : List ℕ := [1,3,5,13,15,23,31,39,43,65,69,93,115,129,155,195,215,299,345,403,465,559,645,713,897,989,1209,1333,1495,1677,2015,2139,2795,2967,3565,3999,4485,4945,6045,6665,8385,9269,10695,12857,14835,17329,19995,27807,30659,38571,46345,51987,64285,86645,91977,139035,153295,192855,259935,398567,459885,1195701,1992835]

private lemma certB : testChain 5978505 39 31 5375607 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 5978505 = 11354112 := by
  rw [show (5978505 : ℕ) = 3*5*13*23*31*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*23*31) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*13*23) (31)),
    sig_mul (by decide : Nat.Coprime (3*5*13) (23)),
    sig_mul (by decide : Nat.Coprime (3*5) (13)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13),
    sig_prime (by norm_num : Nat.Prime 23),
    sig_prime (by norm_num : Nat.Prime 31),
    sig_prime (by norm_num : Nat.Prime 43)]

private lemma sigA : sig 5978505 = 11354112 := by
  rw [show (5978505 : ℕ) = 3*5*13*23*31*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*23*31) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*13*23) (31)),
    sig_mul (by decide : Nat.Coprime (3*5*13) (23)),
    sig_mul (by decide : Nat.Coprime (3*5) (13)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13),
    sig_prime (by norm_num : Nat.Prime 23),
    sig_prime (by norm_num : Nat.Prime 31),
    sig_prime (by norm_num : Nat.Prime 43)]

/-! ## level-2 table: every second-prime node of the search, bucketed by c % 61 -/

private def T2_0 : List (ℕ × ℕ × ℕ) := []

set_option maxHeartbeats 0 in
private lemma ch2_0 : T2_0.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_1 : List (ℕ × ℕ × ℕ) := [(2105456084355,4185579847680,129),(3128772871185,6170460291072,109),(3767707657545,7410601820160,99),(3831163509615,7548758654976,115),(3501484829895,6896396795904,115),(3568587570015,7041366097920,153),(191665591280085,377989333843968,115),(230944763711415,455140025303040,99),(175916869924965,347370427514880,109),(4985038888635,9816492736512,159),(4140419616255,8166785679360,181),(124054474965915,245751579279360,91),(412205311082955,810586314768384,105),(4300153312845,8469259223040,169),(365777508696015,720088682987520,105),(132817946950065,262925127843840,115),(245444790598215,484623111684096,91),(97371653859285,193426789957632,103),(102205239280755,202959747809280,111),(264866657597295,522536671641600,111),(339147202777305,668197847826432,103),(6321988047765,12425940172800,153),(267027074078115,528491585470464,103),(159348328136205,316372203012096,85),(481847014663365,945846216032256,109),(268554390793455,530465838465024,109),(5995956256095,11771943321600,151),(213377703974565,420680204550144,153),(525156727767555,1029436460236800,111),(390555924862935,769421572964352,133),(94903440027045,189486867677184,73),(176937269201355,352893430923264,111),(109712723020485,218445848248320,141),(87053148810615,173685213757440,91),(216251451757965,426489513246720,165)]

set_option maxHeartbeats 0 in
private lemma ch2_1 : T2_1.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_2 : List (ℕ × ℕ × ℕ) := [(2656243792995,5253229707264,103),(5158008995295,10129684561920,165),(2037731579715,4046605516800,111),(2616857402055,5188375019520,141),(3199630112445,6343769456640,195),(2958935501145,5836921896960,91),(3352070032935,6621718118400,151),(4159491047205,8201120514048,133),(3545355099585,7004306276352,169),(4125210299535,8181500608512,279),(3888162576285,7662663106560,153),(215999194717995,425528773705728,109),(195863996416335,386181053153280,111),(4581800683395,8992456704000,111),(4571589396855,8977741774848,115),(5750263614615,11256920801280,109),(320456279756535,630883239985152,103),(219716832396165,432980795326464,133),(189977919103635,375439154872320,91),(369518594070795,727156481458176,103),(449119219538145,882108636659712,105),(298809811046955,587451854094336,115),(163325002479015,322890507878400,151),(170543652685185,337895239385088,103),(235526092092915,466316104826880,99),(4776544505265,9417554657280,193),(287674403075085,568529681448960,103),(333049713570795,656837650022400,105),(5308260782955,10423074816000,151),(245838762120705,486434137964544,129),(297547258404045,588155718205440,111),(147213051074115,291524001398784,159),(291569279512485,576308565245952,133),(327686600004465,643698035785728,133),(292168098530295,574126123253760,141),(644812691056365,1261059663790080,111),(5319930824715,10437789745152,153),(458704700088765,903722278846464,129),(103402255551855,206206297178112,75)]

set_option maxHeartbeats 0 in
private lemma ch2_2 : T2_2.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_3 : List (ℕ × ℕ × ℕ) := [(1825590308295,3629682524160,91),(2529439701945,5003075911680,103),(3916715916165,7769482592256,265),(3689150101845,7259365048320,109),(4157410527465,8171690655744,109),(5116542084615,10071551508480,141),(189818293020135,374478596997120,129),(222204847036965,438188381503488,103),(4652657924655,9133066027008,115),(4207737582555,8283960115200,153),(326138968329135,641798174932992,99),(4739453860245,9339075035136,169),(399889985364285,786115115089920,103),(129384252388365,256159802916864,103),(303094282741185,595629675970560,115),(4328084888205,8549918834688,213),(486033127993335,953630958551040,105),(151984017634215,300732731228160,111),(211736819578245,418979403988992,99),(111963068173515,222346666967040,115),(4341943062795,8564088766464,195),(385009223365065,758039575265280,109),(4499488626555,8894357176320,241),(461485924528785,906740065566720,111),(136548928651395,271496982822912,175),(5623459523565,11025296916480,141),(5785381352985,11330495447040,133),(371449364217555,728793653575680,133),(199728346607205,397021868457984,105),(158385764917185,313665064796160,181),(155986112580285,310877403217920,99),(111901071076665,222925726679040,81),(77826007892685,154987443781632,85)]

set_option maxHeartbeats 0 in
private lemma ch2_3 : T2_3.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_4 : List (ℕ × ℕ × ℕ) := [(1891341906285,3767021862912,129),(2935081266195,5812397015040,159),(2508395364345,4970376069120,115),(2851202841045,5646172815360,141),(3223914799755,6351944417280,91),(3205680359505,6337229488128,153),(3571098542115,7063165992960,181),(3862849586115,7622333300736,169),(4671729355605,9172305838080,111),(197612529773685,390120021688320,85),(349153857048165,686549408219136,103),(235228721254215,463160570019840,129),(4980985462245,9769895460864,115),(145390551652905,287526309396480,111),(5228244472035,10251400642560,115),(256441210285845,505298313805824,129),(5625755269485,11015759462400,111),(366486057194595,720385706557440,111),(122833819686045,243551697371136,133),(132500990528985,262412603228160,129),(190258944709665,376187163770880,109),(352711761029745,694788269801472,105),(275464837109865,544035455631360,99),(237931065299265,470283004477440,111),(222700202047245,438842105856000,151),(175831855583865,349277918330880,91),(318325982983905,627044005969920,133),(546160937641995,1070402096332800,111),(685444344802815,1339948806045696,109),(169215671283555,335791413264384,175),(296457783480885,582522261995520,141),(4976609196585,9809952768000,201),(634090326037935,1241662071767040,115),(284501825697765,565478377390080,133),(137437418193465,273619202605056,85)]

set_option maxHeartbeats 0 in
private lemma ch2_4 : T2_4.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_5 : List (ℕ × ℕ × ℕ) := [(1682847522915,3355003846656,115),(2480057250645,4904976384000,91),(3344369718495,6587201617920,99),(3770326242735,7440849174528,165),(4405614141045,8652378341376,109),(1374320793885,2742426796032,75),(209297996076585,412502382673920,115),(287000781002715,564280745656320,109),(4355287085955,8560818782208,133),(4427495469345,8718595522560,159),(5062053990045,9940752138240,129),(228172100490555,450031310733312,115),(415531703436915,816053183447040,99),(153440799947565,303466665148416,103),(161057690328795,318422891888640,111),(4459588084185,8828957491200,271),(117894582124215,233711224750080,115),(110115769913565,218445848248320,85),(142896917217405,282939384397824,129),(106018126500585,210644210810880,109),(134006533529115,265487750922240,141),(132575494658295,263331014639616,85),(349027052957115,687850725703680,103),(279630420253665,550644093812736,133),(347410752173355,685092493983744,111),(263777397900315,518808889589760,141),(211652427001665,420376096014336,105),(366411768291465,722521415024640,111),(354836545620765,698555836661760,129),(425402370633045,838121898442752,115),(264940025810655,522482171904000,151),(167841631479405,332115950960640,181),(5959188450345,11673843793920,141),(6743998758705,13188936499200,133),(642001263209085,1255167515492352,115),(6173625467685,12138181558272,175),(423430862953215,833843532791808,133),(117963143619555,235762594873344,91),(267392922713085,531601340497920,129),(77271896135265,154386856673280,81),(4768114813215,9417554657280,241),(88893069595395,177128507179008,129)]

set_option maxHeartbeats 0 in
private lemma ch2_5 : T2_5.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_6 : List (ℕ × ℕ × ℕ) := [(1551667166205,3090135121920,85),(2670532419945,5281024573440,115),(3085548280035,6103970611200,141),(3256952018385,6448408952832,175),(3488894098365,6866966937600,91),(3359064883785,6621718118400,109),(4064373032655,8004921458688,129),(4285374448485,8449639317504,153),(4529715947835,8892722184192,109),(4731024168195,9319455129600,151),(224003815062495,441693123379200,91),(159680003636595,315510153412608,115),(4527527815005,8894357176320,129),(295344239096595,581440805535744,103),(4180344072645,8240360325120,169),(149144144060145,294901895135232,109),(165594526676085,327267972218880,111),(377851434339795,742215576453120,103),(106118888223855,210644210810880,91),(5390381527635,10562049146880,115),(491004159244755,962991015985152,103),(187197232729065,371107788226560,91),(290113872255285,572741012422656,103),(137397517651095,273084015181824,99),(217614467198895,432053209792512,105),(312435015254115,617661876142080,111),(5166462601365,10147851141120,153),(128655926995245,255893707948032,165),(249906931504035,492023631052800,151),(376162925172645,744241876697088,129),(218912759344695,431961559400448,159),(6267822792465,12301680771072,153),(386072978759715,763395809476608,133),(6127052913735,11998117232640,141),(457215012083895,895164730048512,129),(104659403626245,208422256508928,109),(99624509984415,198761905520640,75),(6431203377105,12589439385600,141),(7121194596165,13917052993536,129)]

set_option maxHeartbeats 0 in
private lemma ch2_6 : T2_6.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_7 : List (ℕ × ℕ × ℕ) := [(2000342009445,3973030871040,109),(1828208893485,3629682524160,75),(2077656036105,4120180162560,85),(2602807915305,5166575124480,159),(2842773148995,5633092878336,153),(2696168249385,5336614305792,129),(3425545859385,6775407378432,169),(3575797647045,7041366097920,115),(4158570357435,8171690655744,103),(4497730946085,8828957491200,109),(184074874793745,363166222712832,115),(270907279264245,532931815342080,103),(4064480645745,7998744821760,141),(4152005958945,8174960640000,151),(188575864025055,372092870983680,133),(4976932035855,9785427886080,141),(250653921789765,494810384302080,91),(195921425935365,387627203690496,85),(93515350736145,185841425645568,99),(228527522612805,450294998630400,141),(210995473001235,418029337313280,111),(100073184827655,198941754654720,103),(133395530318115,265015874027520,81),(632981265532395,1238131306266624,109),(381834673081095,749919296028672,129),(423981758274945,836488132558848,129),(5482390719585,10790948044800,181),(6460486094595,12643394125824,133),(405566432377665,801094367969280,133),(277191596752005,545326191083520,153),(69347423628795,138381646233600,91),(348869722619535,687640901713920,141)]

set_option maxHeartbeats 0 in
private lemma ch2_7 : T2_7.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_8 : List (ℕ × ℕ × ℕ) := [(1674417830865,3335383941120,103),(4768437652485,9380767334400,151),(5311823971935,10423074816000,151),(2874243999315,5709392510976,195),(2449016852685,4855926620160,133),(3079928485335,6088710684672,115),(3180582595515,6278369771520,129),(3696981943395,7324764733440,225),(3492756212595,6896396795904,153),(242638169468955,477897026568192,99),(184824053212305,364738948890624,109),(162691089636855,321455438954496,129),(5090093178495,9981626941440,111),(403381324671195,792737378205696,103),(384297888883155,756093117136896,105),(131505820543695,260527820636160,91),(235396179179265,463417263783936,133),(191967577524645,380026670284800,85),(165736241158605,327668772372480,141),(279406094789055,549883459141632,129),(5246179987035,10300450406400,141),(154395148700715,306522874183680,111),(215894810020695,427865449955328,99),(299180251173765,591153885020160,105),(267288215176515,529340146384896,111),(423271452095895,833220600791040,111),(5506567793805,10790948044800,133),(159434418608205,316493056180224,165),(209415748711065,412992335314944,159),(5959511289615,11719623573504,169),(551746941831735,1080908283248640,111),(5448946962615,10681948569600,141),(5117080150065,10055201587200,165),(133689577108035,265692760768512,193),(670602670269285,1311242568007680,111),(5805612613905,11390445158400,153),(349848654985245,687078191923200,141),(4725404373495,9339075035136,253),(74075356909905,147607089315840,81),(4987980313095,9809952768000,181)]

set_option maxHeartbeats 0 in
private lemma ch2_8 : T2_8.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_9 : List (ℕ × ℕ × ℕ) := [(102594129073995,205214401953792,85),(2014415410215,4002460729344,109),(2768591858955,5493573550080,169),(2665749615945,5297374494720,181),(2254380643905,4473338462208,115),(2425784382255,4806876856320,99),(3187254607095,6284728074240,111),(3284991206835,6485468774400,141),(3902774042505,7688550481920,115),(224906378005335,442897295081472,109),(4902021368205,9613753712640,109),(295258495377885,580303532261376,103),(179205035717955,353803213209600,111),(5819578401585,11444944896000,151),(196420535446785,387468609454080,141),(5221488761385,10251400642560,133),(467639599725285,918113070809088,105),(115730949207705,229650449301504,85),(119083168703265,236171342905344,129),(129802831437435,257757871472640,75),(147397607523465,291781240160256,133),(308606105640885,608042672455680,129),(235500587790585,467084551127040,105),(273574099032585,540289279918080,111),(192471685066245,380069770493952,159),(217366072273155,428470578708480,153),(490853500918755,963361886699520,111),(509218499760945,999864720949248,111),(191586950025315,378243166371840,165),(373077251344005,737596859940864,129),(613207324373865,1200817924669440,111),(5526368602365,10859617714176,165),(366012499813545,720385706557440,133),(569878647451815,1117495864590336,115),(637874875144065,1247991535042560,115),(7190808308385,14121972006912,165),(158026098056385,314350126497792,91),(6368070364305,12517499731968,175),(91692851314935,182663773028352,133),(75580899910035,150682237009920,99),(5050814400645,9921132232704,165)]

set_option maxHeartbeats 0 in
private lemma ch2_9 : T2_9.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_10 : List (ℕ × ℕ × ℕ) := [(2525816727915,5003075911680,103),(2626470838095,5188375019520,85),(2528734238355,5003075911680,109),(3045133586235,6008596070400,99),(2829967191285,5591673077760,115),(3346366539165,6621718118400,181),(3451396915005,6827727126528,175),(3694279659135,7283889930240,133),(3655622645805,7210315284480,141),(4479819345105,8828957491200,151),(289578210164295,570040005427200,91),(5104166579265,10006151823360,109),(4239854111415,8371159695360,193),(248605422922545,489739955798016,115),(4797827983065,9417554657280,129),(144756638810745,286296250318848,115),(135205439007795,267596164104192,99),(4745312795145,9316185145344,133),(168632085496485,333723693219840,81),(155693656072695,307904624197632,129),(198373186921845,392937658122240,91),(255351436437435,505359716843520,103),(5302557289185,10437789745152,169),(295628397439245,583855688908800,105),(5816768504235,11440584916992,165),(234708591319215,463777779548160,141),(257371812417135,506581873459200,151),(346235533531485,679302169362432,133),(656064201595335,1282369288273920,111),(6743078068935,13184576520192,129),(638494224348045,1249830901186560,111),(432938108787405,848050796888064,129),(6291593328345,12322390671360,141),(231982177813035,457371062894592,159),(86033718052035,171636023623680,111),(94878150950895,189123899424768,99),(78697638050655,156832532398080,103),(128788374795015,256518002442240,85),(79887252932565,159153403723776,73)]

set_option maxHeartbeats 0 in
private lemma ch2_10 : T2_10.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_11 : List (ℕ × ℕ × ℕ) := [(2248760849205,4473338462208,153),(2310028568445,4570711326720,81),(2828616049155,5591673077760,115),(3277183279305,6474568826880,111),(3043053066495,6003691094016,109),(3215186182455,6351944417280,141),(3664482790215,7210315284480,99),(188278708412535,371493373870080,111),(4442728700085,8759197827072,165),(5150224981785,10094441398272,109),(4026983462385,7946061742080,181),(330669264191955,649288891367424,109),(4182340893315,8240360325120,169),(118915627079145,235739477901312,99),(239796107762055,471999064965120,133),(245426902911255,484534004613120,103),(355756207087905,700626826690560,105),(94703937315195,188199038877696,103),(198278475445635,392937658122240,91),(241080541733265,477284177018880,103),(264447612224835,520090723418112,133),(5344239426045,10491199488000,141),(179891595275145,356681162686464,129),(247424668185045,490438778683392,105),(154982620516035,307821602930688,85),(157540547794305,311614966333440,153),(226363160318685,446274507571200,151),(5930659024485,11614984077312,129),(451438879478145,884512075087872,115),(320821207701735,636163174563840,133),(88183301481795,175536842342400,91),(4655706962205,9172305838080,199),(449447678602845,886002234163200,129)]

set_option maxHeartbeats 0 in
private lemma ch2_11 : T2_11.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_12 : List (ℕ × ℕ × ℕ) := [(2272208545815,4502768320512,103),(2531137597365,5003075911680,91),(2725881419235,5395474022400,111),(3068688895935,6077810737152,165),(2909684576955,5746997329920,115),(3788584597005,7477363998720,141),(3557371894635,7004306276352,109),(3548619363315,7017386213376,175),(4283831994195,8412034498560,99),(3779832065685,7455564103680,153),(3981140286045,7828342308864,115),(275042659000785,541074076139520,99),(228400419596505,450526985846784,109),(255608392582335,503530160652288,115),(279067364652765,550112721371136,91),(5508457001385,10790948044800,111),(4932978067095,9679153397760,129),(331785319548345,651361107640320,111),(182659690918185,360879277473792,133),(392213525159235,769554007326720,109),(415884016736565,817397964472320,105),(463944166214685,909214081155072,103),(110710236579735,219565545357312,103),(311818607474595,613743072509952,115),(203961164018235,403852593070080,91),(4243716225645,8387509616640,229),(316094219024415,623276984107008,103),(400408082607585,788205180026880,109),(302370979292265,594468604477440,129),(139711749108555,276763292467200,151),(345855743022855,682235617738752,109),(6618569723805,12938510204928,115),(4707600385605,9270405365760,181),(147767724811005,292754060476416,169),(5132827532235,10094441398272,169),(4889215410495,9613753712640,169),(421494389312685,829006408581120,129),(238516887047205,470075814641664,159),(140123118080595,279789662896128,99),(84931114331895,169133123174400,111),(82137598085595,163574331604992,75)]

set_option maxHeartbeats 0 in
private lemma ch2_12 : T2_12.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_13 : List (ℕ × ℕ × ℕ) := [(1677144029145,3335383941120,81),(2071737316155,4113640194048,103),(2174579559165,4316379217920,111),(2497693840395,4940401213440,99),(2825913764895,5591673077760,115),(3030139495695,5988976164864,133),(3417439006605,6729627598848,99),(4305820935585,8475799191552,129),(3935297109705,7743322718208,129),(4539951148395,8946676924416,153),(222626774048835,438885024399360,91),(219416053809615,432859260911616,99),(215411770730715,424409076596736,129),(312889441419165,615643205861376,109),(267667300221555,527603693912064,99),(237519206089815,468699560017920,85),(5036657300805,9891702374400,133),(149273267811135,295214178631680,129),(400298054201565,785875316244480,109),(5602654326165,11022026932224,159),(5710602212445,11183346155520,115),(343960927605165,675046966099968,115),(263736684281265,522805082849280,111),(164345856121785,325659775795200,151),(196889226324765,390120021688320,141),(4574231896065,9033876504576,225),(523708745813565,1027638740975616,111),(615295233546045,1204202358374400,111),(88047852472515,175283418562560,115),(421532424561495,825966140719104,133),(260826467617365,513336298438656,153),(6565432771365,12841228173312,133),(6491036255145,12703888834560,141),(82238359808865,163834386186240,85)]

set_option maxHeartbeats 0 in
private lemma ch2_13 : T2_13.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_14 : List (ℕ × ℕ × ℕ) := [(1507306659105,3001845547008,73),(619275554776905,1211126550036480,111),(2171769661815,4316379217920,133),(2386936056765,4725127249920,103),(2551046019015,5047220699136,99),(1623277699095,3237284413440,111),(3097349848905,6130130485248,153),(2937616152315,5807492038656,129),(4228614522015,8338459852800,151),(3896018331855,7662663106560,115),(201889217454405,398028614860800,111),(4390536351435,8625673469952,115),(4882866238185,9591953817600,129),(5522530402155,10815472926720,109),(220095211977615,434240738426880,111),(4097326552215,8088306057216,195),(307764941944395,606142720770048,99),(142722835108815,282298558316544,109),(5132313380805,10065011539968,115),(359761542383685,707287784620032,109),(273100541651535,538470124093440,91),(113721322579995,225510830899200,111),(213466628257935,421829604016128,85),(156015742051065,309185186365440,85),(163789448618445,324644445683712,99),(5098032633135,10014326784000,151),(233565357679095,461732404396032,109),(265310788776735,525470120017920,105),(536139636033885,1050940240035840,109),(254440144877295,500605068902400,141),(406598525609835,800152885002240,115),(237029171948985,470524574564352,111),(6184805272035,12139816550400,151),(280597084727115,551611373322240,141),(4537141251045,8968476819456,243),(6364961541705,12452100046848,129),(408661205490915,800936863727616,129),(199121958802065,393202526846976,169),(73441444067745,146377030238208,85)]

set_option maxHeartbeats 0 in
private lemma ch2_14 : T2_14.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_15 : List (ℕ × ℕ × ℕ) := [(1620467801745,3226384465920,81),(1826152287765,3631862513664,99),(2134679016795,4237899595776,109),(480197939715195,942926937587712,115),(3265943689905,6474568826880,199),(3695547102195,7283889930240,111),(3377538464235,6654417960960,111),(3481110084855,6866966937600,141),(203887090341285,401888286277632,103),(184880968579905,364726550200320,111),(4389185209305,8620495994880,115),(4808577335055,9472054394880,159),(168490394927985,332869863997440,129),(178063476059235,351591886356480,141),(269038745354535,529448600862720,115),(4944241570515,9711853240320,133),(128116426704045,253699684761600,111),(122640259608165,243159299260416,85),(4465040480745,8783177711616,159),(156197464689045,308944842522624,133),(279010796038455,551743626018816,105),(202856479778355,401266308022272,129),(5135338504335,10071551508480,133),(4953723479445,9728203161600,151),(5009885555415,9854097555456,165),(409633573458135,805991169392640,111),(375030440884515,738333832642560,115),(4772108454555,9384854814720,165),(4513908780615,8894357176320,193),(461627985764595,907284654194688,111),(144228378108945,285783725703168,165),(604005412747035,1182307770040320,109),(539619604224285,1058680292769792,111),(213886857374385,423558880690176,153),(329713480597605,647816580956160,133),(6664113974895,13045057191936,133),(166785110075805,329963347574784,175),(305806670674635,601435033436160,141),(6522614718555,12818338283520,169),(169116200917365,336906477895680,103)]

set_option maxHeartbeats 0 in
private lemma ch2_15 : T2_15.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_16 : List (ℕ × ℕ × ℕ) := [(1476888025665,2942985830400,81),(3331695287895,6592288260096,169),(3708783512265,7337844670464,199),(4257275474985,8392959590400,141),(3953125011615,7782562529280,141),(4813790591415,9442079539200,111),(174735433637895,345031571275776,133),(4360117717995,8632758435840,265),(5388540148095,10603468947456,153),(309068554959645,607328044646400,111),(141956474466885,280858947747840,109),(467341308196815,917134300938240,103),(170910577451055,338568447393792,109),(235707025568235,465532671098880,99),(247451463844455,489631910068224,99),(124638132495045,247501429604352,115),(101787461351355,202311110098944,75),(195509566725915,387627203690496,103),(90953286332415,180818684411904,99),(5080013419065,10006151823360,181),(535685449009035,1049211235860480,109),(5614647207195,11006767005696,133),(285953849121135,564339605372928,133),(425882026089195,836778343661568,115),(371373449161065,729651206946816,129),(521339320797945,1020546417623040,111),(4878705198705,9601491271680,175),(358034591429385,708801787330560,129),(6283486475565,12301680771072,133),(6778004495145,13254336184320,129),(222385672899195,440278310191104,159),(7437361854585,14522817576960,115),(192047211211245,381827341615104,103),(255569436643755,508930539651072,133),(70247714739735,140429473873920,91),(5767816505295,11330495447040,169),(6761228810115,13218911354880,133)]

set_option maxHeartbeats 0 in
private lemma ch2_16 : T2_16.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_17 : List (ℕ × ℕ × ℕ) := [(2428104042195,4806876856320,99),(2312862379815,4577977958400,85),(3001394843655,5929571450880,129),(3397446885885,6710007693312,115),(3671692867245,7259365048320,181),(4129012628715,8137355821056,159),(195188018812995,385002223828992,115),(267652413744105,526662029279232,109),(179463366919005,354257014358016,129),(5317168755405,10463949619200,151),(380655616239015,748696412749824,103),(5375518964205,10536161771520,115),(124097041921515,246054052823040,91),(376809608101485,740396420628480,111),(248595964927635,489162667327488,133),(126293927282835,250317022298112,133),(148496911108845,294462082252800,81),(238152006930045,471525189746688,109),(156398988135585,309464951685120,141),(111402224619465,221448647540736,103),(252229724180655,499932360474624,111),(5540358304065,10872697651200,141),(6058216407165,11859142901760,129),(4528711558995,8946676924416,229),(223116616877505,440002541518848,153),(5616213575505,11006767005696,133),(131813127657705,262135017897984,169),(346342046576565,683930287079424,133),(4476925748685,8828957491200,201),(350882422198815,695537913692160,139),(400231381913805,791669728346112,133),(141308894762295,281219736010752,85),(69902097365685,139406695464960,81),(97292414754015,193734304727040,141),(70348476463005,140429473873920,73)]

set_option maxHeartbeats 0 in
private lemma ch2_17 : T2_17.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_18 : List (ℕ × ℕ × ℕ) := [(2194810820085,4355619028992,109),(2503337549115,4970376069120,153),(2374237712145,4708777328640,129),(3148836733965,6212970086400,115),(3579169523865,7057716019200,141),(3840286708245,7586363473920,175),(220036562843565,433408936181760,111),(228208509586005,449374316396544,129),(160597393271835,317526643703808,133),(335429206388835,660614481838080,99),(126094914808395,249913724239872,85),(5857745177505,11465382297600,111),(220725095307405,436597397913600,91),(342074565793545,673812955791360,103),(4948940675445,9711853240320,133),(172527822838605,342024003256320,85),(4897154865135,9613753712640,141),(5338428319185,10463949619200,129),(4590816268935,9027154870272,159),(289158949565655,572178575130624,105),(301115636726385,594553033654272,103),(4594463156985,9064396357632,199),(364394250037155,714755611164672,115),(237909231799005,471669069053952,103),(88888633544685,176837115248640,81),(5999973811455,11798103195648,165),(4482868382655,8828957491200,181),(5621426831865,11043554328576,159),(554820156455955,1088088078680064,111),(98166316743885,195395865477120,91),(527585196498555,1033667365699584,115),(314420943088005,618370372730880,141),(107018772796455,213172726136832,73),(7129050351735,13979182694400,153),(6955458480555,13596594536448,133)]

set_option maxHeartbeats 0 in
private lemma ch2_18 : T2_18.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_19 : List (ℕ × ℕ × ℕ) := [(2466246904095,4891896446976,133),(2474999435415,4900071407616,109),(5789291295255,11349570355200,151),(2822912555385,5591673077760,153),(3220423352835,6372109320192,159),(3815595482595,7504613867520,103),(4113910925085,8093211033600,111),(4272915244065,8392959590400,111),(4214565035265,8358079758336,285),(168893441821065,333520000450560,115),(4625934007305,9116716105728,165),(5362605393405,10506459414528,109),(274341751031595,539847150796800,111),(344305110138015,675790478770176,109),(4454530268955,8789717680128,193),(4330536075255,8534658908160,175),(123819364278285,245361497407488,103),(143326568457735,283685849137152,99),(177170418939345,350409877880832,85),(129965829397755,257454035435520,111),(5544949795905,10870880993280,129),(225821364281565,445851453358080,129),(268280623092495,530627702685696,103),(235301085078735,466316104826880,99),(475496072715885,932632209653760,109),(240477477976905,473572744888320,141),(275352668399055,541318916210688,133),(326072858020845,643700897021952,105),(310596923891865,613048473354240,105),(85802744489865,170670697021440,91),(580776625076115,1137059362897920,109),(5137227711915,10082451456000,151),(269067621533685,532037338398720,141),(461730529082355,906839936335872,115),(6001540179765,11750143426560,133),(470054915745285,920614608764928,115),(271334527145565,533632000720896,153)]

set_option maxHeartbeats 0 in
private lemma ch2_19 : T2_19.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_20 : List (ℕ × ℕ × ℕ) := [(2052068034705,4076580372480,111),(2227848038715,4414478745600,91),(2861677181805,5646172815360,85),(2755188050745,5444523786240,109),(3251894203155,6435329015808,165),(3224907231585,6355759398912,99),(4006070651895,7946061742080,271),(3769752306255,7416324292608,109),(3713590230285,7313138122752,129),(4547268838515,8946676924416,129),(229110235538145,451099096842240,111),(4794527848305,9443714531328,153),(355558055518185,698299006648320,99),(242036265542565,477028573249536,109),(208798527854865,411698284462080,129),(4993647935835,9791786188800,111),(193564747092405,382107470266368,133),(295261867254705,581440805535744,109),(207054585989355,408811524194304,99),(200091947324295,394643954073600,141),(6267141242895,12257535983616,109),(197677707435195,390081871872000,151),(330434643741735,649845606187008,115),(4417439623935,8719958016000,201),(362986766476035,715223218913280,105),(298652014385985,589586336317440,103),(313532776385205,619065653133312,103),(301083029960115,595532802686976,105),(87041335284735,173196351111168,75),(422744674063335,829535056035840,115),(123920126001555,246531743023104,159),(318751473184755,628700252995584,129),(5205896820345,10254670626816,193),(156589678531065,309974887563264,169),(237996972338385,470233954713600,151),(4820785442265,9482954342400,175),(5629665211755,11060721745920,165),(253261386960465,498583946133504,153),(4691685605295,9286755287040,285),(240200422098195,478441206448128,129)]

set_option maxHeartbeats 0 in
private lemma ch2_20 : T2_20.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_21 : List (ℕ × ℕ × ℕ) := [(2014977389685,4002460729344,103),(5400748255305,10592932331520,141),(2429263872165,4806876856320,99),(2947121975265,5827111944192,133),(3179064055245,6278369771520,129),(3351926548815,6627168092160,153),(3488320161885,6879229378560,111),(3763295520855,7455564103680,229),(3885830959335,7643588198400,111),(3720262241865,7357464576000,201),(4174664492895,8240360325120,181),(213404655075105,421004523405312,99),(4666994379645,9172305838080,133),(4551752717265,8972836798464,169),(162556094993955,321317645451264,109),(231011830580505,456032004341760,85),(158252767094955,313489303142400,91),(4792447328565,9410288025600,141),(143594465266785,284143646932992,133),(214487051448345,422832807936000,151),(4448910474255,8789717680128,225),(199749976838295,396368689102848,99),(428427362635935,840449990983680,111),(570135950350005,1116624005038080,105),(6111891425055,11959967416320,115),(306702262680645,606431660212224,109),(392412884386965,769282189885440,115),(485271406671285,952228725719040,111),(509360560996755,999864720949248,111),(199827290864955,394502799753216,165),(234657259875285,462247018168320,159),(89190918714495,177877333573632,115),(454847607802965,897077262090240,129),(6313199645415,12360540487680,141)]

set_option maxHeartbeats 0 in
private lemma ch2_21 : T2_21.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_22 : List (ℕ × ℕ × ℕ) := [(5719593883965,11210596024320,133),(1888173298635,3752306933760,103),(99986544333195,198654541037568,115),(2103339693585,4169229926400,91),(2836364191635,5599121375232,99),(3589081885155,7122025709568,243),(3315565281405,6533428543488,109),(3473110845165,6849799520256,115),(3308271505305,6523618590720,115),(3726204875835,7357464576000,151),(4245521734155,8338459852800,103),(3781637574195,7455564103680,153),(4034731604865,7965681647616,175),(4960311791955,9766352977920,141),(181488657229815,358095158378496,109),(4720346558265,9299835224064,159),(159476040960015,315206499041280,99),(4168937085105,8240360325120,225),(144609866512995,286060039372800,111),(125765666581035,249086963220480,109),(359394796972965,707503603580928,103),(436814583386415,858267862695936,105),(232933848195945,459784311275520,133),(231901049500185,458427267809280,91),(174105167683785,344838233456640,111),(243455849597805,481348631199744,99),(212406974117715,419608467210240,115),(116098495738095,230636077056000,151),(193435862481615,381728333758464,153),(262669843978035,519397486755840,103),(93389323850745,185678971011072,85),(5608728487245,10987147100160,129),(360107398897935,706708997406720,129),(545698261140045,1068641073561600,111),(179787748643295,356054688202752,165),(457740427017315,903722278846464,129)]

set_option maxHeartbeats 0 in
private lemma ch2_22 : T2_22.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_23 : List (ℕ × ℕ × ℕ) := [(2317884324015,4597597863936,115),(2182220088555,4326189170688,99),(2078648467935,4120180162560,85),(3380587501785,6710007693312,229),(3455713395615,6809742213120,103),(3894798716835,7691002970112,169),(4192384781715,8255075254272,133),(242720744580015,477634337832960,111),(328622463220155,646045339484160,103),(182603983208595,360861020061696,85),(4670127116265,9172305838080,133),(241005248441295,474339556196352,129),(318645306892965,625817534791680,111),(4621258816395,9079656284160,141),(118075946051895,234049123123200,91),(106325672754795,210955131813888,99),(122437624159695,242731657986048,129),(4230312417435,8338459852800,181),(162807945495585,323022669742080,85),(142159265356485,282140372828160,91),(322802759269965,636378902691840,103),(133459249224405,265015874027520,75),(5444726138085,10673228611584,129),(318969150551805,630564144021504,109),(166551840767715,330001906139136,153),(504680360099565,990121939107840,111),(335766716910105,663205126864896,129),(162477537438255,323082074456064,91),(257778015960855,507399369523200,151),(296707087139385,584016463134720,141),(585931567098345,1148537416384512,115),(288425004377835,570040005427200,151),(62823403961565,125466025918464,73)]

set_option maxHeartbeats 0 in
private lemma ch2_23 : T2_23.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_24 : List (ℕ × ℕ × ℕ) := [(2398952851815,4752922116096,115),(2785522985115,5518098432000,151),(2757806635935,5444523786240,91),(3017465065095,5959546306560,109),(3343496856765,6614088155136,165),(3875942512065,7622333300736,109),(3926269567155,7749862686720,159),(150957855079005,298412631982080,103),(4641059624955,9133066027008,153),(199017275179515,392721566662656,133),(4420787586735,8698158120960,153),(110153554065165,218714713620480,81),(282803069373045,555792684023808,129),(510642400296795,1001312506478592,105),(235638595600005,466316104826880,99),(339742661875305,667896873025536,115),(122331972019335,242936667832320,159),(153315932892135,303949124075520,141),(133610338002765,264872721383424,153),(301717289555565,595532802686976,105),(168160226010855,333997009403904,91),(6763548470055,13218911354880,111),(324931190749035,642241257799680,111),(371265632801895,728224040484864,129),(377243611693455,744997243060224,115),(161000655391095,318585301106688,169),(267740692348935,526610527027200,151),(381177145144185,753101899038720,129),(375495293562285,741194251370496,133),(572578229427555,1119872325648384,115),(117566948093205,234072013012992,85)]

set_option maxHeartbeats 0 in
private lemma ch2_24 : T2_24.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_25 : List (ℕ × ℕ × ℕ) := [(1935176304945,3845501485056,99),(1919859375135,3811166650368,85),(2963598735045,5885971660800,201),(3350168868345,6609455677440,111),(3234197828355,6400994181120,175),(3191164549365,6294719692800,111),(3717775183785,7337844670464,133),(3304218078915,6513263640576,115),(4156131127395,8166785679360,109),(3836663734215,7561838592000,151),(3930024068295,7749862686720,159),(267077795714535,525614816821248,103),(185781367303935,366668784599040,115),(254753502238365,501582885027840,109),(4482162919065,8812607569920,133),(368842747994565,725380607508480,99),(450508970853435,884379504476160,103),(211171001908035,416522873733120,141),(4740362593005,9319455129600,153),(231616915071555,457699605479424,91),(140080025016555,277896342011904,129),(204888143175495,404885363097600,111),(454700703978105,893299204030464,109),(96447197631135,191684206264320,111),(355117320129585,699474157240320,109),(547556308751985,1072834828369920,105),(147696915397785,293335027679232,153),(283613515510845,559936162824192,115),(210474446290485,415047111671808,153),(152839027548285,302594533097472,165),(489187865511735,960654339735552,111),(225342808870335,444051327025152,153),(126065763618015,250791442513920,91),(5249468164785,10300450406400,151),(5260408828935,10361490112512,195),(508866473429535,998393228034048,115),(380943122544465,753971169853440,133),(7061971525635,13812413497344,133),(4783395871995,9417554657280,193)]

set_option maxHeartbeats 0 in
private lemma ch2_25 : T2_25.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_26 : List (ℕ × ℕ × ℕ) := [(1827336031755,3629682524160,81),(2059278111735,4085845327872,99),(1961541511995,3891281264640,85),(3682872671595,7283889930240,199),(2407191231705,4767637045248,109),(3132192576045,6199890149376,159),(3037373486745,5994971136000,111),(3166473323715,6278369771520,193),(3475000052745,6866966937600,151),(3811972508565,7504613867520,109),(3959306785785,7782562529280,103),(4674826221195,9208275664896,133),(254206576643955,500585539829760,103),(291637506211545,574156961021952,99),(256331253621885,504169578823680,115),(428797695149655,842266194739200,103),(4571983978185,9064396357632,309),(117287082317145,232481165672448,109),(5137981003545,10080271466496,129),(120427052928195,238730105585664,103),(351495338531415,689676466913280,111),(216267270882195,427530004070400,91),(125940418282185,250292769914880,75),(491505205791795,962697262399488,109),(200331099481305,395282963496960,153),(335830495601445,659595064246272,129),(83451984366855,166057975480320,91),(4996481747205,9809952768000,151),(323828587028895,640436226490368,111),(5422438271445,10656061194240,159),(336855271143495,665595485356032,115),(508909614321615,997398335324160,111),(223111750374435,441693123379200,151),(190705503162135,379019787632640,103),(7011752083635,13699599040512,115),(241191562571115,476503740776448,153),(6138687084465,12017192140800,141)]

set_option maxHeartbeats 0 in
private lemma ch2_26 : T2_26.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_27 : List (ℕ × ℕ × ℕ) := [(1889440741695,3752306933760,91),(2375206229955,4708777328640,109),(2426992040265,4799246893056,85),(2971837114935,5871256731648,115),(3746436136755,7411964313600,201),(3397064261565,6710007693312,153),(3758106178515,7393797734400,111),(3917839875105,7743322718208,193),(4235119135455,8323018260480,111),(3873347840895,7629963264000,141),(4716508358055,9255690436608,109),(4950638570865,9711853240320,111),(4363489594815,8652378341376,295),(267584928379665,527287005020160,91),(173797179020205,343272047247360,133),(4088514235845,8060511191040,175),(177082295775645,349943541792768,129),(136458880409085,270176999178240,85),(373769179598685,735658168025088,105),(172477734923715,341355018977280,99),(208317891923895,412584541028352,91),(165517284391485,327195714650112,153),(235957656454845,467457738080256,103),(190806264885405,377647620489216,115),(273175607760315,540066512240640,105),(358530293192955,705104797630464,115),(392205657446655,772077345177600,111),(143063394667635,284230301515776,103),(167650713900735,331569591091200,151),(209245660243815,413805880147968,133),(621384125662365,1215879472152576,105),(297121074696615,588155718205440,111),(6433463251995,12581264424960,115),(161504248781265,319867134935040,165),(4968143633505,9759086346240,159),(4556774661465,8983464247296,199),(5379512605545,10562049146880,153),(600421813150965,1176311436410880,111),(104291869052865,207572469350400,151),(5938945232415,11649318912000,151),(4479460634805,8838767443968,213),(326881139939835,641670373048320,141)]

set_option maxHeartbeats 0 in
private lemma ch2_27 : T2_27.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_28 : List (ℕ × ℕ × ℕ) := [(2338115584935,4649917612032,159),(1642289344995,3266714271744,75),(2600691524535,5142050242560,103),(2729791361505,5395474022400,111),(3558364326465,7004306276352,103),(3547423662315,6989591347200,115),(3729768064815,7357464576000,151),(4326398949795,8534658908160,175),(239805230960685,472556097699840,111),(335325981521505,659625902014464,99),(157507367091555,311285333753856,115),(228464138502795,450526985846784,103),(4783718711265,9386762305536,115),(278705127034815,549138538561536,103),(1309693154835,2615987404800,81),(385375143742095,758039575265280,103),(139632510003285,276250767851520,111),(315516085633905,621754806435840,99),(5114856146205,10071551508480,169),(100140359309835,198941754654720,91),(180044405862945,355754667147264,153),(151562210192445,300949731016704,109),(219438090579045,435228364505088,99),(247158816024705,487650027110400,141),(163800437110635,323915557109760,159),(4464251318085,8801980121088,195),(541623144733905,1061255405371392,109),(331073710055205,653506353561600,111),(253581715258365,501635204775936,133),(134798924581815,267537849384960,175),(658298034117555,1287401794043904,109),(80018289805155,159292650553344,85),(4749437963595,9339075035136,169),(364322388407055,720984931172352,133),(5699087611815,11183346155520,153),(6068882060085,11890026086400,141),(110528155231455,220001270759424,115),(62295143259765,124543481610240,91)]

set_option maxHeartbeats 0 in
private lemma ch2_28 : T2_28.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_29 : List (ℕ × ℕ × ℕ) := [(1549766001615,3085230145536,75),(5199571562055,10191450931200,111),(3357893096805,6615178149888,103),(2576000298885,5095725465600,111),(3055201388655,6042930905088,133),(4563554286135,8992456704000,151),(4237522494465,8338459852800,151),(154027614127335,304439621713920,111),(4082165063535,8044161269760,165),(370220243374605,726801006919680,103),(4392879925395,8632758435840,133),(215592919432215,425497708855296,103),(369895670338155,726934667526144,109),(5276885588715,10344595193856,115),(363663868038315,715926265528320,103),(297740531513685,587212872744960,99),(160061025717255,317669160517632,115),(238671885767835,472923108016128,105),(377955292928655,744416003358720,105),(196158653013765,388689948573696,133),(243706050032055,483594701635584,111),(169901059053765,335990518972416,153),(155559307108335,308164678778880,159),(301528189442415,598051508060160,129),(208808248903995,411864781160448,165),(105691759912635,210340102275072,153),(6869116911345,13428735344640,129),(441030409886235,863755441274880,129),(571994536027395,1120214039003136,115),(204731028064095,404124819259392,169),(100241121033105,199721918398464,129),(5420572977885,10673228611584,193),(87136393514235,173685213757440,81),(6018662618085,11804643164160,153)]

set_option maxHeartbeats 0 in
private lemma ch2_29 : T2_29.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_30 : List (ℕ × ℕ × ℕ) := [(1989688313535,3952320970752,99),(523200740286705,1026126373257216,115),(1475477098485,2942985830400,91),(2981641863135,5885971660800,109),(3738006444705,7416324292608,253),(3498041211015,6932366622720,213),(4012252426065,7913361899520,133),(3725607025335,7337844670464,133),(4018816824555,7906095267840,129),(4409763223515,8662733291520,111),(4201890604665,8277147648000,151),(206880611493855,407765583396864,129),(251627927867355,495002859208704,115),(288232472602815,566839508336640,111),(355454830650855,699474157240320,99),(5897693547915,11597544161280,153),(5593543084545,10987147100160,141),(179590218838095,355287876894720,103),(330338712650505,648574536056832,115),(94195417636905,187239298498560,81),(4549803724635,8961391853568,175),(184534669656285,364405001748480,159),(499571823233145,979263820136448,109),(5322943991235,10462314627072,159),(372981774619155,735194647756800,111),(502967805385305,987339182505984,111),(157144352267955,310999936794624,165),(4864894852155,9558163980288,159),(5397340507455,10586574028800,151),(6305415631905,12337650597888,133),(404838071113515,793575311671296,133),(7260900301005,14196091650048,133),(73900485638655,147632431693824,69),(4702973022735,9264955392000,201)]

set_option maxHeartbeats 0 in
private lemma ch2_30 : T2_30.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_31 : List (ℕ × ℕ × ℕ) := [(4900741968135,9652993523712,165),(349211465922345,685360496443392,115),(1867260488145,3708162146304,85),(1364719314855,2722261893120,75),(3104284914705,6128767991808,103),(2956950637485,5836921896960,103),(3068545411815,6049470873600,91),(3460950565995,6834267095040,115),(3458033055555,6809742213120,99),(3213691556205,6337229488128,115),(4042264521165,7946061742080,109),(3731549659305,7357464576000,151),(3800111154645,7504613867520,181),(182817822375435,360817329438720,129),(3946716054255,7782562529280,169),(381261047483355,748764537421824,99),(272655262599135,536415029821440,111),(205385495006445,405265498767360,141),(431847031624905,848349228367872,103),(190873798077885,376705592524800,151),(131174970076995,259794526666752,109),(225271246165485,445329345871872,91),(189850481291055,375439154872320,103),(5439022644315,10655243698176,115),(262189423273245,518129005363200,99),(335713603871685,661703114096640,105),(242603446311915,480257137704960,111),(89368504227015,177743536717824,103),(320241316630755,631699646054400,103),(149614365435405,296462222622720,153),(291710252660385,573161205399552,133),(4592215239105,9090556231680,279),(6263219343615,12260260970496,129),(146251205275695,290720402767872,85),(119887122184635,238514286624768,75),(330842090814495,655641653280768,129),(497978970145995,974768409280512,115),(382959038559435,750981041750016,133),(439035047971455,861552198549504,129),(6991867576005,13733933875200,169)]

set_option maxHeartbeats 0 in
private lemma ch2_31 : T2_31.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_32 : List (ℕ × ℕ × ℕ) := [(1675541789805,3335383941120,91),(1813394158095,3605157642240,99),(2635402724565,5218894872576,115),(3321017677965,6592288260096,225),(3012490948935,5964451282944,153),(2857133518005,5650532794368,129),(3385932285255,6670767882240,109),(4077382259535,8011461427200,99),(3789278103585,7455564103680,115),(1504138051455,3001845547008,103),(187071660210045,369081079234560,103),(174300987636555,344052210991104,109),(3972351883695,7856682172416,213),(4524490734465,8894357176320,129),(4040913379035,7985301553152,199),(4712670157845,9270405365760,141),(4307136206685,8469259223040,141),(203941434951735,402659593814016,103),(163377828549195,322890507878400,141),(265618335030945,523916877496320,91),(4596699117855,9049681428480,165),(105374803491555,209110043197440,103),(139209901441845,275533233389568,129),(5215211331135,10251400642560,153),(169205555653095,335686773768192,115),(172445450996715,342024003256320,85),(4480728077865,8828957491200,181),(235765638831255,464197427527680,141),(6132038986905,12055341957120,159),(185557472291685,367827449020416,133),(184734734347605,366741814247424,91),(423555574567515,833220600791040,111),(209245468931655,415517989404672,103),(4653590571435,9155955916800,169),(380226897645465,749898540711936,111),(573814656003615,1123922201149440,111),(464020714992705,910611726925824,115),(6117451434705,11977952329728,133),(417195401808315,817394331156480,129),(439612093274055,868282189479936,129)]

set_option maxHeartbeats 0 in
private lemma ch2_32 : T2_32.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_33 : List (ℕ × ℕ × ℕ) := [(1775574135465,3531582996480,91),(2495469836535,4944216195072,109),(3073866281265,6069908275200,111),(3069490015605,6053104189440,99),(3588077496315,7063165992960,109),(3460436414565,6837537079296,165),(3948390035655,7763487621120,111),(4112499997905,8093211033600,133),(4272233694495,8412034498560,141),(4069466718915,8011461427200,141),(4001634601185,7894559490048,175),(182597036185785,360435649609728,133),(195496079218635,385623520837632,133),(4209507220035,8318839947264,213),(140829227349135,278861259866112,103),(439382446939995,862684793929728,109),(122992297896585,243961717063680,141),(288089108052915,566085141135360,129),(160221189866205,318019048833024,109),(284259146222805,561510796492800,103),(218738426138895,433230404124672,115),(128134410047085,254738313510912,133),(448842474541695,882233577308160,111),(4826560678095,9515654184960,195),(261279375242145,515308643942400,141),(5545727001555,10868882669568,133),(378589552524105,747335281803264,129),(630822917614305,1235127008231424,111),(272745191271345,536362573824000,151),(5683579369845,11183346155520,181),(583280626239285,1140610702049280,115),(5219695209885,10247040663552,159),(4929402921105,9770712956928,333)]

set_option maxHeartbeats 0 in
private lemma ch2_33 : T2_33.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_34 : List (ℕ × ℕ × ℕ) := [(1807044985785,3596982681600,111),(1677945148815,3335383941120,73),(2355536948505,4669537517568,103),(2972590406565,5885971660800,151),(2839843681545,5608022999040,99),(3143994144915,6226050023424,169),(3270176471445,6452768931840,129),(3386876889045,6670767882240,103),(3445227097845,6798297268224,133),(4474378905555,8789717680128,129),(149916650605215,296462222622720,115),(170404867670115,336770682716160,141),(414744178887285,814757860933632,103),(135210209854785,267764704542720,91),(5146135684365,10116513792000,151),(182331650348835,360716050759680,99),(147403215361155,292125587668992,75),(100329913789365,199269570576384,109),(287276689008465,565367197925376,129),(260006718925785,513036004884480,109),(180494348149245,357377805582336,115),(255107489519415,505359716843520,103),(151236824079315,300351323897856,103),(208862760912585,414503204290560,99),(435332320684755,854912858849280,111),(515520824505765,1010719433687040,109),(274817460674445,544044039340032,111),(221200183185735,437276192145408,133),(85829157524955,170773201944576,99),(350451001321005,689115028783104,129),(5251166060205,10300450406400,141),(4720908537735,9358694940672,319),(5929487237505,11618254061568,133),(4926593023755,9711853240320,199),(4561174841145,8987006730240,195),(6366384425895,12513139752960,165),(595449669897615,1166508841107456,111),(119184325007865,237169778098176,153),(226003134747585,445383891025920,159),(565723885402065,1107500748963840,115),(415641313347585,816437134098432,133),(76161986682015,151707286241280,81)]

set_option maxHeartbeats 0 in
private lemma ch2_34 : T2_34.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_35 : List (ℕ × ℕ × ℕ) := [(1975638826785,3923981107200,91),(499416274490055,980259530342400,111),(4032483686985,7952601710592,129),(3923077045485,7713075363840,103),(4117820867355,8093211033600,111),(3971215967745,7828342308864,153),(240468259122195,473717169192960,103),(4992344621745,9831752663040,165),(147363936583305,291566011613184,99),(429203468241015,843671470473216,105),(5787366216645,11330495447040,111),(133626838676565,264605536419840,111),(371576802030135,728793653575680,111),(335204199374655,660614481838080,103),(278038499813295,550280580562944,103),(137724482089545,273057310310400,141),(211675348589835,419684494344192,99),(317680902294405,624192034701312,129),(119134105565865,236858584596480,73),(4635678970455,9116716105728,165),(176652094512855,349253302616064,159),(282666400748745,558844669329408,129),(222112742188935,441116788654080,111),(297162780747495,583775301795840,133),(211053918866115,417985737523200,151),(109891432491945,218643001049088,159),(342413367671895,677791709134848,129),(4683817892715,9243155496960,213),(507286988279565,992819676119040,115),(254971203519435,503530160652288,153),(5723180986965,11216045998080,141),(390513632918565,770689509359616,133),(84455117720805,168515368648704,109),(61555578277245,123005907763200,81)]

set_option maxHeartbeats 0 in
private lemma ch2_35 : T2_35.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_36 : List (ℕ × ℕ × ℕ) := [(2487040144485,4944216195072,169),(2075671172445,4120180162560,91),(269307957434685,530031748055040,109),(3206935845555,6337229488128,115),(2984475674505,5885971660800,91),(2950924304445,5836921896960,141),(3618304817595,7150365573120,165),(3608093531055,7136740638720,195),(3866293204995,7610888355840,115),(4194513129495,8240360325120,109),(1327329744585,2648687247360,73),(3830553702105,7541673689088,133),(3995393041965,7913361899520,243),(4690489904295,9226260578304,133),(252643867179015,497403027652608,103),(169400000549715,334576069115904,129),(365467642781865,718903994941440,99),(215374859440845,424563855851520,133),(4715288743035,9293295255552,175),(420015606100935,825420870844416,103),(127581135280365,252773052973056,109),(109141739921955,216625466179584,99),(5443207597815,10673228611584,129),(271016889174915,534831812444160,99),(96848809683015,192440390123520,81),(207757969059615,410090088038400,151),(224797688784435,445329345871872,103),(193815186666855,383153592729600,111),(367666716276015,722050673541120,115),(277222433880795,547238405210112,129),(6091624293105,11928902565888,129),(133268092505535,265015874027520,91),(116602543494645,231982084325376,75),(174233585971185,344416541736960,169),(321777923942865,637921608597504,129),(524703174464235,1029272506859520,111),(328790889663015,648347135901696,133),(6554779075455,12818338283520,129),(427006690492785,838267003994112,129),(4920973229055,9705313271808,213),(261238123557645,514164694450176,153),(67894706698845,135614013308928,99),(64672316417865,129156203151360,85),(698256388630905,1364762672824320,111)]

set_option maxHeartbeats 0 in
private lemma ch2_36 : T2_36.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_37 : List (ℕ × ℕ × ℕ) := [(1901457536745,3780101799936,103),(480664191363135,944316680896512,111),(2034204261765,4032980582400,81),(2292403935705,4539828142080,99),(4627141665315,9079656284160,103),(2783275067235,5493573550080,85),(2679703446615,5297374494720,109),(2781086934405,5503383502848,133),(3889740901605,7673563054080,129),(4061144639955,8011461427200,151),(3611848032195,7115485741056,129),(3631541227665,7168622985216,159),(235405134979755,463964168650752,109),(4198267630635,8301400031232,225),(171671390040345,339168625754112,115),(185406299814255,365942575595520,141),(340829374729155,670977061945344,99),(137070445599555,271228026617856,109),(178699672690305,353354498703360,81),(217997079561885,430696892989440,85),(5021005574715,9888432390144,169),(265339521471765,524605617930240,99),(323900520401055,640122308001792,115),(5216478774195,10256305618944,165),(6112883856885,11963782397952,129),(392476603293255,769527574953984,129),(352010733490455,697423332114432,133),(5957526425955,11673843793920,141),(303416679601815,598542005698560,141),(393860961997035,773354274029568,133),(268496267767845,529448600862720,153),(124283726718645,247348149092352,85)]

set_option maxHeartbeats 0 in
private lemma ch2_37 : T2_37.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_38 : List (ℕ × ℕ × ℕ) := [(2070051377745,4120180162560,141),(1487278667355,2964785725440,81),(2340650471055,4635202682880,91),(2687104835805,5323534368768,133),(2953327663455,5827656941568,103),(3099932563065,6114870558720,111),(3818369508915,7534043725824,129),(3616331910945,7129383174144,115),(4028430260595,7921536860160,115),(4161176985615,8240360325120,253),(4080216070905,8044161269760,165),(166052372545995,328072070430720,103),(219370605214605,432283198685184,129),(5246490869295,10281375498240,111),(4677576333495,9196830720000,151),(336849998102085,661312759726080,111),(454827555897195,893299204030464,105),(150281040484965,298142858280960,91),(207686705280015,409585965465600,151),(253495266076065,500995514105856,103),(145020769161645,287013784780800,141),(201412599078795,397309082075136,153),(222358135905165,438208546406400,151),(279395465007165,549235275595776,133),(187198488215115,369797614534656,159),(375965060571165,740640534036480,111),(145740664862715,289475356262400,151),(257455057120755,506581873459200,141),(6041512464195,11830076375040,129),(480351395981535,940566008954880,111),(4641107452995,9155955916800,201),(280671875824665,552670030725120,141),(6226774377135,12207941222400,141),(444149467686795,871011808837632,115),(362855956786635,717661809672192,129),(153076744864095,303209562636288,175),(503079531686745,986855224836096,115),(4505443217535,8902532136960,243),(5317240497465,10454957162496,175),(5064875844405,9957102059520,175),(76562116064655,152912093773824,99)]

set_option maxHeartbeats 0 in
private lemma ch2_38 : T2_38.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_39 : List (ℕ × ℕ × ℕ) := [(1655872508355,3296144130048,85),(3446494540905,6805654732800,151),(2752856433795,5447793770496,103),(2866639340955,5665247723520,111),(3369909891855,6670767882240,181),(4026349740855,7931346812928,133),(3835252807035,7553663631360,133),(4258291820835,8387509616640,153),(315607712201535,620710228131840,99),(4933695487695,9681878384640,115),(4296948834165,8475799191552,193),(468527563158915,919572710031360,105),(4501174564965,8881277239296,195),(345838955380815,680364278415360,111),(115913604492465,230021047517184,133),(125834598743685,249652397998080,129),(5229093419745,10254670626816,129),(184052060818665,364396826787840,111),(246241713357705,485862435717120,133),(291552838623735,575123195953152,99),(6205730039535,12139816550400,111),(200927670581235,397086450647040,115),(418583431314165,823418005487616,111),(319003694353695,629526741516288,109),(305928871316835,604493377044480,111),(340645786797615,668777180037120,129),(151359897583245,299621890326528,159),(5728717082595,11240570880000,151),(315310126136655,619155623116800,141),(5469788031045,10727728349184,153),(695886963615285,1360926981292032,111),(129694465055805,258418135793664,85),(1210222788645,2419788349440,75),(106314995144865,212012699222016,75),(217418898343335,428675588554752,165)]

set_option maxHeartbeats 0 in
private lemma ch2_39 : T2_39.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_40 : List (ℕ × ℕ × ℕ) := [(2304396816735,4577977958400,141),(2235835321395,4436278640640,111),(2271574824285,4502768320512,109),(2076101624805,4113640194048,75),(2605629769665,5150225203200,91),(2735458984245,5407736463360,99),(2542173917595,5032505769984,115),(2955731022465,5855451807744,159),(3122029117545,6180270243840,169),(3513704894115,6916561698816,99),(4025727976335,7921536860160,115),(321703228501395,632744406024192,109),(232474089204435,457696062996480,129),(256372875973695,504330398466048,129),(123863928054555,245396785987584,115),(167293988464395,331269842534400,91),(113642430228015,225467321942016,103),(116729885651145,231580285009920,81),(4909733639655,9672613429248,175),(4714989817785,9264955392000,151),(282192843367695,556661682339840,103),(4542127324215,8937956966400,165),(265564492614915,525470120017920,105),(178199642489115,353643892310016,91),(371205357514485,727991826186240,115),(141587074599945,280453469700096,153),(357212977444245,705786861846528,111),(242718197736885,477850293043200,151),(6562503303915,12875563008000,151),(403933989630405,797402010746880,129),(6825079243515,13341535764480,129),(519066245368905,1016180443643904,115),(103398321695565,205963228348416,133),(81184397205405,162106199506944,85),(78750464120835,156832532398080,91),(70694488418385,141149279158272,103),(7085467050285,13848383324160,133)]

set_option maxHeartbeats 0 in
private lemma ch2_40 : T2_40.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_41 : List (ℕ × ℕ × ℕ) := [(1978472638155,3923981107200,81),(3604255330845,7115485741056,129),(3570703960785,7063165992960,193),(3532046947455,6974876418048,159),(3707097573855,7324764733440,169),(3918617080755,7725337804800,151),(4345302982605,8545558855680,129),(1376006732295,2746786775040,85),(179662881587865,354607311421440,99),(1444568227635,2884126113792,99),(162914912907045,321817544294400,111),(5271612547305,10359310123008,133),(4398547548135,8647291699200,141),(195864546438795,386869021507584,99),(166968064285815,330001906139136,115),(5558257948035,10934827352064,153),(173803791246735,343677161963520,81),(331491583640685,652842546757632,99),(101201543947335,200909649346560,99),(149195320062945,295264863387648,109),(242276302518315,479269329960960,99),(226428385808235,445993606840320,141),(172094130128895,340111334965248,159),(310216368134595,612075380539392,105),(445386085575015,875020991201280,111),(453415803683505,888312341790720,111),(347836935880785,686181671239680,111),(365168406649605,720490754801664,111),(114091105071255,226945899823104,165),(183403129971945,362516086259712,165),(379858071715005,748794921025536,115),(251594101486065,496904763801600,151),(342366603805785,678574052868096,133),(413218344841185,810723563274240,129),(383070250709445,752452807163904,133),(6991484951685,13668534190080,133),(88346263571085,176677249351680,75),(5593268073315,10978972139520,159)]

set_option maxHeartbeats 0 in
private lemma ch2_41 : T2_41.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_42 : List (ℕ × ℕ × ℕ) := [(4766261476665,9369958219776,165),(537772808158755,1055412761001984,115),(1777272030885,3531582996480,81),(2127373283685,4224819658752,115),(2470180760385,4904976384000,151),(2675865246405,5297374494720,109),(2814446992305,5558973235200,103),(3903407764035,7691002970112,129),(3718145851095,7324764733440,129),(4115656648545,8118280912896,153),(4233815821365,8318022451200,111),(4363645035945,8583708672000,141),(362887021098615,713109083258880,99),(237517950603765,467502700363776,115),(283647437548215,558639205318656,99),(259515249943755,510871456972800,111),(195796821934155,386181053153280,133),(325697515519935,639518178410496,109),(153732156410235,303949124075520,91),(193748000227665,382280234434560,141),(5176901071095,10147851141120,115),(207434771079315,408994643312640,141),(167595436643505,331602018435072,85),(471558449967735,924860274573312,103),(4492744872915,8894357176320,273),(112374257790405,223050712743936,129),(238722882415485,471139331604480,129),(5024461150605,9881074925568,159),(361755027047895,712427382374400,111),(217638034465605,431342396964864,99),(86595135542565,172208270868480,85),(135959412187365,270176999178240,141),(463199782557135,909841781882880,111),(312463688164095,617563504115712,111),(184199717935155,364738948890624,169),(5884397352795,11527602831360,141),(676424574309315,1323350365962240,111),(149123219292645,296886230581248,91),(1236073844265,2472108097536,85),(83372745261585,166057975480320,109),(4831176083955,9515654184960,195),(5836258430535,11462929809408,165)]

set_option maxHeartbeats 0 in
private lemma ch2_42 : T2_42.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_43 : List (ℕ × ℕ × ℕ) := [(1576071423615,3139184885760,81),(1762062714165,3502153138176,85),(2844459087405,5650532794368,193),(2728488047415,5395474022400,111),(3461512545465,6836447084544,129),(3424314287355,6754152480768,109),(3129645732915,6170460291072,103),(3521321509485,6948716544000,151),(3814531308705,7504613867520,109),(3650421346455,7193965363200,133),(4455654227895,8783177711616,159),(4268933559735,8387509616640,115),(4284250489545,8458359275520,195),(193814481203265,382750748835840,141),(118713386212005,235248798597120,103),(445947921560895,875783533363200,105),(5175549928965,10189270941696,165),(420566310110505,825169082056704,109),(138530575875705,274227555926016,115),(194273989097565,384777003663360,91),(210551509219935,415144938700800,151),(4661338713915,9240975507456,315),(476367344163555,934915476160512,109),(5999746628265,11742513463296,115),(435458742151485,853476563681280,111),(277090440447405,548945336991744,111),(398410735829145,784207624273920,111),(385212647976195,755295240978432,115),(192999766412895,383415463968768,99),(308067836921715,605003494588416,133),(198332975497215,394102590013440,105),(163346919678345,324212399013888,169),(4468053647265,8828957491200,241),(162215655005235,321045419261952,175),(5206183788585,10216884142080,153),(5371752506055,10548424212480,159),(5047908847215,9932577177600,181),(5242652669085,10300450406400,169),(422439351812985,827611760295936,133),(113132918117895,225263492923392,75),(6516875353755,12787273433088,159)]

set_option maxHeartbeats 0 in
private lemma ch2_43 : T2_43.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_44 : List (ℕ × ℕ × ℕ) := [(2291698472115,4537103155200,91),(2773087694715,5493573550080,141),(3135588366885,6180270243840,91),(3595825638795,7115485741056,193),(3938633115495,7769482592256,133),(3449220739185,6794300620800,111),(3801510124815,7507883851776,165),(4328850136845,8505229049856,109),(3757018090605,7416324292608,169),(5212855800165,10214613319680,103),(177558950022285,350423548231680,111),(282943803380745,556533335457792,109),(4800757450515,9442079539200,141),(339587997950955,667994018807808,103),(4844520107115,9505844232192,115),(201319884423255,397523811041280,91),(245591646595035,484534004613120,91),(226279915615065,445792048644096,133),(4182245237235,8255075254272,199),(108940563228705,216182882893824,115),(101752546882155,202062409629696,85),(140471557309005,278657158348800,81),(506075731209555,992554671144960,105),(220468234818585,436080604151808,103),(250722818081385,496277335572480,105),(216563876472255,429555759316992,103),(298753063077495,590667066114048,115),(208291275619635,410886238371840,159),(4658528816565,9221355601920,283),(6076438890405,11928902565888,153),(6231796321335,12199766261760,133),(183055539691245,361637368823808,169),(6422893255155,12589439385600,141),(403741135016115,797402010746880,129),(171412484902815,339371228528640,175)]

set_option maxHeartbeats 0 in
private lemma ch2_44 : T2_44.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_45 : List (ℕ × ℕ × ℕ) := [(2427470320665,4826496761856,165),(2153224339305,4272779427840,99),(2002243174035,3973030871040,91),(2571887087445,5081555533824,85),(2814040453965,5562243219456,109),(3170706105255,6253844889600,103),(3661577236785,7233205174272,159),(4275713184405,8398682062848,103),(4487962068915,8812607569920,111),(3970103965815,7847962214400,201),(4843168964985,9505844232192,115),(187654373135385,370528456015872,129),(150725984741085,297981811556352,115),(292365281582205,574730389094400,111),(339493286474745,667994018807808,109),(140780921028735,278518456516608,103),(201440339341995,398394626015232,85),(177659711745555,351073684684800,151),(97556545104915,193734304727040,91),(180674958785295,357771429937152,109),(4332604637985,8534658908160,175),(107999773724895,214545029529600,111),(144491994308415,286580602699776,133),(5832205004145,11416332533760,115),(246662480539605,487384204640256,115),(379935086816415,746581550432256,115),(170060326426965,336216147886080,165),(116890886790795,232481165672448,169),(223675415782845,444384320421888,111),(5623603007685,11036196864000,151),(544307625006015,1067393710817280,111),(187903820278005,371357942022144,169),(426920133697395,840752192028672,129),(566203540858215,1109325808926720,115),(309524619235065,607898248151040,141),(235090904756955,465250089959424,159),(311159883836685,618255923281920,139),(98790652021035,196843242258432,103),(5264749223565,10333150248960,159)]

set_option maxHeartbeats 0 in
private lemma ch2_45 : T2_45.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_46 : List (ℕ × ℕ × ℕ) := [(2218975937295,4414478745600,151),(2528232043935,5003075911680,103),(2816336199885,5558973235200,91),(3340029323865,6592288260096,129),(3521644348755,6958526496768,153),(4035855563805,8004921458688,273),(3919884523815,7725337804800,141),(4264880133345,8387509616640,115),(4429719473205,8698158120960,115),(310511574754485,611236357079040,91),(1252550604045,2501537955840,69),(144979326164985,286710175825920,99),(403498467498165,791405540868096,103),(284409338225415,559477956280320,115),(396352755052995,779564155797504,103),(351710469055335,692529982341120,103),(120393465687105,238730105585664,109),(134735217632535,266816000360448,115),(177387761510115,351524670013440,85),(298956774656865,589406487183360,109),(463316184049485,909647490318336,109),(5088347455035,9981626941440,133),(5748434192085,11266185756672,129),(155453918022195,307514769408000,151),(214445979118995,424025398444032,129),(5035102889505,9880802426880,141),(5201400984585,10241590689792,175),(324966380229465,641184644136960,111),(311894474703045,613045748367360,133),(187712101579665,373052883861504,99),(303649590199605,602481519230976,129),(165467543229885,327668772372480,169),(5063548616295,9940752138240,153),(402949975535445,791696614883328,129),(226106538970065,447582365024256,153),(4609146365265,9074206310400,181),(275977003676205,542766292992000,151),(196967903450565,392103812136960,111),(74894160997695,149452177932288,109),(68449380435735,136536557617152,75),(7230529495605,14126331985920,129)]

set_option maxHeartbeats 0 in
private lemma ch2_46 : T2_46.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_47 : List (ℕ × ℕ × ℕ) := [(5089913823345,9987621912576,133),(1873358563245,3727782051840,115),(3176026974705,6278369771520,129),(3479448060465,6866966937600,141),(3623864827245,7134015651840,111),(3672733127115,7254460071936,175),(403268821164105,792737378205696,109),(3930203423445,7769482592256,199),(232669586317935,458870078177280,111),(4356889325295,8570083737600,151),(4197155628705,8267610193920,165),(4516623021885,8872557281280,133),(4832443527015,9505844232192,153),(128689514236335,254853489623040,99),(5334984700305,10484387020800,151),(147584041223385,292590016266240,85),(107864324715615,214211763634176,75),(154937626287405,307219517079552,99),(118020178557255,234475038572544,109),(531699818865735,1042182404702208,105),(399544619087445,783805007462400,111),(245395037479605,486059861016576,105),(98956435964685,196809452421120,129),(407892345833895,802801572249600,111),(7042457685315,13758458757120,111),(203512716358185,404287773474816,103),(352320336350385,694869610659840,111),(4928721371535,9687328358400,159),(153565667002995,304914041929728,159),(244968351577755,482458927104000,151),(386575555804035,757947470708736,129),(6418110451155,12556739543040,129),(451307818691535,886000599171072,115),(5949850025535,11654223888384,133),(218837669321895,431430550290432,159),(5383123622565,10562049146880,153),(424183724130855,837272111284224,129),(473561129572635,931246553825280,115),(234296827765845,461579668881408,159),(131317461765165,261958438748160,91)]

set_option maxHeartbeats 0 in
private lemma ch2_47 : T2_47.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_48 : List (ℕ × ℕ × ℕ) := [(2967532591335,5885971660800,181),(2613784450485,5172297596928,115),(3241778572695,6409169141760,141),(3276059320365,6474568826880,133),(353351054526405,700690046386176,139),(3600632356815,7087690874880,103),(4344597519015,8542833868800,115),(235345780382115,463777779548160,91),(396983152534215,779326355275776,103),(4392007063665,8652378341376,169),(158102503350285,312633384763392,109),(4373043245805,8632758435840,199),(135251832206595,267925524185088,99),(122643810840135,243151033466880,111),(120018051444135,238013070704640,81),(4661147401755,9155955916800,141),(198744882534705,392081330995200,151),(304544751753255,600321422131200,111),(183219350728245,363467333763072,91),(5663312237895,11090151604224,115),(328736748321735,648079814688768,105),(102073174105305,202959747809280,133),(363611938743885,713334394257408,115),(226443726652065,449208637194240,103),(145575442898535,288243843858432,153),(359688616579695,709384662024192,109),(208137807396285,412246915153920,141),(471976299639195,926492814213120,111),(5298623432895,10431249776640,175),(378630553111395,746105767723008,129),(194352570567285,383840561922048,165),(415312411873515,819552066600960,129),(502159403896215,984445110190080,115),(4920076453305,9672613429248,175),(6620255662215,12949137653760,133),(398751163860855,781633329168384,133),(613343538631785,1200229327503360,115),(114208558780485,228016002170880,85),(76294051857465,152219810856960,111),(7365679579635,14387930726400,129)]

set_option maxHeartbeats 0 in
private lemma ch2_48 : T2_48.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_49 : List (ℕ × ℕ × ℕ) := [(323078344436445,640875494375424,133),(1456369796505,2903746019328,75),(1867009390935,3705982156800,81),(2598575133765,5150225203200,141),(2521261107105,4990813470720,111),(1593492787185,3178424696832,109),(3307530170685,6539968512000,151),(3333058387035,6587383283712,159),(3373174155585,6654417960960,133),(3958864376415,7823982329856,195),(260178278105265,512032528465920,99),(198184828143315,390791730954240,109),(4793272362255,9417554657280,129),(216056767721145,426345452273664,109),(4615304225415,9064396357632,133),(5462841008235,10701023477760,111),(412078459163865,810099768360960,105),(4978534275195,9766352977920,129),(350740719673305,688305117265920,111),(111634692807885,221410633973760,109),(312816001463745,616573516382208,99),(157561412776755,311668466909184,115),(151428076454265,299582877597696,129),(319645893403785,628185775472640,129),(96109890379035,191140117217280,99),(249771518365785,491503158558720,141),(368151692601615,725392052453376,111),(484383849775995,949903176499200,111),(296324773701645,583034922860544,133),(607912700560815,1189106067308544,109),(402814634139255,794010219577344,111),(591632262928005,1158116017766400,111),(361488828134265,710649873432576,133),(5842846743045,11444944896000,141),(79719316727115,159153403723776,103),(91548362806095,182369474445312,85),(276406200550155,543514074808320,153)]

set_option maxHeartbeats 0 in
private lemma ch2_49 : T2_49.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_50 : List (ℕ × ℕ × ℕ) := [(2242017095565,4447178588160,103),(2961912796635,5859811786752,129),(5020216412055,9857912537088,153),(2702983745085,5340974284800,99),(3047249977005,6033120952320,165),(3163221016995,6253844889600,151),(3476124011685,6866966937600,141),(3279192056985,6474568826880,133),(4258746187215,8371159695360,129),(4673032669695,9172305838080,111),(206847024252765,407635556106240,115),(228111299094705,449169261133824,115),(312798604014195,614439034159104,109),(4825472590185,9493581791232,159),(105084260105565,208597518581760,111),(4596448020645,9041506467840,159),(267589591613565,528491585470464,99),(4709501550195,9270405365760,169),(108306650386545,215260338585600,141),(190169075822505,376911465283584,129),(495420170005995,972119722033152,109),(280784032578465,555480400527360,111),(6072708303285,11882305290240,115),(288177733411035,569941905899520,111),(138919358055855,275328223543296,159),(566753300263995,1110960801054720,111),(141284729645085,280858947747840,181),(78312454930515,156316692381696,73),(711288226216815,1389739221319680,111)]

set_option maxHeartbeats 0 in
private lemma ch2_50 : T2_50.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_51 : List (ℕ × ℕ × ℕ) := [(2336214420345,4627845218304,103),(2452185460335,4855926620160,111),(2602437247995,5142050242560,91),(3538958099235,6975966412800,129),(3186668713605,6290632212480,115),(3280758425295,6474568826880,133),(3883224331155,7643588198400,111),(3850402338705,7612523347968,195),(4093285082835,8045796261888,115),(167815218444315,331500921421824,133),(184410747204645,364076413747200,141),(286928417178195,565393630298112,91),(146323377788055,289475356262400,91),(448832741535555,880819309117440,103),(400788638364855,788205180026880,105),(119479364229615,236786372444160,111),(159518548130565,315811446128640,81),(177482389287255,350566837125120,153),(5119519380105,10065011539968,153),(222363181763385,440409654558720,99),(187766613588255,372426136879104,99),(4878824768805,9613753712640,181),(298661185412655,586670055358464,129),(4678975303665,9195195727872,153),(143647291336965,284451161702400,151),(288206286750915,567067317239808,133),(297405197168235,588155718205440,111),(121090559370105,240784064446464,175),(563285946719145,1103487252037632,109),(222024021174735,438885024399360,141),(500692218984165,980524989480960,111),(6661423647645,13088656982016,159),(7142812870245,13953295319040,115),(6147212432595,12085861810176,169),(409540440307245,802532616044544,129),(282754189116165,555866667417600,151),(256119506931795,503985778458624,153),(6317886793335,12399780298752,159)]

set_option maxHeartbeats 0 in
private lemma ch2_51 : T2_51.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_52 : List (ℕ × ℕ × ℕ) := [(1663835877015,3310859059200,91),(2243691076965,4446361092096,99),(2137201945905,4234629611520,85),(2613485525235,5179655061504,133),(2819170011255,5580773130240,129),(3093415992615,6114870558720,111),(2872414576785,5670152699904,103),(3299100478635,6539968512000,201),(3729433268535,7343839641600,111),(4861427319255,9533639098368,103),(4524454863435,8902532136960,133),(312127062461565,613217286291456,103),(159925648450035,315966316216320,109),(3944599663485,7798912450560,213),(4374932453385,8610958540800,159),(187747757383485,371022223638528,85),(354651965257395,696715562188800,111),(127144501146195,251992889229312,115),(445096247652615,872161208303616,109),(437213863821345,859111518633984,109),(526498435816665,1031776088555520,103),(315720705946035,622151292026880,115),(5598098705355,10969707184128,129),(4778278271715,9388488130560,153),(147632718211095,292561403904000,151),(5875991574765,11510344581120,129),(5493068329515,10810567950336,175),(403355425787535,797402010746880,129),(245976160122615,484221630283776,153),(489296530818615,960183462002688,115),(6650590596585,13047237181440,153),(177136771913205,352327723646976,99),(64593077312595,128951193305088,75),(79093833577005,157755076706304,115)]

set_option maxHeartbeats 0 in
private lemma ch2_52 : T2_52.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_53 : List (ℕ × ℕ × ℕ) := [(1725211209345,3428033495040,75),(2576394880215,5120795344896,175),(2112510720255,4193754808320,115),(3056325347595,6049470873600,151),(2360499107655,4669537517568,85),(2542114132545,5035775754240,111),(3570536562645,7050086055936,133),(3482281871835,6856066990080,103),(3581477226795,7063165992960,129),(3776221048665,7455564103680,153),(3924284703495,7717707841536,103),(4600417747965,9033876504576,129),(3655144365405,7193965363200,111),(3810501796335,7534043725824,193),(4587288950985,9005536641024,109),(256500457270395,505002471063552,99),(203051666009595,400224000540672,115),(4749940158015,9319455129600,115),(260253834451455,513036004884480,91),(103156108543995,204804836425728,109),(151555418610765,300351323897856,75),(163215978461835,323908290478080,111),(117656864808405,233711224750080,153),(265691344534005,525470120017920,105),(229493063127315,454823745159168,103),(282890068577805,559579325792256,109),(447595202957565,878660438261760,111),(4431931520055,8740667916288,199),(173169794705505,343028297170944,159),(5399086230915,10586574028800,141),(180493475287515,356717132513280,175),(330941465524605,650200036147200,141),(148081393054335,294703243591680,91)]

set_option maxHeartbeats 0 in
private lemma ch2_53 : T2_53.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_54 : List (ℕ × ℕ × ℕ) := [(2058644390205,4083392839680,91),(364029788415345,718733819510784,129),(2916392459565,5768252227584,109),(3421851143295,6744342528000,111),(3944814889665,7782562529280,141),(4460484859935,8755382845440,103),(4184780123355,8299220041728,283),(3852183933195,7597263421440,165),(4145393732415,8153160744960,133),(4614383535645,9057402224640,111),(286384624320405,563158732308480,103),(167550777211155,330966823993344,99),(162664676601765,321352934031360,115),(192940411815255,380820913127424,129),(4081937880345,8065961164800,201),(395506079174895,777193508044800,99),(151931885070615,300363041341440,111),(213396536265315,420508257878016,133),(4755882791985,9346704998400,141),(182664210667965,360825731481600,151),(5769717669885,11330495447040,141),(225225582344295,446649602015232,105),(4454649839055,8771732766720,175),(126186314192835,250791442513920,81),(98998763780085,196843242258432,73),(390637483628145,767319926833152,115),(225689466504255,444693333934080,153),(5344490523255,10506459414528,169),(175899233335215,349737078620160,99),(6824397693945,13406935449600,165),(5628947791155,11036196864000,151),(5413052018595,10620182200320,159),(106615654161315,212281927925760,111)]

set_option maxHeartbeats 0 in
private lemma ch2_54 : T2_54.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_55 : List (ℕ × ℕ × ℕ) := [(2262248356485,4486418399232,99),(2314034166795,4586152919040,111),(2605055833185,5162215145472,129),(3095926964715,6114870558720,133),(3252743150865,6409169141760,99),(3633478263285,7189605384192,195),(3667029633345,7239745142784,165),(1336668169395,2668307152896,73),(4042659102495,7965136650240,159),(211897772889855,417985737523200,91),(185115756428265,365327546056704,133),(5484638637465,10790948044800,151),(327716372959365,644461895024640,111),(4415371061205,8684351520768,153),(149236942414755,295264863387648,103),(378208996766835,744416003358720,105),(207123996432405,410428803907584,109),(130335121651605,258312406302720,141),(295377957864795,582895131033600,99),(5406595233195,10624178847744,153),(145247246888055,288572840607744,99),(339519161444385,669974403022848,105),(337892649374085,666576480632832,111),(178670975866305,353026955280384,165),(552309973518615,1080578559836160,111),(571867504753155,1120763396358144,111),(248256517370745,488891712798720,153),(5381796394455,10594748989440,181),(6249026372745,12229741117440,133),(7879185331095,15377100963840,115),(432505324810455,847117761380352,129),(337765737669945,665046672998400,141),(594872074572555,1164792099373056,115),(94240411865535,188093581885440,73),(78275065360245,156032748748800,81)]

set_option maxHeartbeats 0 in
private lemma ch2_55 : T2_55.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_56 : List (ℕ × ℕ × ℕ) := [(1608104253405,3204584570880,99),(1950911730105,3884741296128,133),(3756850692465,7393434402816,115),(2533684440495,5022695817216,129),(2144196796755,4252614524928,103),(3973475842635,7847962214400,181),(4179160328655,8240360325120,141),(4386303569895,8632758435840,129),(4076318085645,8044161269760,165),(4725464158545,9270405365760,109),(4624810048365,9112356126720,153),(3931901318865,7749862686720,159),(4579588636545,9012894105600,151),(4362234108765,8583708672000,151),(303663795127485,597591939022848,103),(303397572299835,596285716561920,109),(241207919760795,475556262838272,115),(4294401991035,8449639317504,153),(318737842193355,627044005969920,111),(263345259601905,519550903517184,91),(109108152680865,216495438888960,91),(242637499876395,477634337832960,133),(136674250073205,270612997079040,133),(140149734384855,278266667728896,85),(264518098798785,521088886112256,133),(5817342440715,11390445158400,115),(407780260822155,800428562841600,111),(131840664651735,261387553996800,151),(298286094008955,588650484989952,103),(240098536415985,472809748561920,141),(5868398873415,11510344581120,133),(511773461700735,1001991028211712,109),(127007079230265,252162110914560,165),(406508226270315,800545283112960,111),(337182343195035,666576480632832,111),(414206806943865,812307007733760,115),(152923324468785,304021336227840,85),(201122055692805,396796557459456,159),(422860872286515,831994356695040,115),(365249523005445,720137596502016,115),(280076452597695,552116404224000,151),(7300896499455,14258766348288,115),(305795036503905,600726082682880,141),(196288470271335,387468609454080,169),(396948273936045,784601248628736,133),(5661985009785,11124486438912,169)]

set_option maxHeartbeats 0 in
private lemma ch2_56 : T2_56.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_57 : List (ℕ × ℕ × ℕ) := [(2702278281495,5362774179840,165),(2228912212605,4414478745600,91),(2805120524505,5558973235200,151),(5774416774815,11312510533632,133),(2907962767515,5755172290560,133),(3559296973245,7063165992960,241),(544428534291135,1066870513336320,115),(3005699367255,5928481456128,99),(3288697879935,6489283756032,109),(3132611071395,6180270243840,109),(3196066923465,6300169666560,103),(4279192674315,8438739369984,159),(4176350431305,8240360325120,169),(4222301220735,8301400031232,129),(4448408279835,8755382845440,141),(164527100479365,324938199269376,103),(208902434271765,412246915153920,85),(195804271151385,386636807208960,91),(114011865965985,226023355514880,99),(271092086810805,533957909151744,129),(105955890263535,210340102275072,115),(98964805871685,196601263423488,85),(274586534940315,541538005155840,115),(120226163203185,238817168916480,111),(201128727704385,397523811041280,109),(94677524280105,188199038877696,109),(4955325718785,9728203161600,141),(410806556139135,807417700024320,111),(130123817370885,258312406302720,169),(125290231949415,249086963220480,181),(229401592000815,452224834338816,153),(6061062175545,11870042849280,133),(6538075132485,12789271756800,129),(4656280898685,9195195727872,229),(410501676298155,808575546949632,129),(273520184874495,538150846464000,151),(4603036333155,9074206310400,201),(157994065226595,315282072010752,105),(72330123687315,144330292592640,75),(465524464441335,912064008683520,129)]

set_option maxHeartbeats 0 in
private lemma ch2_57 : T2_57.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_58 : List (ℕ × ℕ × ℕ) := [(1773888197055,3531582996480,109),(1842449692395,3662382366720,85),(2390941655115,4743657160704,129),(4883224948485,9598493786112,169),(2848261416585,5628460400640,103),(2806686892815,5545348300800,111),(3658599941295,7198870339584,103),(3840214966185,7553663631360,111),(4413505767645,8698158120960,141),(3710385751605,7319314759680,159),(3892000776495,7681193017344,175),(246560307889155,485862435717120,111),(396230781593985,779096230133760,103),(4990443457155,9785427886080,115),(300780780661335,592208227860480,111),(5051711176395,9932577177600,151),(175131629164245,345954115584000,151),(324403862694015,639025773281280,99),(266944953333435,524915312689152,129),(4617002120835,9074206310400,151),(427344571681365,839368988688384,109),(185116079267535,365636741234688,153),(320410520279265,629412700815360,115),(129797893192305,257454035435520,133),(233134654221885,459222055649280,141),(6384284069865,12484527390720,111),(5393789275485,10575129083904,133),(106990255327605,212764386852864,99),(5818287044505,11394078474240,129),(465747761603085,914908894986240,111),(448416290834265,882233577308160,111),(6573192870855,12916437811200,159),(4781112083085,9417554657280,193),(252727195581705,497354386636800,151),(351374787956595,689676466913280,133),(221856288238455,437286002098176,159),(6916000347555,13585694588928,165),(540471038992365,1057657196445696,115),(309375037039965,611236357079040,141),(118294149527385,235569665802240,81),(279516505819395,556430330953728,139),(347697995424585,682710037954560,141)]

set_option maxHeartbeats 0 in
private lemma ch2_58 : T2_58.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_59 : List (ℕ × ℕ × ℕ) := [(1702516804365,3387703689216,85),(2970904468155,5875071713280,111),(346407834045585,680207410003968,133),(2447940721785,4839576698880,81),(2868062225145,5689772605440,175),(3142308206505,6239129960448,213),(2678424046545,5297374494720,109),(2758655583645,5447793770496,99),(3485115683205,6888766832640,159),(3986927478885,7847962214400,129),(189526733288295,373937959600128,129),(177021554164845,349513357197312,129),(282660960309195,555921030905856,115),(179710769412915,355287876894720,91),(133996298328555,265255672872960,103),(207753879762195,409585965465600,141),(4273572879615,8449639317504,229),(427468673488155,837958807977984,109),(161326806752865,319759089205248,103),(505647012616005,990921722757120,103),(92855024858895,184508861644800,91),(4417989646395,8711238057984,193),(5376391825935,10539522588672,129),(255473409896445,505359716843520,103),(5299807176885,10395279949824,133),(4224704579745,8338459852800,201),(430374513886395,846290727862272,111),(251506325075655,497721033621504,115),(124221908976945,247018970677248,129),(210546666630885,415557955878912,153),(335051424657885,661675182981120,111),(117605724676635,234049123123200,151),(1325428579995,2648687247360,91),(66385182014385,132627836436480,69)]

set_option maxHeartbeats 0 in
private lemma ch2_59 : T2_59.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_60 : List (ℕ × ℕ × ℕ) := [(1562583916335,3113025011712,85),(2419602608085,4795976908800,111),(2933813823135,5827111944192,199),(2246740114515,4447178588160,81),(3036656066145,6003691094016,109),(3127098889785,6180270243840,141),(3661003300305,7210315284480,109),(3802502556645,7477363998720,99),(3962236253235,7847962214400,241),(4441437343005,8740667916288,133),(4059243475365,7985301553152,133),(244138989450135,480954734346240,99),(174460087611615,344475673952256,103),(4804667392785,9427092111360,111),(4378710868545,8603691909120,129),(4054867209705,8004921458688,193),(395001266169705,777672560738304,111),(4286809289685,8446369333248,165),(348144589748085,684048006512640,109),(4476447468285,8828957491200,181),(4934496607365,9684966703104,129),(153974788057155,304439621713920,133),(222196393430895,437671860240384,133),(4952001670005,9728203161600,141),(115657664693415,229368140660736,99),(152363592916665,301364474019840,141),(5779115879745,11366465273856,159),(275127326588595,543171907289088,99),(172280707312935,342024003256320,91),(220161429898995,434213034393600,151),(5768175215595,11301065588736,129),(336891751981005,664500449378304,115),(6553714901565,12814250803200,115),(139474031792745,276763292467200,181),(100325417953605,200234215931904,75),(151917943196955,303215830106112,103),(175880185818285,350313413345280,105),(80518439576445,160658822725632,75),(456973564180965,898417274388480,129)]

set_option maxHeartbeats 0 in
private lemma ch2_60 : T2_60.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def CH : List (List (ℕ × ℕ × ℕ)) := [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13, T2_14, T2_15, T2_16, T2_17, T2_18, T2_19, T2_20, T2_21, T2_22, T2_23, T2_24, T2_25, T2_26, T2_27, T2_28, T2_29, T2_30, T2_31, T2_32, T2_33, T2_34, T2_35, T2_36, T2_37, T2_38, T2_39, T2_40, T2_41, T2_42, T2_43, T2_44, T2_45, T2_46, T2_47, T2_48, T2_49, T2_50, T2_51, T2_52, T2_53, T2_54, T2_55, T2_56, T2_57, T2_58, T2_59, T2_60]

private lemma CH_all : ∀ L ∈ CH, L.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  intro L hL
  simp only [CH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ch2_0, ch2_1, ch2_2, ch2_3, ch2_4, ch2_5, ch2_6, ch2_7, ch2_8, ch2_9, ch2_10, ch2_11, ch2_12, ch2_13, ch2_14, ch2_15, ch2_16, ch2_17, ch2_18, ch2_19, ch2_20, ch2_21, ch2_22, ch2_23, ch2_24, ch2_25, ch2_26, ch2_27, ch2_28, ch2_29, ch2_30, ch2_31, ch2_32, ch2_33, ch2_34, ch2_35, ch2_36, ch2_37, ch2_38, ch2_39, ch2_40, ch2_41, ch2_42, ch2_43, ch2_44, ch2_45, ch2_46, ch2_47, ch2_48, ch2_49, ch2_50, ch2_51, ch2_52, ch2_53, ch2_54, ch2_55, ch2_56, ch2_57, ch2_58, ch2_59, ch2_60]

private def pickB : List (List (ℕ × ℕ × ℕ)) → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | L :: _, 0 => L
  | _ :: t, n+1 => pickB t n

private lemma pickB_mem : ∀ (l : List (List (ℕ × ℕ × ℕ))) (n : ℕ) (x : ℕ × ℕ × ℕ),
    x ∈ pickB l n → ∃ L ∈ l, x ∈ L
  | [], _, x, h => by simp [pickB] at h
  | L :: _, 0, x, h => ⟨L, by simp, h⟩
  | _ :: t, n+1, x, h => by
    obtain ⟨L, hL, hx⟩ := pickB_mem t n x h
    exact ⟨L, by simp [hL], hx⟩

private def g2 (c sc p0 : ℕ) : Bool :=
  (pickB CH (c % 61)).any (fun x => x.1 == c && x.2.1 == sc && x.2.2 == p0)

private lemma g2_sound {c sc p0 : ℕ} (h : g2 c sc p0 = true) : srch (10^21) 2 c sc p0 = true := by
  unfold g2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨L, hL, hxL⟩ := pickB_mem CH _ x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := List.all_eq_true.mp (CH_all L hL) x hxL
  rw [h1, h2, h3] at this
  exact this

private lemma g2_good : Good (10^21) 30 2 g2 := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  exact srch_good rfl 2 c p0 R (g2_sound hs) hp0 cpos dc cop hR top eqn defi

set_option maxHeartbeats 0 in
private lemma tupc_ok : step (10^21) (step (10^21) (step (10^21) g2 2) 3) 4 5978505 (sig 5978505) 45 = true := by
  rw [sigB]; decide +kernel

private lemma excl {R : ℕ} (hR : Rest 5 45 R)
    (top : 5978505 * R < 10^21)
    (eqn : sig (5978505 * R) = 2*(5978505 * R) + 30)
    (defi : ∀ d ∈ (5978505 * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < 45 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 45 R hR q hq hlt)
  have cop : Nat.Coprime 5978505 R := by
    rw [show (5978505:ℕ) = 3*5*13*23*31*43 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cpR 3 (by norm_num) (by norm_num)) (cpR 5 (by norm_num) (by norm_num))) (cpR 13 (by norm_num) (by norm_num))) (cpR 23 (by norm_num) (by norm_num))) (cpR 31 (by norm_num) (by norm_num))) (cpR 43 (by norm_num) (by norm_num))
  exact step_good rfl (step_good rfl (step_good rfl g2_good)) _ 45 R tupc_ok le_rfl (by norm_num) (by norm_num) cop hR top eqn defi

private def start : Finset ℕ := {1,3,5,13,15,23,31,39}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 130 at hi
  have u : i ≤ 99 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{5,13,15},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{5,39},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{1,3,15,31},by decide,by decide⟩
  · exact ⟨{5,15,31},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,13,39},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{1,3,15,39},by decide,by decide⟩
  · exact ⟨{5,15,39},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{1,3,5,13,39},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{5,13,15,31},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{1,3,23,39},by decide,by decide⟩
  · exact ⟨{5,23,39},by decide,by decide⟩
  · exact ⟨{1,5,23,39},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{31,39},by decide,by decide⟩
  · exact ⟨{1,31,39},by decide,by decide⟩
  · exact ⟨{3,15,23,31},by decide,by decide⟩
  · exact ⟨{3,31,39},by decide,by decide⟩
  · exact ⟨{1,3,31,39},by decide,by decide⟩
  · exact ⟨{5,31,39},by decide,by decide⟩
  · exact ⟨{1,5,31,39},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39},by decide,by decide⟩
  · exact ⟨{3,15,23,39},by decide,by decide⟩
  · exact ⟨{1,3,15,23,39},by decide,by decide⟩
  · exact ⟨{5,15,23,39},by decide,by decide⟩
  · exact ⟨{13,31,39},by decide,by decide⟩
  · exact ⟨{1,13,31,39},by decide,by decide⟩
  · exact ⟨{15,31,39},by decide,by decide⟩
  · exact ⟨{1,15,31,39},by decide,by decide⟩
  · exact ⟨{1,3,13,31,39},by decide,by decide⟩
  · exact ⟨{3,15,31,39},by decide,by decide⟩
  · exact ⟨{1,3,15,31,39},by decide,by decide⟩
  · exact ⟨{5,15,31,39},by decide,by decide⟩
  · exact ⟨{1,5,15,31,39},by decide,by decide⟩
  · exact ⟨{1,3,5,13,31,39},by decide,by decide⟩
  · exact ⟨{23,31,39},by decide,by decide⟩
  · exact ⟨{1,23,31,39},by decide,by decide⟩
  · exact ⟨{5,13,15,23,39},by decide,by decide⟩
  · exact ⟨{3,23,31,39},by decide,by decide⟩
  · exact ⟨{1,3,23,31,39},by decide,by decide⟩
  · exact ⟨{5,23,31,39},by decide,by decide⟩
  · exact ⟨{1,5,23,31,39},by decide,by decide⟩

private lemma cA {x : ℕ} (X : x.Prime) (hx : 45 ≤ x) : Nat.Coprime 5978505 x := by
  rw [show (5978505:ℕ) = 3*5*13*23*31*43 by norm_num]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_small X (i := 3) (by norm_num) (by omega)) (cop_small X (i := 5) (by norm_num) (by omega))) (cop_small X (i := 13) (by norm_num) (by omega))) (cop_small X (i := 23) (by norm_num) (by omega))) (cop_small X (i := 31) (by norm_num) (by omega))) (cop_small X (i := 43) (by norm_num) (by omega))

private lemma smallEc0 {E y z : ℕ} (h : 12*y + 6 + E = 12*z) (pos : 0 < E) (lo : E < 31) :
    E = 6 ∨ E = 18 ∨ E = 30 := by
  omega

private lemma smallEc {E u X : ℕ} (h : 2*(5978505*(2*u+1)) + E = 11354112 * X) (pos : 0 < E) (lo : E < 31) :
    E = 6 ∨ E = 18 ∨ E = 30 := by
  have e1 : 2*(5978505*(2*u+1)) = 12*(1992835*u + 996417) + 6 := by ring
  have e2 : 11354112 * X = 12*(946176*X) := by ring
  rw [e1, e2] at h
  exact smallEc0 h pos lo

set_option maxHeartbeats 4000000 in
private lemma boxH (e f g k l h p q r t v s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (V : v.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t)
    (oV : Odd v) (oS : Odd s)
    (hp : 45 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hv : t+2 ≤ v) (hs : v+2 ≤ s)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h) :
    let n := 3*5*13*23*31*43*p^e*q^f*r^g*t^k*v^l*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have hvl : v ≤ v^l := Nat.le_self_pow (by omega) v
  set M := p^e*q^f*r^g*t^k*v^l with hM
  have en : n = 5978505 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t*v ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe hqf) hrg) htk) hvl
    simpa [hM] using this
  have top' : 5978505 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : v ≤ 5625 := by
    by_contra hc
    push Not at hc
    have k1 : 45*47*49*51*v ≤ p*q*r*t*v :=
      Nat.mul_le_mul_right v (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega))
    have k2 : 5978505*(45*47*49*51*v)*v ≤ 5978505 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 5978505*(45*47*49*51*5626)*5626 ≤ 5978505*(45*47*49*51*v)*v :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 280125405 ≤ M := by
    have : 45*47*49*51*53 ≤ p*q*r*t*v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*31 ≤ 5375607*M := by
    by_contra hc
    push Not at hc
    have k1 : 5375607*280125405 ≤ 5375607*M := Nat.mul_le_mul_left _ M4
    have k2 : 48575615741798 ≤ s := by omega
    have k3 : 5978505 * 280125405 * 48575615741798 ≤ 5978505 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 5626 M := by
    have hp' : p ≤ 5626 := by omega
    have hq' : q ≤ 5626 := by omega
    have hr' : r ≤ 5626 := by omega
    have ht' : t ≤ 5626 := by omega
    have hv' : v ≤ 5626 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr P hp' e) (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T ht' k)) (bound_pwr V hv' l)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 55) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5978505 * M) s := by
    change Nat.Coprime (3*5*13*23*31*43 * (p^e*q^f*r^g*t^k*v^l)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have cvS : Nat.Coprime v s := (Nat.coprime_primes V Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cps (i := 3) (by norm_num) (by norm_num)) (cps (i := 5) (by norm_num) (by norm_num))) (cps (i := 13) (by norm_num) (by norm_num))) (cps (i := 23) (by norm_num) (by norm_num))) (cps (i := 31) (by norm_num) (by norm_num))) (cps (i := 43) (by norm_num) (by norm_num))) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ cpS) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS)) (Nat.Coprime.pow_left _ cvS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow).mul oV.pow
  have oddm : Odd (5978505 * M) := (show Odd 5978505 by decide).mul oddM
  -- small excess: n = A·R'' with R'' odd and coprime to A fixes E mod gcd(σA, 4A)
  have small : ∀ E : ℕ, 0 < E → E < 31 → 2*(5978505*M*s^h)+E = sig (5978505*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have hE0 := hE
    have cR : Nat.Coprime 5978505 (1 * M * s^h) := by
      rw [hM]
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) ?_)
        (Nat.Coprime.pow_right _ (cA Sp (by omega)))
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (cA P hp)) (Nat.Coprime.pow_right _ (cA Q (by omega)))) (Nat.Coprime.pow_right _ (cA R (by omega)))) (Nat.Coprime.pow_right _ (cA T (by omega)))) (Nat.Coprime.pow_right _ (cA V (by omega)))
    have e3 : 5978505*M*s^h = 5978505 * (1 * M * s^h) := by ring
    rw [e3, sig_mul cR, sigA] at hE
    have oR' : Odd (1 * M * s^h) := ((show Odd 1 by decide).mul oddM).mul oS.pow
    obtain ⟨u,hu⟩ := oR'
    rw [hu] at hE
    have h3 : E = 6 ∨ E = 18 ∨ E = 30 := smallEc hE pos lo
    rcases h3 with h3 | h3 | h3
    · subst h3
      exact ⟨{1,5}, by decide, by decide⟩
    · subst h3
      exact ⟨{3,15}, by decide, by decide⟩
    · exfalso
      subst h3
      have eN : 5978505*M*s^h = 5978505 * (p^e*(q^f*(r^g*(t^k*(v^l*s^h))))) := by
        rw [hM]; ring
      rw [eN] at hE0 top hdef
      exact excl
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk (rest_succ V hv hl
          (rest_zero Sp hs hh))))))
        top hE0.symm (fun d hd => deficient_sig (hdef d hd))
  exact concludeTop (B := 5978505) (K := 39) (L := 31) (S := 5375607) (W := 5626)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(5,1,true),(13,1,true),(23,1,true),(31,1,true),(43,1,true)],45,6) := by
  intro fitsBox closed xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  change List.Forall₂ _ [(3,1,true),(5,1,true),(13,1,true),(23,1,true),(31,1,true),(43,1,true)] xs at hs0
  change ys.length = 6 at hl0
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, w0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, w1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, w2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, w3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, w4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, w5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨v,l⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨s,k⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hv,_,V,oV,hl,hs,_,S,oS,hk,_⟩
  have eq0 : 1 = e0 := w0 rfl
  subst e0
  have eq1 : 1 = e1 := w1 rfl
  subst e1
  have eq2 : 1 = e2 := w2 rfl
  subst e2
  have eq3 : 1 = e3 := w3 rfl
  subst e3
  have eq4 : 1 = e4 := w4 rfl
  subst e4
  have eq5 : 1 = e5 := w5 rfl
  subst e5
  intro n top hw hdd
  have en : n = 3*5*13*23*31*43*p^a*q^b*r^c*t^d*v^l*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH a b c d l k p q r t v s P Q R T V S oP oQ oR oT oV oS hp hq hr ht hv hs
    ha hb hc hd hl hk top hw hdd


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := caseH
