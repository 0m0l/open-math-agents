import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1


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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 77 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 78*L ≤ 76*S)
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
        have m_le : B*M + 78*L ≤ 76*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (78*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 78*L)*M = B*M + 78*L*M := by ring
          have : 76*S*M = 76*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 77*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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

/-! ## congruence filter: 3, 5, 41 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 41 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 615 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 69 are coprime to the product of the odd primes 5..67 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) :
    Nat.gcd p 1309720258513377842646515 = 1 := by
  have e : PL.prod = 1309720258513377842646515 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 69 := by decide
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
      else (Nat.gcd p 1309720258513377842646515 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 69 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 1309720258513377842646515 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 69 ≤ y → Cover Bd c sc j k cap y := by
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
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22)

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 69 ≤ p0 → 0 < c → 615 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : Good Bd E 0 (leafB Bd) := by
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
  rcases hs with hs | ⟨⟨⟨h2, h7⟩, h11⟩, h22⟩
  · omega
  · rcases hE with rfl | rfl | rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h7
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h11
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h22

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 69 ≤ p0) (cpos : 0 < c) (dc : 615 ∣ c) (cop : Nat.Coprime c R)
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
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by rcases hE with h|h|h|h <;> omega) Ypos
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

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 69 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 69 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)





/-! ## abundancy tail: six free primes ≥ 137 -/

private lemma sig81t : sig 81 = 121 := by decide

private lemma tail (a b c e f g k h x p q r t s : ℕ) (X : x.Prime) (P : p.Prime) (Q : q.Prime)
    (R : r.Prime) (T : t.Prime) (Sp : s.Prime)
    (hx : 137 ≤ x) (hp : x+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    (81*5^a*41^b*x^c*p^e*q^f*r^g*t^k*s^h).Weird → False := by
  intro hw
  have hR : Rest 5 137 (x^c*(p^e*(q^f*(r^g*(t^k*s^h))))) :=
    rest_succ X hx hc (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg
      (rest_succ T ht hk (rest_zero Sp hs hh)))))
  have en : 81*5^a*41^b*x^c*p^e*q^f*r^g*t^k*s^h
      = 81*5^a*41^b*(x^c*(p^e*(q^f*(r^g*(t^k*s^h))))) := by ring
  rw [en] at hw
  generalize x^c*(p^e*(q^f*(r^g*(t^k*s^h)))) = Rv at hR hw
  have cpR : ∀ q, q.Prime → q < 137 → Nat.Coprime q Rv := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 137 Rv hR q hq hlt)
  have c81 : Nat.Coprime 81 Rv := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^a) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^a) (41^b) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have cop : Nat.Coprime (81*5^a*41^b) Rv :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num)))
  have hsig : sig (81*5^a*41^b*Rv) = 121 * sig (5^a) * sig (41^b) * sig Rv := by
    rw [sig_mul cop, sig_mul c41, sig_mul c5, sig81t]
  have b5 : sig (5^a) * (5-1) ≤ 5 * 5^a := pp_bound (by norm_num) (by norm_num) le_rfl a
  have b41 : sig (41^b) * (41-1) ≤ 41 * 41^b := pp_bound (by norm_num) (by norm_num) le_rfl b
  have bR : sig Rv * (137-1)^(5+1) ≤ 137^(5+1) * Rv := rest_sig 5 137 Rv hR 137 (by norm_num) le_rfl
  have ab : 81*5^a*41^b*Rv < ∑ i ∈ (81*5^a*41^b*Rv).properDivisors, i := hw.1
  have se := sig_eq (81*5^a*41^b*Rv)
  rw [hsig] at se
  generalize sig (5^a) = A5 at b5 se
  generalize sig (41^b) = A41 at b41 se
  generalize sig Rv = AR at bR se
  generalize 5^a = U5 at b5 se ab
  generalize 41^b = U41 at b41 se ab
  generalize (∑ i ∈ (81*U5*U41*Rv).properDivisors, i) = SS at se ab
  norm_num at b5 b41 bR
  have key : (A5*A41*AR) * (4*40*6327518887936) ≤ (5*41*6611856250609) * (U5*U41*Rv) := by
    calc (A5*A41*AR) * (4*40*6327518887936) = (A5*4)*(A41*40)*(AR*6327518887936) := by ring
      _ ≤ (5*U5)*(41*U41)*(6611856250609*Rv) := Nat.mul_le_mul (Nat.mul_le_mul b5 b41) bR
      _ = (5*41*6611856250609) * (U5*U41*Rv) := by ring
  have h2 : 162*(U5*U41*Rv) < 121*(A5*A41*AR) := by
    have : 121 * A5 * A41 * AR = 121*(A5*A41*AR) := by ring
    have : 81 * U5 * U41 * Rv = 81*(U5*U41*Rv) := by ring
    omega
  generalize A5*A41*AR = PP at key h2
  generalize U5*U41*Rv = NN at key h2
  omega


namespace B67

private def start : Finset ℕ := {675,615,603,405,369,335,225,205,201,135,123,81,75,67,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 67^(≥1)] + 5 free primes ≥ 69 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,67,75,81,123,135,201,205,225,335,369,405,603,615,675,1005,1025,1107,1675,1809,1845,2025,2747,3015,3075,3321,5025,5427,5535,8241,9045,9225,13735,15075,16605,24723,27135,27675,41205,45225,68675,74169,83025,123615,135675,206025,222507,370845,618075,1112535,1854225]

private lemma certB : testChain 5562675 229 23 5150181 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 5562675 = 10712856 := by
  change sig (81*25*41*67) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 67)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 67)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*67*69^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*67*69^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*69^5) 67 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 69) 40 (67^1) (geo 67 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 69 R)
    (top : 81*5^(2+x)*41^(1+y)*67^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*67^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*67^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*67^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 69 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 69 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (67^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*67^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 67 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*67^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 67 (by norm_num) (by norm_num)))
  have Rge : 69^(4+1) ≤ R := rest_ge 4 69 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 67 ≤ 67^(1+z) := Nat.le_self_pow (by omega) 67
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*67*69^5*5^(2+x) = 81*5^(2+x)*41*67*69^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*67^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*67*69^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*67*69^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*67^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*67^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*69^5*67^(1+z)
        = 81*5^(2+x)*41^(1+y)*67^(1+z)*69^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*67^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 41205 ∣ 81*5^(2+x)*41^(1+y)*67^(1+z) := by
    rw [show (41205:ℕ) = 3*5*41*67 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 67 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 67 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*67^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 41205) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 69 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 41205) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 69 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*67^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 67^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*67^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 5562675 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 5562675 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 22420 := by
    by_contra hc
    push Not at hc
    have k1 : 69*71*73*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 5562675*(69*71*73*t)*t ≤ 5562675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 5562675*(69*71*73*22421)*22421 ≤ 5562675*(69*71*73*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 26822025 ≤ M := by
    have : 69*71*73*75 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5150181*M := by
    by_contra hc
    push Not at hc
    have k1 : 5150181*26822025 ≤ 5150181*M := Nat.mul_le_mul_left _ M4
    have k2 : 6006012327673 ≤ s := by omega
    have k3 : 5562675 * 26822025 * 6006012327673 ≤ 5562675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 22420 M := by
    have hp' : p ≤ 22420 := by omega
    have hq' : q ≤ 22420 := by omega
    have hr' : r ≤ 22420 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 77) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5562675 * M) s := by
    change Nat.Coprime (3^4*5^2*41*67 * (5^a'*41^b'*67^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 67 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (5562675 * M) := (show Odd 5562675 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(5562675*M*s^h)+E = sig (5562675*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 5562675*M*s^h
          = 81*5^(2+a')*41^(1+b')*67^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 5562675) (K := 229) (L := 23) (S := 5150181) (W := 22420)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(67,1,false)] 69 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*67^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B67


namespace B71

private def start : Finset ℕ := {675,639,615,405,369,355,225,213,205,135,123,81,75,71,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 71^(≥1)] + 5 free primes ≥ 73 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,71,75,81,123,135,205,213,225,355,369,405,615,639,675,1025,1065,1107,1775,1845,1917,2025,2911,3075,3195,3321,5325,5535,5751,8733,9225,9585,14555,15975,16605,26199,27675,28755,43665,47925,72775,78597,83025,130995,143775,218325,235791,392985,654975,1178955,1964925]

private lemma certB : testChain 5894775 271 23 5448249 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 5894775 = 11343024 := by
  change sig (81*25*41*71) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 71)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 71)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*71*73^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*71*73^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*73^5) 71 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 73) 40 (71^1) (geo 71 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 73 R)
    (top : 81*5^(2+x)*41^(1+y)*71^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*71^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*71^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*71^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 73 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 73 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (71^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*71^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 71 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*71^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 71 (by norm_num) (by norm_num)))
  have Rge : 73^(4+1) ≤ R := rest_ge 4 73 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 71 ≤ 71^(1+z) := Nat.le_self_pow (by omega) 71
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*71*73^5*5^(2+x) = 81*5^(2+x)*41*71*73^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*71^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*71*73^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*71*73^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*71^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*71^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*73^5*71^(1+z)
        = 81*5^(2+x)*41^(1+y)*71^(1+z)*73^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*71^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 43665 ∣ 81*5^(2+x)*41^(1+y)*71^(1+z) := by
    rw [show (43665:ℕ) = 3*5*41*71 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 71 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 71 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*71^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 43665) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 73 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 43665) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*71^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 71^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*71^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 5894775 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 5894775 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 20059 := by
    by_contra hc
    push Not at hc
    have k1 : 73*75*77*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 5894775*(73*75*77*t)*t ≤ 5894775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 5894775*(73*75*77*20060)*20060 ≤ 5894775*(73*75*77*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 33304425 ≤ M := by
    have : 73*75*77*79 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5448249*M := by
    by_contra hc
    push Not at hc
    have k1 : 5448249*33304425 ≤ 5448249*M := Nat.mul_le_mul_left _ M4
    have k2 : 7889165226164 ≤ s := by omega
    have k3 : 5894775 * 33304425 * 7889165226164 ≤ 5894775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 20059 M := by
    have hp' : p ≤ 20059 := by omega
    have hq' : q ≤ 20059 := by omega
    have hr' : r ≤ 20059 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 81) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5894775 * M) s := by
    change Nat.Coprime (3^4*5^2*41*71 * (5^a'*41^b'*71^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 71 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (5894775 * M) := (show Odd 5894775 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(5894775*M*s^h)+E = sig (5894775*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 5894775*M*s^h
          = 81*5^(2+a')*41^(1+b')*71^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 5894775) (K := 271) (L := 23) (S := 5448249) (W := 20059)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(71,1,false)] 73 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*71^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B71


namespace B73

private def start : Finset ℕ := {675,657,615,405,369,365,225,219,205,135,123,81,75,73,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 73^(≥1)] + 5 free primes ≥ 75 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,73,75,81,123,135,205,219,225,365,369,405,615,657,675,1025,1095,1107,1825,1845,1971,2025,2993,3075,3285,3321,5475,5535,5913,8979,9225,9855,14965,16425,16605,26937,27675,29565,44895,49275,74825,80811,83025,134685,147825,224475,242433,404055,673425,1212165,2020275]

private lemma certB : testChain 6060825 294 23 5597283 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 6060825 = 11658108 := by
  change sig (81*25*41*73) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 73)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 73)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*73*75^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*73*75^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*75^5) 73 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 75) 40 (73^1) (geo 73 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 75 R)
    (top : 81*5^(2+x)*41^(1+y)*73^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*73^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*73^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*73^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 75 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 75 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (73^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*73^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 73 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*73^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 73 (by norm_num) (by norm_num)))
  have Rge : 75^(4+1) ≤ R := rest_ge 4 75 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 73 ≤ 73^(1+z) := Nat.le_self_pow (by omega) 73
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*73*75^5*5^(2+x) = 81*5^(2+x)*41*73*75^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*73*75^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*73*75^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*73^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*75^5*73^(1+z)
        = 81*5^(2+x)*41^(1+y)*73^(1+z)*75^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*73^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 44895 ∣ 81*5^(2+x)*41^(1+y)*73^(1+z) := by
    rw [show (44895:ℕ) = 3*5*41*73 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 73 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 73 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*73^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 44895) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 75 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 44895) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*73^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 73^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*73^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 6060825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6060825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 19017 := by
    by_contra hc
    push Not at hc
    have k1 : 75*77*79*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 6060825*(75*77*79*t)*t ≤ 6060825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 6060825*(75*77*79*19018)*19018 ≤ 6060825*(75*77*79*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 36954225 ≤ M := by
    have : 75*77*79*81 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5597283*M := by
    by_contra hc
    push Not at hc
    have k1 : 5597283*36954225 ≤ 5597283*M := Nat.mul_le_mul_left _ M4
    have k2 : 8993185016114 ≤ s := by omega
    have k3 : 6060825 * 36954225 * 8993185016114 ≤ 6060825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 19017 M := by
    have hp' : p ≤ 19017 := by omega
    have hq' : q ≤ 19017 := by omega
    have hr' : r ≤ 19017 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 83) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6060825 * M) s := by
    change Nat.Coprime (3^4*5^2*41*73 * (5^a'*41^b'*73^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 73 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6060825 * M) := (show Odd 6060825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6060825*M*s^h)+E = sig (6060825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 6060825*M*s^h
          = 81*5^(2+a')*41^(1+b')*73^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 6060825) (K := 294) (L := 23) (S := 5597283) (W := 19017)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(73,1,false)] 75 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*73^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B73


namespace B79

private def start : Finset ℕ := {711,675,615,405,395,369,237,225,205,135,123,81,79,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 79^(≥1)] + 5 free primes ≥ 81 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,79,81,123,135,205,225,237,369,395,405,615,675,711,1025,1107,1185,1845,1975,2025,2133,3075,3239,3321,3555,5535,5925,6399,9225,9717,10665,16195,16605,17775,27675,29151,31995,48585,53325,80975,83025,87453,145755,159975,242925,262359,437265,728775,1311795,2186325]

private lemma certB : testChain 6558975 370 23 6044385 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 6558975 = 12603360 := by
  change sig (81*25*41*79) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 79)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 79)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*79*81^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*79*81^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*81^5) 79 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 81) 40 (79^1) (geo 79 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 81 R)
    (top : 81*5^(2+x)*41^(1+y)*79^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*79^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*79^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*79^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 81 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 81 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (79^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*79^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 79 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*79^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 79 (by norm_num) (by norm_num)))
  have Rge : 81^(4+1) ≤ R := rest_ge 4 81 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 79 ≤ 79^(1+z) := Nat.le_self_pow (by omega) 79
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*79*81^5*5^(2+x) = 81*5^(2+x)*41*79*81^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*79^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*79*81^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*79*81^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*79^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*79^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*81^5*79^(1+z)
        = 81*5^(2+x)*41^(1+y)*79^(1+z)*81^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*79^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 48585 ∣ 81*5^(2+x)*41^(1+y)*79^(1+z) := by
    rw [show (48585:ℕ) = 3*5*41*79 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 79 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 79 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*79^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 48585) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 81 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 48585) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 81 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*79^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 79^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*79^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 6558975 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6558975 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 16333 := by
    by_contra hc
    push Not at hc
    have k1 : 81*83*85*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 6558975*(81*83*85*t)*t ≤ 6558975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 6558975*(81*83*85*16334)*16334 ≤ 6558975*(81*83*85*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 49716585 ≤ M := by
    have : 81*83*85*87 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 6044385*M := by
    by_contra hc
    push Not at hc
    have k1 : 6044385*49716585 ≤ 6044385*M := Nat.mul_le_mul_left _ M4
    have k2 : 13065486114138 ≤ s := by omega
    have k3 : 6558975 * 49716585 * 13065486114138 ≤ 6558975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 16333 M := by
    have hp' : p ≤ 16333 := by omega
    have hq' : q ≤ 16333 := by omega
    have hr' : r ≤ 16333 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 89) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6558975 * M) s := by
    change Nat.Coprime (3^4*5^2*41*79 * (5^a'*41^b'*79^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 79 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6558975 * M) := (show Odd 6558975 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6558975*M*s^h)+E = sig (6558975*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 6558975*M*s^h
          = 81*5^(2+a')*41^(1+b')*79^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 6558975) (K := 370) (L := 23) (S := 6044385) (W := 16333)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(79,1,false)] 81 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*79^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B79


namespace B83

private def start : Finset ℕ := {747,675,615,415,405,369,249,225,205,135,123,83,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 83^(≥1)] + 5 free primes ≥ 85 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,83,123,135,205,225,249,369,405,415,615,675,747,1025,1107,1245,1845,2025,2075,2241,3075,3321,3403,3735,5535,6225,6723,9225,10209,11205,16605,17015,18675,27675,30627,33615,51045,56025,83025,85075,91881,153135,168075,255225,275643,459405,765675,1378215,2297025]

private lemma certB : testChain 6891075 427 23 6342453 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 6891075 = 13233528 := by
  change sig (81*25*41*83) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 83)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 83)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*83*85^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*83*85^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*85^5) 83 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 85) 40 (83^1) (geo 83 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 85 R)
    (top : 81*5^(2+x)*41^(1+y)*83^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*83^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*83^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*83^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 85 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 85 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (83^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*83^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 83 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*83^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 83 (by norm_num) (by norm_num)))
  have Rge : 85^(4+1) ≤ R := rest_ge 4 85 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 83 ≤ 83^(1+z) := Nat.le_self_pow (by omega) 83
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*83*85^5*5^(2+x) = 81*5^(2+x)*41*83*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*83^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*83*85^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*83*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*83^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*83^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*85^5*83^(1+z)
        = 81*5^(2+x)*41^(1+y)*83^(1+z)*85^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*83^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 51045 ∣ 81*5^(2+x)*41^(1+y)*83^(1+z) := by
    rw [show (51045:ℕ) = 3*5*41*83 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 83 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 83 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*83^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 51045) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 85 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 51045) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*83^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 83^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*83^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 6891075 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6891075 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 14848 := by
    by_contra hc
    push Not at hc
    have k1 : 85*87*89*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 6891075*(85*87*89*t)*t ≤ 6891075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 6891075*(85*87*89*14849)*14849 ≤ 6891075*(85*87*89*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 59892105 ≤ M := by
    have : 85*87*89*91 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 6342453*M := by
    by_contra hc
    push Not at hc
    have k1 : 6342453*59892105 ≤ 6342453*M := Nat.mul_le_mul_left _ M4
    have k2 : 16515776566674 ≤ s := by omega
    have k3 : 6891075 * 59892105 * 16515776566674 ≤ 6891075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 14848 M := by
    have hp' : p ≤ 14848 := by omega
    have hq' : q ≤ 14848 := by omega
    have hr' : r ≤ 14848 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 93) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6891075 * M) s := by
    change Nat.Coprime (3^4*5^2*41*83 * (5^a'*41^b'*83^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 83 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6891075 * M) := (show Odd 6891075 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6891075*M*s^h)+E = sig (6891075*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 6891075*M*s^h
          = 81*5^(2+a')*41^(1+b')*83^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 6891075) (K := 427) (L := 23) (S := 6342453) (W := 14848)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(83,1,false)] 85 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*83^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B83


namespace B89

private def start : Finset ℕ := {801,675,615,445,405,369,267,225,205,135,123,89,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 89^(≥1)] + 5 free primes ≥ 91 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,89,123,135,205,225,267,369,405,445,615,675,801,1025,1107,1335,1845,2025,2225,2403,3075,3321,3649,4005,5535,6675,7209,9225,10947,12015,16605,18245,20025,27675,32841,36045,54735,60075,83025,91225,98523,164205,180225,273675,295569,492615,821025,1477845,2463075]

private lemma certB : testChain 7389225 523 23 6789555 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 7389225 = 14178780 := by
  change sig (81*25*41*89) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 89)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 89)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*89*91^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*89*91^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*91^5) 89 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 91) 40 (89^1) (geo 89 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 91 R)
    (top : 81*5^(2+x)*41^(1+y)*89^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*89^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*89^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*89^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 91 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 91 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (89^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*89^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 89 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*89^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 89 (by norm_num) (by norm_num)))
  have Rge : 91^(4+1) ≤ R := rest_ge 4 91 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 89 ≤ 89^(1+z) := Nat.le_self_pow (by omega) 89
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*89*91^5*5^(2+x) = 81*5^(2+x)*41*89*91^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*89^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*89*91^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*89*91^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*89^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*89^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*91^5*89^(1+z)
        = 81*5^(2+x)*41^(1+y)*89^(1+z)*91^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*89^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 54735 ∣ 81*5^(2+x)*41^(1+y)*89^(1+z) := by
    rw [show (54735:ℕ) = 3*5*41*89 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 89 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 89 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*89^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 54735) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 91 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 54735) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 91 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*89^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 89^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*89^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 7389225 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 7389225 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 12974 := by
    by_contra hc
    push Not at hc
    have k1 : 91*93*95*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 7389225*(91*93*95*t)*t ≤ 7389225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 7389225*(91*93*95*12975)*12975 ≤ 7389225*(91*93*95*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 77986545 ≤ M := by
    have : 91*93*95*97 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 6789555*M := by
    by_contra hc
    push Not at hc
    have k1 : 6789555*77986545 ≤ 6789555*M := Nat.mul_le_mul_left _ M4
    have k2 : 23021475501627 ≤ s := by omega
    have k3 : 7389225 * 77986545 * 23021475501627 ≤ 7389225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 12974 M := by
    have hp' : p ≤ 12974 := by omega
    have hq' : q ≤ 12974 := by omega
    have hr' : r ≤ 12974 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 99) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (7389225 * M) s := by
    change Nat.Coprime (3^4*5^2*41*89 * (5^a'*41^b'*89^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 89 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (7389225 * M) := (show Odd 7389225 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(7389225*M*s^h)+E = sig (7389225*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 7389225*M*s^h
          = 81*5^(2+a')*41^(1+b')*89^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 7389225) (K := 523) (L := 23) (S := 6789555) (W := 12974)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(89,1,false)] 91 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*89^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B89


namespace B97

private def start : Finset ℕ := {873,675,615,485,405,369,291,225,205,135,123,97,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 97^(≥1)] + 5 free primes ≥ 99 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,97,123,135,205,225,291,369,405,485,615,675,873,1025,1107,1455,1845,2025,2425,2619,3075,3321,3977,4365,5535,7275,7857,9225,11931,13095,16605,19885,21825,27675,35793,39285,59655,65475,83025,99425,107379,178965,196425,298275,322137,536895,894825,1610685,2684475]

private lemma certB : testChain 8053425 672 23 7385691 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 8053425 = 15439116 := by
  change sig (81*25*41*97) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 97)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 97)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*97*99^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*97*99^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*99^5) 97 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 99) 40 (97^1) (geo 97 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 99 R)
    (top : 81*5^(2+x)*41^(1+y)*97^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*97^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*97^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*97^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 99 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 99 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (97^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*97^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 97 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*97^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 97 (by norm_num) (by norm_num)))
  have Rge : 99^(4+1) ≤ R := rest_ge 4 99 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 97 ≤ 97^(1+z) := Nat.le_self_pow (by omega) 97
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*97*99^5*5^(2+x) = 81*5^(2+x)*41*97*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*97^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*97*99^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*97*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*97^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*97^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*99^5*97^(1+z)
        = 81*5^(2+x)*41^(1+y)*97^(1+z)*99^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*97^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 59655 ∣ 81*5^(2+x)*41^(1+y)*97^(1+z) := by
    rw [show (59655:ℕ) = 3*5*41*97 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 97 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 97 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*97^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 59655) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 99 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 59655) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 99 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*97^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 97^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*97^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 8053425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8053425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 10980 := by
    by_contra hc
    push Not at hc
    have k1 : 99*101*103*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 8053425*(99*101*103*t)*t ≤ 8053425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 8053425*(99*101*103*10981)*10981 ≤ 8053425*(99*101*103*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 108139185 ≤ M := by
    have : 99*101*103*105 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7385691*M := by
    by_contra hc
    push Not at hc
    have k1 : 7385691*108139185 ≤ 7385691*M := Nat.mul_le_mul_left _ M4
    have k2 : 34725330669643 ≤ s := by omega
    have k3 : 8053425 * 108139185 * 34725330669643 ≤ 8053425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 10980 M := by
    have hp' : p ≤ 10980 := by omega
    have hq' : q ≤ 10980 := by omega
    have hr' : r ≤ 10980 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 107) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8053425 * M) s := by
    change Nat.Coprime (3^4*5^2*41*97 * (5^a'*41^b'*97^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 97 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8053425 * M) := (show Odd 8053425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8053425*M*s^h)+E = sig (8053425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 8053425*M*s^h
          = 81*5^(2+a')*41^(1+b')*97^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 8053425) (K := 672) (L := 23) (S := 7385691) (W := 10980)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(97,1,false)] 99 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*97^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B97


namespace B101

private def start : Finset ℕ := {909,675,615,505,405,369,303,225,205,135,123,101,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 101^(≥1)] + 5 free primes ≥ 103 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,101,123,135,205,225,303,369,405,505,615,675,909,1025,1107,1515,1845,2025,2525,2727,3075,3321,4141,4545,5535,7575,8181,9225,12423,13635,16605,20705,22725,27675,37269,40905,62115,68175,83025,103525,111807,186345,204525,310575,335421,559035,931725,1677105,2795175]

private lemma certB : testChain 8385525 756 23 7683759 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 8385525 = 16069284 := by
  change sig (81*25*41*101) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 101)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 101)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*101*103^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*101*103^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*103^5) 101 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 103) 40 (101^1) (geo 101 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 103 R)
    (top : 81*5^(2+x)*41^(1+y)*101^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*101^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*101^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*101^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 103 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 103 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (101^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*101^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 101 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*101^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 101 (by norm_num) (by norm_num)))
  have Rge : 103^(4+1) ≤ R := rest_ge 4 103 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 101 ≤ 101^(1+z) := Nat.le_self_pow (by omega) 101
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*101*103^5*5^(2+x) = 81*5^(2+x)*41*101*103^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*101^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*101*103^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*101*103^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*101^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*101^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*103^5*101^(1+z)
        = 81*5^(2+x)*41^(1+y)*101^(1+z)*103^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*101^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 62115 ∣ 81*5^(2+x)*41^(1+y)*101^(1+z) := by
    rw [show (62115:ℕ) = 3*5*41*101 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 101 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 101 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*101^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 62115) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 103 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 62115) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 103 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*101^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 101^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*101^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 8385525 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8385525 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 10151 := by
    by_contra hc
    push Not at hc
    have k1 : 103*105*107*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 8385525*(103*105*107*t)*t ≤ 8385525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 8385525*(103*105*107*10152)*10152 ≤ 8385525*(103*105*107*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 126135345 ≤ M := by
    have : 103*105*107*109 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7683759*M := by
    by_contra hc
    push Not at hc
    have k1 : 7683759*126135345 ≤ 7683759*M := Nat.mul_le_mul_left _ M4
    have k2 : 42138851841817 ≤ s := by omega
    have k3 : 8385525 * 126135345 * 42138851841817 ≤ 8385525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 10151 M := by
    have hp' : p ≤ 10151 := by omega
    have hq' : q ≤ 10151 := by omega
    have hr' : r ≤ 10151 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 111) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8385525 * M) s := by
    change Nat.Coprime (3^4*5^2*41*101 * (5^a'*41^b'*101^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 101 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8385525 * M) := (show Odd 8385525 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8385525*M*s^h)+E = sig (8385525*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 8385525*M*s^h
          = 81*5^(2+a')*41^(1+b')*101^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 8385525) (K := 756) (L := 23) (S := 7683759) (W := 10151)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(101,1,false)] 103 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*101^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B101


namespace B103

private def start : Finset ℕ := {927,675,615,515,405,369,309,225,205,135,123,103,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 103^(≥1)] + 5 free primes ≥ 105 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,103,123,135,205,225,309,369,405,515,615,675,927,1025,1107,1545,1845,2025,2575,2781,3075,3321,4223,4635,5535,7725,8343,9225,12669,13905,16605,21115,23175,27675,38007,41715,63345,69525,83025,105575,114021,190035,208575,316725,342063,570105,950175,1710315,2850525]

private lemma certB : testChain 8551575 801 23 7832793 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 8551575 = 16384368 := by
  change sig (81*25*41*103) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 103)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 103)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*103*105^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*103*105^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*105^5) 103 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 105) 40 (103^1) (geo 103 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 105 R)
    (top : 81*5^(2+x)*41^(1+y)*103^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*103^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*103^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*103^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 105 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 105 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (103^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*103^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 103 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*103^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 103 (by norm_num) (by norm_num)))
  have Rge : 105^(4+1) ≤ R := rest_ge 4 105 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 103 ≤ 103^(1+z) := Nat.le_self_pow (by omega) 103
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*103*105^5*5^(2+x) = 81*5^(2+x)*41*103*105^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*103^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*103*105^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*103*105^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*103^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*103^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*105^5*103^(1+z)
        = 81*5^(2+x)*41^(1+y)*103^(1+z)*105^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*103^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 63345 ∣ 81*5^(2+x)*41^(1+y)*103^(1+z) := by
    rw [show (63345:ℕ) = 3*5*41*103 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 103 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 103 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*103^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 63345) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 105 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 63345) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 105 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*103^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 103^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*103^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 8551575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8551575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 9771 := by
    by_contra hc
    push Not at hc
    have k1 : 105*107*109*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 8551575*(105*107*109*t)*t ≤ 8551575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 8551575*(105*107*109*9772)*9772 ≤ 8551575*(105*107*109*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 135932265 ≤ M := by
    have : 105*107*109*111 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7832793*M := by
    by_contra hc
    push Not at hc
    have k1 : 7832793*135932265 ≤ 7832793*M := Nat.mul_le_mul_left _ M4
    have k2 : 46292577989830 ≤ s := by omega
    have k3 : 8551575 * 135932265 * 46292577989830 ≤ 8551575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 9771 M := by
    have hp' : p ≤ 9771 := by omega
    have hq' : q ≤ 9771 := by omega
    have hr' : r ≤ 9771 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 113) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8551575 * M) s := by
    change Nat.Coprime (3^4*5^2*41*103 * (5^a'*41^b'*103^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 103 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8551575 * M) := (show Odd 8551575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8551575*M*s^h)+E = sig (8551575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 8551575*M*s^h
          = 81*5^(2+a')*41^(1+b')*103^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 8551575) (K := 801) (L := 23) (S := 7832793) (W := 9771)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(103,1,false)] 105 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*103^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B103


namespace B107

private def start : Finset ℕ := {963,675,615,535,405,369,321,225,205,135,123,107,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 107^(≥1)] + 5 free primes ≥ 109 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,107,123,135,205,225,321,369,405,535,615,675,963,1025,1107,1605,1845,2025,2675,2889,3075,3321,4387,4815,5535,8025,8667,9225,13161,14445,16605,21935,24075,27675,39483,43335,65805,72225,83025,109675,118449,197415,216675,329025,355347,592245,987075,1776735,2961225]

private lemma certB : testChain 8883675 896 23 8130861 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 8883675 = 17014536 := by
  change sig (81*25*41*107) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 107)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 107)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*107*109^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*107*109^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*109^5) 107 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 109) 40 (107^1) (geo 107 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 109 R)
    (top : 81*5^(2+x)*41^(1+y)*107^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*107^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*107^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*107^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 109 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 109 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (107^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*107^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 107 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*107^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 107 (by norm_num) (by norm_num)))
  have Rge : 109^(4+1) ≤ R := rest_ge 4 109 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 107 ≤ 107^(1+z) := Nat.le_self_pow (by omega) 107
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*107*109^5*5^(2+x) = 81*5^(2+x)*41*107*109^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*107^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*107*109^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*107*109^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*107^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*107^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*109^5*107^(1+z)
        = 81*5^(2+x)*41^(1+y)*107^(1+z)*109^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*107^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 65805 ∣ 81*5^(2+x)*41^(1+y)*107^(1+z) := by
    rw [show (65805:ℕ) = 3*5*41*107 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 107 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 107 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*107^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 65805) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 109 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 65805) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 109 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*107^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 107^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*107^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 8883675 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8883675 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 9073 := by
    by_contra hc
    push Not at hc
    have k1 : 109*111*113*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 8883675*(109*111*113*t)*t ≤ 8883675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 8883675*(109*111*113*9074)*9074 ≤ 8883675*(109*111*113*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 157226505 ≤ M := by
    have : 109*111*113*115 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8130861*M := by
    by_contra hc
    push Not at hc
    have k1 : 8130861*157226505 ≤ 8130861*M := Nat.mul_le_mul_left _ M4
    have k2 : 55582037290033 ≤ s := by omega
    have k3 : 8883675 * 157226505 * 55582037290033 ≤ 8883675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 9073 M := by
    have hp' : p ≤ 9073 := by omega
    have hq' : q ≤ 9073 := by omega
    have hr' : r ≤ 9073 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 117) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8883675 * M) s := by
    change Nat.Coprime (3^4*5^2*41*107 * (5^a'*41^b'*107^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 107 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8883675 * M) := (show Odd 8883675 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8883675*M*s^h)+E = sig (8883675*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 8883675*M*s^h
          = 81*5^(2+a')*41^(1+b')*107^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 8883675) (K := 896) (L := 23) (S := 8130861) (W := 9073)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(107,1,false)] 109 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*107^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B107


namespace B109

private def start : Finset ℕ := {981,675,615,545,405,369,327,225,205,135,123,109,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 109^(≥1)] + 5 free primes ≥ 111 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,109,123,135,205,225,327,369,405,545,615,675,981,1025,1107,1635,1845,2025,2725,2943,3075,3321,4469,4905,5535,8175,8829,9225,13407,14715,16605,22345,24525,27675,40221,44145,67035,73575,83025,111725,120663,201105,220725,335175,361989,603315,1005525,1809945,3016575]

private lemma certB : testChain 9049725 946 23 8279895 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 9049725 = 17329620 := by
  change sig (81*25*41*109) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 109)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 109)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*109*111^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*109*111^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*111^5) 109 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 111) 40 (109^1) (geo 109 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 111 R)
    (top : 81*5^(2+x)*41^(1+y)*109^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*109^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*109^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*109^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 111 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 111 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (109^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*109^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 109 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*109^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 109 (by norm_num) (by norm_num)))
  have Rge : 111^(4+1) ≤ R := rest_ge 4 111 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 109 ≤ 109^(1+z) := Nat.le_self_pow (by omega) 109
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*109*111^5*5^(2+x) = 81*5^(2+x)*41*109*111^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*109^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*109*111^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*109*111^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*109^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*109^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*111^5*109^(1+z)
        = 81*5^(2+x)*41^(1+y)*109^(1+z)*111^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*109^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 67035 ∣ 81*5^(2+x)*41^(1+y)*109^(1+z) := by
    rw [show (67035:ℕ) = 3*5*41*109 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 109 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 109 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*109^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 67035) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 111 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 67035) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 111 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*109^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 109^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*109^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 9049725 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 9049725 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 8752 := by
    by_contra hc
    push Not at hc
    have k1 : 111*113*115*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 9049725*(111*113*115*t)*t ≤ 9049725 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 9049725*(111*113*115*8753)*8753 ≤ 9049725*(111*113*115*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 168766065 ≤ M := by
    have : 111*113*115*117 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8279895*M := by
    by_contra hc
    push Not at hc
    have k1 : 8279895*168766065 ≤ 8279895*M := Nat.mul_le_mul_left _ M4
    have k2 : 60755012946223 ≤ s := by omega
    have k3 : 9049725 * 168766065 * 60755012946223 ≤ 9049725 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 8752 M := by
    have hp' : p ≤ 8752 := by omega
    have hq' : q ≤ 8752 := by omega
    have hr' : r ≤ 8752 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 119) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (9049725 * M) s := by
    change Nat.Coprime (3^4*5^2*41*109 * (5^a'*41^b'*109^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 109 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (9049725 * M) := (show Odd 9049725 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(9049725*M*s^h)+E = sig (9049725*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 9049725*M*s^h
          = 81*5^(2+a')*41^(1+b')*109^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 9049725) (K := 946) (L := 23) (S := 8279895) (W := 8752)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(109,1,false)] 111 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*109^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B109


namespace B113

private def start : Finset ℕ := {675,615,565,405,369,339,225,205,135,123,113,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 113^(≥1)] + 5 free primes ≥ 115 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,113,123,135,205,225,339,369,405,565,615,675,1017,1025,1107,1695,1845,2025,2825,3051,3075,3321,4633,5085,5535,8475,9153,9225,13899,15255,16605,23165,25425,27675,41697,45765,69495,76275,83025,115825,125091,208485,228825,347475,375273,625455,1042425,1876365,3127275]

private lemma certB : testChain 9381825 1051 23 8577963 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 9381825 = 17959788 := by
  change sig (81*25*41*113) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 113)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 113)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*113*115^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*113*115^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*115^5) 113 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 115) 40 (113^1) (geo 113 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 115 R)
    (top : 81*5^(2+x)*41^(1+y)*113^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*113^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*113^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*113^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 115 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 115 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (113^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*113^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 113 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*113^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 113 (by norm_num) (by norm_num)))
  have Rge : 115^(4+1) ≤ R := rest_ge 4 115 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 113 ≤ 113^(1+z) := Nat.le_self_pow (by omega) 113
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*113*115^5*5^(2+x) = 81*5^(2+x)*41*113*115^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*113^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*113*115^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*113*115^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*113^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*113^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*115^5*113^(1+z)
        = 81*5^(2+x)*41^(1+y)*113^(1+z)*115^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*113^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 69495 ∣ 81*5^(2+x)*41^(1+y)*113^(1+z) := by
    rw [show (69495:ℕ) = 3*5*41*113 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 113 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 113 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*113^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 69495) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 115 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 69495) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 115 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*113^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 113^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*113^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 9381825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 9381825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 8159 := by
    by_contra hc
    push Not at hc
    have k1 : 115*117*119*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 9381825*(115*117*119*t)*t ≤ 9381825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 9381825*(115*117*119*8160)*8160 ≤ 9381825*(115*117*119*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 193738545 ≤ M := by
    have : 115*117*119*121 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8577963*M := by
    by_contra hc
    push Not at hc
    have k1 : 8577963*193738545 ≤ 8577963*M := Nat.mul_le_mul_left _ M4
    have k2 : 72255742203643 ≤ s := by omega
    have k3 : 9381825 * 193738545 * 72255742203643 ≤ 9381825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 8159 M := by
    have hp' : p ≤ 8159 := by omega
    have hq' : q ≤ 8159 := by omega
    have hr' : r ≤ 8159 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 123) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (9381825 * M) s := by
    change Nat.Coprime (3^4*5^2*41*113 * (5^a'*41^b'*113^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 113 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (9381825 * M) := (show Odd 9381825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(9381825*M*s^h)+E = sig (9381825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 9381825*M*s^h
          = 81*5^(2+a')*41^(1+b')*113^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 9381825) (K := 1051) (L := 23) (S := 8577963) (W := 8159)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(113,1,false)] 115 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*113^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B113


namespace B127

private def start : Finset ℕ := {675,635,615,405,381,369,225,205,135,127,123,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 127^(≥1)] + 5 free primes ≥ 129 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,123,127,135,205,225,369,381,405,615,635,675,1025,1107,1143,1845,1905,2025,3075,3175,3321,3429,5207,5535,5715,9225,9525,10287,15621,16605,17145,26035,27675,28575,46863,51435,78105,83025,85725,130175,140589,234315,257175,390525,421767,702945,1171575,2108835,3514725]

private lemma certB : testChain 10544175 1481 23 9621201 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 10544175 = 20165376 := by
  change sig (81*25*41*127) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 127)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 127)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*127*129^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*127*129^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*129^5) 127 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 129) 40 (127^1) (geo 127 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 129 R)
    (top : 81*5^(2+x)*41^(1+y)*127^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*127^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*127^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*127^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 129 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 129 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (127^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*127^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 127 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*127^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 127 (by norm_num) (by norm_num)))
  have Rge : 129^(4+1) ≤ R := rest_ge 4 129 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 127 ≤ 127^(1+z) := Nat.le_self_pow (by omega) 127
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*127*129^5*5^(2+x) = 81*5^(2+x)*41*127*129^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*127^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*127*129^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*127*129^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*127^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*127^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*129^5*127^(1+z)
        = 81*5^(2+x)*41^(1+y)*127^(1+z)*129^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*127^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 78105 ∣ 81*5^(2+x)*41^(1+y)*127^(1+z) := by
    rw [show (78105:ℕ) = 3*5*41*127 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 127 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 127 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*127^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 78105) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 129 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 78105) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 129 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*127^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 127^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*127^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 10544175 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 10544175 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 6495 := by
    by_contra hc
    push Not at hc
    have k1 : 129*131*133*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 10544175*(129*131*133*t)*t ≤ 10544175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 10544175*(129*131*133*6496)*6496 ≤ 10544175*(129*131*133*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 303421545 ≤ M := by
    have : 129*131*133*135 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 9621201*M := by
    by_contra hc
    push Not at hc
    have k1 : 9621201*303421545 ≤ 9621201*M := Nat.mul_le_mul_left _ M4
    have k2 : 126925203138065 ≤ s := by omega
    have k3 : 10544175 * 303421545 * 126925203138065 ≤ 10544175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 6495 M := by
    have hp' : p ≤ 6495 := by omega
    have hq' : q ≤ 6495 := by omega
    have hr' : r ≤ 6495 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 137) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (10544175 * M) s := by
    change Nat.Coprime (3^4*5^2*41*127 * (5^a'*41^b'*127^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 127 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (10544175 * M) := (show Odd 10544175 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(10544175*M*s^h)+E = sig (10544175*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 10544175*M*s^h
          = 81*5^(2+a')*41^(1+b')*127^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 10544175) (K := 1481) (L := 23) (S := 9621201) (W := 6495)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(127,1,false)] 129 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*127^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B127


namespace B131

private def start : Finset ℕ := {675,655,615,405,393,369,225,205,135,131,123,81,75,45,41,27,25,15,9,5,3,1}
private lemma base_band : band ({45,41,27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 171 at hi
  have u : i ≤ 148 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{1,5,9,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,41,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,41,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,45},by decide,by decide⟩

private lemma initial : band start 23 := by
  unfold start
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  apply add_band (by decide) ?_ (by decide)
  exact base_band

/-! ## box [3^4, 5^(≥2), 41^(≥1), 131^(≥1)] + 5 free primes ≥ 133 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private def chainB : List ℕ := [1,3,5,9,15,25,27,41,45,75,81,123,131,135,205,225,369,393,405,615,655,675,1025,1107,1179,1845,1965,2025,3075,3275,3321,3537,5371,5535,5895,9225,9825,10611,16113,16605,17685,26855,27675,29475,48339,53055,80565,83025,88425,134275,145017,241695,265275,402825,435051,725085,1208475,2175255,3625425]

private lemma certB : testChain 10876275 1622 23 9919269 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 10876275 = 20795544 := by
  change sig (81*25*41*131) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 131)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 131)]

private def tupc : Bool :=
  eLoop (10^21) (81*41*131*133^5) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*131*133^5) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*133^5) 131 F2 S2 (fun F3 S3 =>
        !okm S3 || srch (10^21) 4 F3 S3 133) 40 (131^1) (geo 131 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {E x y z R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 4 133 R)
    (top : 81*5^(2+x)*41^(1+y)*131^(1+z) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*131^(1+z) * R)
      = 2*(81*5^(2+x)*41^(1+y)*131^(1+z) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*131^(1+z) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 133 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 133 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c41 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c59 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (131^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*131^(1+z))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 131 (1+z) := by
    rw [sig_mul c59, sig_mul c41, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*131^(1+z)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 131 (by norm_num) (by norm_num)))
  have Rge : 133^(4+1) ≤ R := rest_ge 4 133 R hR
  have p41 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p59 : 131 ≤ 131^(1+z) := Nat.le_self_pow (by omega) 131
  have t0 := tupc_ok
  unfold tupc at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)) p41) p59) Rge
    calc 81*41*131*133^5*5^(2+x) = 81*5^(2+x)*41*131*133^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*131^(1+z)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p59) Rge
    calc 81*5^(2+x)*131*133^5*41^(1+y) = 81*5^(2+x)*41^(1+y)*131*133^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*131^(1+z)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*131^(1+z)) Rge
    calc 81*5^(2+x)*41^(1+y)*133^5*131^(1+z)
        = 81*5^(2+x)*41^(1+y)*131^(1+z)*133^(4+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*131^(1+z)*R := this
      _ < 10^21 := top)
  have dK : 80565 ∣ 81*5^(2+x)*41^(1+y)*131^(1+z) := by
    rw [show (80565:ℕ) = 3*5*41*131 by norm_num]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 131 (by omega))
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 131 (1+z)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*131^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left (dvd_trans (by norm_num : (615:ℕ) ∣ 80565) dK) _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact srch_good hE 4 _ 133 R t3 (by norm_num) (by positivity) (dvd_trans (by norm_num : (615:ℕ) ∣ 80565) dK) cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH (a b c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 133 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*41^b*131^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h59 : 1 ≤ 131^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*131^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 10876275 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h5 h41) h59) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 10876275 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 6113 := by
    by_contra hc
    push Not at hc
    have k1 : 133*135*137*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 10876275*(133*135*137*t)*t ≤ 10876275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 10876275*(133*135*137*6114)*6114 ≤ 10876275*(133*135*137*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 341917065 ≤ M := by
    have : 133*135*137*139 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 9919269*M := by
    by_contra hc
    push Not at hc
    have k1 : 9919269*341917065 ≤ 9919269*M := Nat.mul_le_mul_left _ M4
    have k2 : 147459449714149 ≤ s := by omega
    have k3 : 10876275 * 341917065 * 147459449714149 ≤ 10876275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 6113 M := by
    have hp' : p ≤ 6113 := by omega
    have hq' : q ≤ 6113 := by omega
    have hr' : r ≤ 6113 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 141) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (10876275 * M) s := by
    change Nat.Coprime (3^4*5^2*41*131 * (5^a'*41^b'*131^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 131 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (10876275 * M) := (show Odd 10876275 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(10876275*M*s^h)+E = sig (10876275*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 10876275*M*s^h
          = 81*5^(2+a')*41^(1+b')*131^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
          (rest_zero Sp hs hh)))))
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
    · exact ⟨{1,3,5}, by decide, by decide⟩
    · exact ⟨{1,9}, by decide, by decide⟩
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{1,3,9}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{1,5,9}, by decide, by decide⟩
    · exact ⟨{1,15}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,5,9}, by decide, by decide⟩
    · exact ⟨{1,3,15}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{1,5,15}, by decide, by decide⟩
    · exact (ex (by omega)).elim
  exact concludeTop (B := 10876275) (K := 1622) (L := 23) (S := 9919269) (W := 6113)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(131,1,false)] 133 5 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*131^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e1 e2 e3 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he2 he3
    ha hb hc hd hk top hw hdd


end B131


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro _hyp
  intro xs ys h hpw
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain rfl := List.forall₂_nil_left_iff.mp hs3
  obtain ⟨⟨x,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,a⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,b⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨r,g⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨t,m⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx,x2,XP,oX,hc,hp,p2',P,oP,ha,hq,q2,Q,oQ,hb,hr,r2,R,oR,hg,hs,s2,S,oS,hk,ht6,t2,T,oT,hm,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*41^e2*x^c*p^a*q^b*r^g*s^k*t^m := by simp [n]; ring
  rw [en] at top hw hdd
  by_cases hbig : 137 ≤ x
  · exact tail e1 e2 c a b g k m x p q r s t XP P Q R S T hbig hp hq hr hs ht6 hc ha hb hg hk hm hw
  by_cases e67 : x = 67
  · subst e67
    exact B67.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e71 : x = 71
  · subst e71
    exact B71.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e73 : x = 73
  · subst e73
    exact B73.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e79 : x = 79
  · subst e79
    exact B79.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e83 : x = 83
  · subst e83
    exact B83.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e89 : x = 89
  · subst e89
    exact B89.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e97 : x = 97
  · subst e97
    exact B97.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e101 : x = 101
  · subst e101
    exact B101.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e103 : x = 103
  · subst e103
    exact B103.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e107 : x = 107
  · subst e107
    exact B107.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e109 : x = 109
  · subst e109
    exact B109.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e113 : x = 113
  · subst e113
    exact B113.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e127 : x = 127
  · subst e127
    exact B127.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  by_cases e131 : x = 131
  · subst e131
    exact B131.boxH e1 e2 c a b g k m p q r s t P Q R S T oP oQ oR oS oT hp hq hr hs ht6 he1 he2 hc ha hb hg hk hm top hw hdd
  exfalso
  have u1 : x < 137 := by omega
  interval_cases x <;> first | omega | (norm_num at XP)
