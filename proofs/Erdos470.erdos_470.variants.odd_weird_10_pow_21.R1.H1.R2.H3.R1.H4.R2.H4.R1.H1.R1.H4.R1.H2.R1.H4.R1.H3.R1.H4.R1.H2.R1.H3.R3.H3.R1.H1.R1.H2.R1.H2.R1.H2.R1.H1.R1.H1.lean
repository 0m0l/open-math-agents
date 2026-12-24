import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1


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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 51 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 52*L ≤ 50*S)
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
        have m_le : B*M + 52*L ≤ 50*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (52*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 52*L)*M = B*M + 52*L*M := by ring
          have : 50*S*M = 50*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 51*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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



private def start : Finset ℕ := {3321,3075,2997,2775,2025,1845,1665,1517,1107,1025,999,925,675,615,555,405,369,333,225,205,185,135,123,111,81,75,45,41,37,27,25,15,9,5,3,1}
private lemma base_band : band ({27,25,15,9,5,3,1} : Finset ℕ) 23 := by
  intro i lo hi
  change i+23 ≤ 85 at hi
  have u : i ≤ 62 := by omega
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
  apply add_band (by decide) ?_ (by decide)
  exact base_band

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

/-! ## congruence filter: 3, 5, 37, 41 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 37 != 0 && x % 41 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 22755 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 45 are coprime to the product of the odd primes 5..43 -/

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
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 7 && chkE Bd c sc p0 11 && chkE Bd c sc p0 22)

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 45 ≤ p0 → 0 < c → 22755 ∣ c → Nat.Coprime c R →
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
    (hp0 : 45 ≤ p0) (cpos : 0 < c) (dc : 22755 ∣ c) (cop : Nat.Coprime c R)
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
  · have st1 : 45 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 45 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## boxes [3^4, 5^(≥2), 37^(≥1), 41^(≥1), X^(≥1)] + 4 free primes ≥ P0 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide


/-! ### box 43: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 43^(≥1)] + 4 free primes ≥ 45 -/

private def chainB43 : List ℕ := [1,3,5,9,15,25,27,37,41,43,45,75,81,111,123,129,135,185,205,215,225,333,369,387,405,555,615,645,675,925,999,1025,1075,1107,1161,1517,1591,1665,1763,1845,1935,2025,2775,2997,3075,3225,3321,3483,4551,4773,4995,5289,5535,5805,7585,7955,8325,8815,9225,9675,13653,14319,14985,15867,16605,17415,22755,23865,24975,26445,27675,29025,37925,39775,40959,42957,44075,47601,65231,68265,71595,74925,79335,83025,87075,113775,119325,122877,128871,132225,142803,195693,204795,214785,238005,326155,341325,357975,396675,587079,614385,644355,714015,978465,1023975,1073925,1190025,1630775,1761237,2935395,3071925,3221775,3570075,4892325,5283711,8806185,14676975,26418555,44030925]

private lemma certB43 : testChain 132092775 2194 23 131317449 0 0 chainB43 = true := by decide +kernel

private lemma sigB43 : sig 132092775 = 263410224 := by
  change sig (81*25*37*41*43) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 43)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 43)]

private def tupc43 : Bool :=
  eLoop (10^21) (81*37*41*43*45^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*43*45^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*43*45^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*45^4) 43 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 45) 40 (43^1) (geo 43 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc43_ok : tupc43 = true := by decide +kernel

private lemma excl43 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 45 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 45 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 45 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (43^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 43 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 43 (by norm_num) (by norm_num)))
  have Rge : 45^(3+1) ≤ R := rest_ge 3 45 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 43 ≤ 43^(1+w) := Nat.le_self_pow (by omega) 43
  have t0 := tupc43_ok
  unfold tupc43 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*43*45^4*5^(2+x) = 81*5^(2+x)*37*41*43*45^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*43*45^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*43*45^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*43*45^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*43*45^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*45^4*43^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*45^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 43 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*43^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 45 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH43 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 45 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*43^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 43^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*43^d'*p^e*q^f*r^g with hM
  have en : n = 132092775 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 132092775 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 59828 := by
    by_contra hc
    push Not at hc
    have k1 : 45*47*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 132092775*(45*47*r)*r ≤ 132092775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 132092775*(45*47*59829)*59829 ≤ 132092775*(45*47*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 103635 ≤ M := by
    have : 45*47*49 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 131317449*M := by
    by_contra hc
    push Not at hc
    have k1 : 131317449*103635 ≤ 131317449*M := Nat.mul_le_mul_left _ M3
    have k2 : 591699296829 ≤ s := by omega
    have k3 : 132092775 * 103635 * 591699296829 ≤ 132092775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 59828 M := by
    have hp' : p ≤ 59828 := by omega
    have hq' : q ≤ 59828 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 51) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (132092775 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*43 * (5^a'*37^b'*41^c'*43^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 43 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (132092775 * M) := (show Odd 132092775 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(132092775*M*s^h)+E = sig (132092775*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 132092775*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*43^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl43 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 132092775) (K := 2194) (L := 23) (S := 131317449) (W := 59828)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB43])
    (by norm_num) (by norm_num) big chainB43 certB43 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH43 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(43,1,false)] 45 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*43^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH43 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 59: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 59^(≥1)] + 4 free primes ≥ 61 -/

private def chainB59 : List ℕ := [1,3,5,9,15,25,27,37,41,45,59,75,81,111,123,135,177,185,205,225,295,333,369,405,531,555,615,675,885,925,999,1025,1107,1475,1517,1593,1665,1845,2025,2183,2419,2655,2775,2997,3075,3321,4425,4551,4779,4995,5535,6549,7257,7585,7965,8325,9225,10915,12095,13275,13653,14985,16605,19647,21771,22755,23895,24975,27675,32745,36285,37925,39825,40959,54575,58941,60475,65313,68265,74925,83025,89503,98235,108855,113775,119475,122877,163725,176823,181425,195939,204795,268509,294705,326565,341325,447515,491175,544275,614385,805527,884115,979695,1023975,1342545,1473525,1632825,2237575,2416581,3071925,4027635,4420575,4898475,6712725,7249743,12082905,20138175,36248715,60414525]

private lemma certB59 : testChain 181243575 4696 23 177952185 0 0 chainB59 = true := by decide +kernel

private lemma sigB59 : sig 181243575 = 359195760 := by
  change sig (81*25*37*41*59) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 59)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 59)]

private def tupc59 : Bool :=
  eLoop (10^21) (81*37*41*59*61^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*59*61^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59*61^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*61^4) 59 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 61) 40 (59^1) (geo 59 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc59_ok : tupc59 = true := by decide +kernel

private lemma excl59 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 61 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 61 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 61 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (59^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 59 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 59 (by norm_num) (by norm_num)))
  have Rge : 61^(3+1) ≤ R := rest_ge 3 61 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 59 ≤ 59^(1+w) := Nat.le_self_pow (by omega) 59
  have t0 := tupc59_ok
  unfold tupc59 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*59*61^4*5^(2+x) = 81*5^(2+x)*37*41*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*59*61^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*59*61^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*61^4*59^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 59 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*59^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 61 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH59 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*59^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 59^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*59^d'*p^e*q^f*r^g with hM
  have en : n = 181243575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 181243575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 37890 := by
    by_contra hc
    push Not at hc
    have k1 : 61*63*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 181243575*(61*63*r)*r ≤ 181243575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 181243575*(61*63*37891)*37891 ≤ 181243575*(61*63*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 249795 ≤ M := by
    have : 61*63*65 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 177952185*M := by
    by_contra hc
    push Not at hc
    have k1 : 177952185*249795 ≤ 177952185*M := Nat.mul_le_mul_left _ M3
    have k2 : 1932676784870 ≤ s := by omega
    have k3 : 181243575 * 249795 * 1932676784870 ≤ 181243575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 37890 M := by
    have hp' : p ≤ 37890 := by omega
    have hq' : q ≤ 37890 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 67) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (181243575 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*59 * (5^a'*37^b'*41^c'*59^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 59 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (181243575 * M) := (show Odd 181243575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(181243575*M*s^h)+E = sig (181243575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 181243575*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*59^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl59 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 181243575) (K := 4696) (L := 23) (S := 177952185) (W := 37890)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB59])
    (by norm_num) (by norm_num) big chainB59 certB59 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH59 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(59,1,false)] 61 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*59^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH59 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 71: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 71^(≥1)] + 4 free primes ≥ 73 -/

private def chainB71 : List ℕ := [1,3,5,9,15,25,27,37,41,45,71,75,81,111,123,135,185,205,213,225,333,355,369,405,555,615,639,675,925,999,1025,1065,1107,1517,1665,1775,1845,1917,2025,2627,2775,2911,2997,3075,3195,3321,4551,4995,5325,5535,5751,7585,7881,8325,8733,9225,9585,13135,13653,14555,14985,15975,16605,22755,23643,24975,26199,27675,28755,37925,39405,40959,43665,47925,65675,68265,70929,72775,74925,78597,83025,107707,113775,118215,122877,130995,143775,197025,204795,212787,218325,235791,323121,341325,354645,392985,538535,591075,614385,654975,969363,1023975,1063935,1178955,1615605,1773225,1964925,2692675,2908089,3071925,4846815,5319675,5894775,8078025,8724267,14540445,24234075,43621335,72702225]

private lemma certB71 : testChain 218106675 7358 23 212928237 0 0 chainB71 = true := by decide +kernel

private lemma sigB71 : sig 218106675 = 431034912 := by
  change sig (81*25*37*41*71) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 71)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 71)]

private def tupc71 : Bool :=
  eLoop (10^21) (81*37*41*71*73^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*71*73^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71*73^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*73^4) 71 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 73) 40 (71^1) (geo 71 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc71_ok : tupc71 = true := by decide +kernel

private lemma excl71 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 73 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 73 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 73 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (71^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 71 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 71 (by norm_num) (by norm_num)))
  have Rge : 73^(3+1) ≤ R := rest_ge 3 73 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 71 ≤ 71^(1+w) := Nat.le_self_pow (by omega) 71
  have t0 := tupc71_ok
  unfold tupc71 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*71*73^4*5^(2+x) = 81*5^(2+x)*37*41*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*71*73^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*71*73^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*73^4*71^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 71 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*71^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 73 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH71 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*71^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 71^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*71^d'*p^e*q^f*r^g with hM
  have en : n = 218106675 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 218106675 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 28938 := by
    by_contra hc
    push Not at hc
    have k1 : 73*75*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 218106675*(73*75*r)*r ≤ 218106675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 218106675*(73*75*28939)*28939 ≤ 218106675*(73*75*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 421575 ≤ M := by
    have : 73*75*77 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 212928237*M := by
    by_contra hc
    push Not at hc
    have k1 : 212928237*421575 ≤ 212928237*M := Nat.mul_le_mul_left _ M3
    have k2 : 3902835717966 ≤ s := by omega
    have k3 : 218106675 * 421575 * 3902835717966 ≤ 218106675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 28938 M := by
    have hp' : p ≤ 28938 := by omega
    have hq' : q ≤ 28938 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 79) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (218106675 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*71 * (5^a'*37^b'*41^c'*71^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 71 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (218106675 * M) := (show Odd 218106675 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(218106675*M*s^h)+E = sig (218106675*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 218106675*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*71^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl71 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 218106675) (K := 7358) (L := 23) (S := 212928237) (W := 28938)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB71])
    (by norm_num) (by norm_num) big chainB71 certB71 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH71 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(71,1,false)] 73 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*71^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH71 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 73: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 73^(≥1)] + 4 free primes ≥ 75 -/

private def chainB73 : List ℕ := [1,3,5,9,15,25,27,37,41,45,73,75,81,111,123,135,185,205,219,225,333,365,369,405,555,615,657,675,925,999,1025,1095,1107,1517,1665,1825,1845,1971,2025,2701,2775,2993,2997,3075,3285,3321,4551,4995,5475,5535,5913,7585,8103,8325,8979,9225,9855,13505,13653,14965,14985,16425,16605,22755,24309,24975,26937,27675,29565,37925,40515,40959,44895,49275,67525,68265,72927,74825,74925,80811,83025,110741,113775,121545,122877,134685,147825,202575,204795,218781,224475,242433,332223,341325,364635,404055,553705,607725,614385,673425,996669,1023975,1093905,1212165,1661115,1823175,2020275,2768525,2990007,3071925,4983345,5469525,6060825,8305575,8970021,14950035,24916725,44850105,74750175]

private lemma certB73 : testChain 224250525 7872 23 218757579 0 0 chainB73 = true := by decide +kernel

private lemma sigB73 : sig 224250525 = 443008104 := by
  change sig (81*25*37*41*73) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 73)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 73)]

private def tupc73 : Bool :=
  eLoop (10^21) (81*37*41*73*75^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*73*75^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*73*75^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*75^4) 73 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 75) 40 (73^1) (geo 73 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc73_ok : tupc73 = true := by decide +kernel

private lemma excl73 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 75 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 75 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 75 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (73^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 73 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 73 (by norm_num) (by norm_num)))
  have Rge : 75^(3+1) ≤ R := rest_ge 3 75 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 73 ≤ 73^(1+w) := Nat.le_self_pow (by omega) 73
  have t0 := tupc73_ok
  unfold tupc73 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*73*75^4*5^(2+x) = 81*5^(2+x)*37*41*73*75^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*73*75^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*73*75^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*73*75^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*73*75^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*75^4*73^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*75^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 73 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*73^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 75 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH73 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*73^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 73^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*73^d'*p^e*q^f*r^g with hM
  have en : n = 224250525 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 224250525 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 27787 := by
    by_contra hc
    push Not at hc
    have k1 : 75*77*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 224250525*(75*77*r)*r ≤ 224250525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 224250525*(75*77*27788)*27788 ≤ 224250525*(75*77*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 456225 ≤ M := by
    have : 75*77*79 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 218757579*M := by
    by_contra hc
    push Not at hc
    have k1 : 218757579*456225 ≤ 218757579*M := Nat.mul_le_mul_left _ M3
    have k2 : 4339246803444 ≤ s := by omega
    have k3 : 224250525 * 456225 * 4339246803444 ≤ 224250525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 27787 M := by
    have hp' : p ≤ 27787 := by omega
    have hq' : q ≤ 27787 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 81) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (224250525 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*73 * (5^a'*37^b'*41^c'*73^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 73 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (224250525 * M) := (show Odd 224250525 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(224250525*M*s^h)+E = sig (224250525*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 224250525*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*73^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl73 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 224250525) (K := 7872) (L := 23) (S := 218757579) (W := 27787)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB73])
    (by norm_num) (by norm_num) big chainB73 certB73 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH73 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(73,1,false)] 75 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*73^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH73 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 79: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 79^(≥1)] + 4 free primes ≥ 81 -/

private def chainB79 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,79,81,111,123,135,185,205,225,237,333,369,395,405,555,615,675,711,925,999,1025,1107,1185,1517,1665,1845,1975,2025,2133,2775,2923,2997,3075,3239,3321,3555,4551,4995,5535,5925,6399,7585,8325,8769,9225,9717,10665,13653,14615,14985,16195,16605,17775,22755,24975,26307,27675,29151,31995,37925,40959,43845,48585,53325,68265,73075,74925,78921,80975,83025,87453,113775,119843,122877,131535,145755,159975,204795,219225,236763,242925,262359,341325,359529,394605,437265,599215,614385,657675,728775,1023975,1078587,1183815,1311795,1797645,1973025,2186325,2996075,3071925,3235761,5392935,5919075,6558975,8988225,9707283,16178805,26964675,48536415,80894025]

private lemma certB79 : testChain 242682075 9542 23 236245605 0 0 chainB79 = true := by decide +kernel

private lemma sigB79 : sig 242682075 = 478927680 := by
  change sig (81*25*37*41*79) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 79)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 79)]

private def tupc79 : Bool :=
  eLoop (10^21) (81*37*41*79*81^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*79*81^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*79*81^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*81^4) 79 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 81) 40 (79^1) (geo 79 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc79_ok : tupc79 = true := by decide +kernel

private lemma excl79 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 81 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 81 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 81 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (79^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 79 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 79 (by norm_num) (by norm_num)))
  have Rge : 81^(3+1) ≤ R := rest_ge 3 81 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 79 ≤ 79^(1+w) := Nat.le_self_pow (by omega) 79
  have t0 := tupc79_ok
  unfold tupc79 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*79*81^4*5^(2+x) = 81*5^(2+x)*37*41*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*79*81^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*79*81^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*81^4*79^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 79 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*79^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 81 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH79 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 81 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*79^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 79^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*79^d'*p^e*q^f*r^g with hM
  have en : n = 242682075 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 242682075 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 24757 := by
    by_contra hc
    push Not at hc
    have k1 : 81*83*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 242682075*(81*83*r)*r ≤ 242682075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 242682075*(81*83*24758)*24758 ≤ 242682075*(81*83*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 571455 ≤ M := by
    have : 81*83*85 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 236245605*M := by
    by_contra hc
    push Not at hc
    have k1 : 236245605*571455 ≤ 236245605*M := Nat.mul_le_mul_left _ M3
    have k2 : 5869727487183 ≤ s := by omega
    have k3 : 242682075 * 571455 * 5869727487183 ≤ 242682075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 24757 M := by
    have hp' : p ≤ 24757 := by omega
    have hq' : q ≤ 24757 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 87) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (242682075 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*79 * (5^a'*37^b'*41^c'*79^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 79 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (242682075 * M) := (show Odd 242682075 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(242682075*M*s^h)+E = sig (242682075*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 242682075*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*79^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl79 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 242682075) (K := 9542) (L := 23) (S := 236245605) (W := 24757)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB79])
    (by norm_num) (by norm_num) big chainB79 certB79 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH79 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(79,1,false)] 81 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*79^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH79 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 89: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 89^(≥1)] + 4 free primes ≥ 91 -/

private def chainB89 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,89,111,123,135,185,205,225,267,333,369,405,445,555,615,675,801,925,999,1025,1107,1335,1517,1665,1845,2025,2225,2403,2775,2997,3075,3293,3321,3649,4005,4551,4995,5535,6675,7209,7585,8325,9225,9879,10947,12015,13653,14985,16465,16605,18245,20025,22755,24975,27675,29637,32841,36045,37925,40959,49395,54735,60075,68265,74925,82325,83025,88911,91225,98523,113775,122877,135013,148185,164205,180225,204795,246975,266733,273675,295569,341325,405039,444555,492615,614385,675065,740925,821025,1023975,1215117,1333665,1477845,2025195,2222775,2463075,3071925,3375325,3645351,6075585,6668325,7389225,10125975,10936053,18226755,30377925,54680265,91133775]

private lemma certB89 : testChain 273401325 12765 23 265392315 0 0 chainB89 = true := by decide +kernel

private lemma sigB89 : sig 273401325 = 538793640 := by
  change sig (81*25*37*41*89) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 89)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 89)]

private def tupc89 : Bool :=
  eLoop (10^21) (81*37*41*89*91^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*89*91^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*89*91^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*91^4) 89 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 91) 40 (89^1) (geo 89 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc89_ok : tupc89 = true := by decide +kernel

private lemma excl89 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 91 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 91 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 91 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (89^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 89 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 89 (by norm_num) (by norm_num)))
  have Rge : 91^(3+1) ≤ R := rest_ge 3 91 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 89 ≤ 89^(1+w) := Nat.le_self_pow (by omega) 89
  have t0 := tupc89_ok
  unfold tupc89 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*89*91^4*5^(2+x) = 81*5^(2+x)*37*41*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*89*91^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*89*91^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*91^4*89^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 89 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*89^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 91 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH89 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 91 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*89^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 89^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*89^d'*p^e*q^f*r^g with hM
  have en : n = 273401325 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 273401325 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 20789 := by
    by_contra hc
    push Not at hc
    have k1 : 91*93*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 273401325*(91*93*r)*r ≤ 273401325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 273401325*(91*93*20790)*20790 ≤ 273401325*(91*93*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 803985 ≤ M := by
    have : 91*93*95 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 265392315*M := by
    by_contra hc
    push Not at hc
    have k1 : 265392315*803985 ≤ 265392315*M := Nat.mul_le_mul_left _ M3
    have k2 : 9277019146749 ≤ s := by omega
    have k3 : 273401325 * 803985 * 9277019146749 ≤ 273401325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 20789 M := by
    have hp' : p ≤ 20789 := by omega
    have hq' : q ≤ 20789 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 97) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (273401325 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*89 * (5^a'*37^b'*41^c'*89^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 89 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (273401325 * M) := (show Odd 273401325 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(273401325*M*s^h)+E = sig (273401325*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 273401325*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*89^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl89 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 273401325) (K := 12765) (L := 23) (S := 265392315) (W := 20789)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB89])
    (by norm_num) (by norm_num) big chainB89 certB89 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH89 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(89,1,false)] 91 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*89^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH89 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 101: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 101^(≥1)] + 4 free primes ≥ 103 -/

private def chainB101 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,101,111,123,135,185,205,225,303,333,369,405,505,555,615,675,909,925,999,1025,1107,1515,1517,1665,1845,2025,2525,2727,2775,2997,3075,3321,3737,4141,4545,4551,4995,5535,7575,7585,8181,8325,9225,11211,12423,13635,13653,14985,16605,18685,20705,22725,22755,24975,27675,33633,37269,37925,40905,40959,56055,62115,68175,68265,74925,83025,93425,100899,103525,111807,113775,122877,153217,168165,186345,204525,204795,280275,302697,310575,335421,341325,459651,504495,559035,614385,766085,840825,931725,1023975,1378953,1513485,1677105,2298255,2522475,2795175,3071925,3830425,4136859,6894765,7567425,8385525,11491275,12410577,20684295,34473825,62052885,103421475]

private lemma certB101 : testChain 310264425 17399 23 300368367 0 0 chainB101 = true := by decide +kernel

private lemma sigB101 : sig 310264425 = 610632792 := by
  change sig (81*25*37*41*101) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 101)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 101)]

private def tupc101 : Bool :=
  eLoop (10^21) (81*37*41*101*103^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*101*103^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*101*103^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*103^4) 101 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 103) 40 (101^1) (geo 101 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc101_ok : tupc101 = true := by decide +kernel

private lemma excl101 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 103 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 103 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 103 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (101^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 101 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 101 (by norm_num) (by norm_num)))
  have Rge : 103^(3+1) ≤ R := rest_ge 3 103 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 101 ≤ 101^(1+w) := Nat.le_self_pow (by omega) 101
  have t0 := tupc101_ok
  unfold tupc101 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*101*103^4*5^(2+x) = 81*5^(2+x)*37*41*101*103^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*101*103^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*101*103^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*101*103^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*101*103^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*103^4*101^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*103^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 101 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*101^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 103 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH101 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 103 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*101^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 101^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*101^d'*p^e*q^f*r^g with hM
  have en : n = 310264425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 310264425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 17263 := by
    by_contra hc
    push Not at hc
    have k1 : 103*105*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 310264425*(103*105*r)*r ≤ 310264425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 310264425*(103*105*17264)*17264 ≤ 310264425*(103*105*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1157205 ≤ M := by
    have : 103*105*107 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 300368367*M := by
    by_contra hc
    push Not at hc
    have k1 : 300368367*1157205 ≤ 300368367*M := Nat.mul_le_mul_left _ M3
    have k2 : 15112512005834 ≤ s := by omega
    have k3 : 310264425 * 1157205 * 15112512005834 ≤ 310264425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 17263 M := by
    have hp' : p ≤ 17263 := by omega
    have hq' : q ≤ 17263 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 109) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (310264425 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*101 * (5^a'*37^b'*41^c'*101^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 101 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (310264425 * M) := (show Odd 310264425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(310264425*M*s^h)+E = sig (310264425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 310264425*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*101^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl101 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 310264425) (K := 17399) (L := 23) (S := 300368367) (W := 17263)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB101])
    (by norm_num) (by norm_num) big chainB101 certB101 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH101 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(101,1,false)] 103 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*101^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH101 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 103: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 103^(≥1)] + 4 free primes ≥ 105 -/

private def chainB103 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,103,111,123,135,185,205,225,309,333,369,405,515,555,615,675,925,927,999,1025,1107,1517,1545,1665,1845,2025,2575,2775,2781,2997,3075,3321,3811,4223,4551,4635,4995,5535,7585,7725,8325,8343,9225,11433,12669,13653,13905,14985,16605,19055,21115,22755,23175,24975,27675,34299,37925,38007,40959,41715,57165,63345,68265,69525,74925,83025,95275,102897,105575,113775,114021,122877,156251,171495,190035,204795,208575,285825,308691,316725,341325,342063,468753,514485,570105,614385,781255,857475,950175,1023975,1406259,1543455,1710315,2343765,2572425,2850525,3071925,3906275,4218777,7031295,7717275,8551575,11718825,12656331,21093885,35156475,63281655,105469425]

private lemma certB103 : testChain 316408275 18256 23 306197709 0 0 chainB103 = true := by decide +kernel

private lemma sigB103 : sig 316408275 = 622605984 := by
  change sig (81*25*37*41*103) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 103)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 103)]

private def tupc103 : Bool :=
  eLoop (10^21) (81*37*41*103*105^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*103*105^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*103*105^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*105^4) 103 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 105) 40 (103^1) (geo 103 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc103_ok : tupc103 = true := by decide +kernel

private lemma excl103 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 105 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 105 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 105 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (103^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 103 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 103 (by norm_num) (by norm_num)))
  have Rge : 105^(3+1) ≤ R := rest_ge 3 105 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 103 ≤ 103^(1+w) := Nat.le_self_pow (by omega) 103
  have t0 := tupc103_ok
  unfold tupc103 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*103*105^4*5^(2+x) = 81*5^(2+x)*37*41*103*105^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*103*105^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*103*105^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*103*105^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*103*105^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*105^4*103^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*105^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 103 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*103^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 105 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH103 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 105 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*103^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 103^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*103^d'*p^e*q^f*r^g with hM
  have en : n = 316408275 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 316408275 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 16772 := by
    by_contra hc
    push Not at hc
    have k1 : 105*107*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 316408275*(105*107*r)*r ≤ 316408275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 316408275*(105*107*16773)*16773 ≤ 316408275*(105*107*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1224615 ≤ M := by
    have : 105*107*109 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 306197709*M := by
    by_contra hc
    push Not at hc
    have k1 : 306197709*1224615 ≤ 306197709*M := Nat.mul_le_mul_left _ M3
    have k2 : 16303230756825 ≤ s := by omega
    have k3 : 316408275 * 1224615 * 16303230756825 ≤ 316408275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 16772 M := by
    have hp' : p ≤ 16772 := by omega
    have hq' : q ≤ 16772 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 111) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (316408275 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*103 * (5^a'*37^b'*41^c'*103^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 103 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (316408275 * M) := (show Odd 316408275 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(316408275*M*s^h)+E = sig (316408275*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 316408275*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*103^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl103 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 316408275) (K := 18256) (L := 23) (S := 306197709) (W := 16772)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB103])
    (by norm_num) (by norm_num) big chainB103 certB103 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH103 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(103,1,false)] 105 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*103^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH103 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 107: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 107^(≥1)] + 4 free primes ≥ 109 -/

private def chainB107 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,107,111,123,135,185,205,225,321,333,369,405,535,555,615,675,925,963,999,1025,1107,1517,1605,1665,1845,2025,2675,2775,2889,2997,3075,3321,3959,4387,4551,4815,4995,5535,7585,8025,8325,8667,9225,11877,13161,13653,14445,14985,16605,19795,21935,22755,24075,24975,27675,35631,37925,39483,40959,43335,59385,65805,68265,72225,74925,83025,98975,106893,109675,113775,118449,122877,162319,178155,197415,204795,216675,296925,320679,329025,341325,355347,486957,534465,592245,614385,811595,890775,987075,1023975,1460871,1603395,1776735,2434785,2672325,2961225,3071925,4057975,4382613,7304355,8016975,8883675,12173925,13147839,21913065,36521775,65739195,109565325]

private lemma certB107 : testChain 328695975 20045 23 317856393 0 0 chainB107 = true := by decide +kernel

private lemma sigB107 : sig 328695975 = 646552368 := by
  change sig (81*25*37*41*107) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 107)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 107)]

private def tupc107 : Bool :=
  eLoop (10^21) (81*37*41*107*109^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*107*109^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*107*109^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*109^4) 107 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 109) 40 (107^1) (geo 107 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc107_ok : tupc107 = true := by decide +kernel

private lemma excl107 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 109 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 109 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 109 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (107^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 107 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 107 (by norm_num) (by norm_num)))
  have Rge : 109^(3+1) ≤ R := rest_ge 3 109 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 107 ≤ 107^(1+w) := Nat.le_self_pow (by omega) 107
  have t0 := tupc107_ok
  unfold tupc107 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*107*109^4*5^(2+x) = 81*5^(2+x)*37*41*107*109^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*107*109^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*107*109^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*107*109^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*107*109^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*109^4*107^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*109^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 107 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*107^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 109 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH107 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 109 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*107^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 107^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*107^d'*p^e*q^f*r^g with hM
  have en : n = 328695975 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 328695975 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 15857 := by
    by_contra hc
    push Not at hc
    have k1 : 109*111*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 328695975*(109*111*r)*r ≤ 328695975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 328695975*(109*111*15858)*15858 ≤ 328695975*(109*111*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1367187 ≤ M := by
    have : 109*111*113 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 317856393*M := by
    by_contra hc
    push Not at hc
    have k1 : 317856393*1367187 ≤ 317856393*M := Nat.mul_le_mul_left _ M3
    have k2 : 18894309929410 ≤ s := by omega
    have k3 : 328695975 * 1367187 * 18894309929410 ≤ 328695975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 15857 M := by
    have hp' : p ≤ 15857 := by omega
    have hq' : q ≤ 15857 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 115) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (328695975 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*107 * (5^a'*37^b'*41^c'*107^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 107 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (328695975 * M) := (show Odd 328695975 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(328695975*M*s^h)+E = sig (328695975*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 328695975*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*107^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl107 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 328695975) (K := 20045) (L := 23) (S := 317856393) (W := 15857)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB107])
    (by norm_num) (by norm_num) big chainB107 certB107 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH107 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(107,1,false)] 109 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*107^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH107 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 109: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 109^(≥1)] + 4 free primes ≥ 111 -/

private def chainB109 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,109,111,123,135,185,205,225,327,333,369,405,545,555,615,675,925,981,999,1025,1107,1517,1635,1665,1845,2025,2725,2775,2943,2997,3075,3321,4033,4469,4551,4905,4995,5535,7585,8175,8325,8829,9225,12099,13407,13653,14715,14985,16605,20165,22345,22755,24525,24975,27675,36297,37925,40221,40959,44145,60495,67035,68265,73575,74925,83025,100825,108891,111725,113775,120663,122877,165353,181485,201105,204795,220725,302475,326673,335175,341325,361989,496059,544455,603315,614385,826765,907425,1005525,1023975,1488177,1633365,1809945,2480295,2722275,3016575,3071925,4133825,4464531,7440885,8166825,9049725,12401475,13393593,22322655,37204425,66967965,111613275]

private lemma certB109 : testChain 334839825 20977 23 323685735 0 0 chainB109 = true := by decide +kernel

private lemma sigB109 : sig 334839825 = 658525560 := by
  change sig (81*25*37*41*109) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 109)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 109)]

private def tupc109 : Bool :=
  eLoop (10^21) (81*37*41*109*111^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*109*111^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*109*111^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*111^4) 109 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 111) 40 (109^1) (geo 109 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc109_ok : tupc109 = true := by decide +kernel

private lemma excl109 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 111 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 111 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 111 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (109^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 109 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 109 (by norm_num) (by norm_num)))
  have Rge : 111^(3+1) ≤ R := rest_ge 3 111 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 109 ≤ 109^(1+w) := Nat.le_self_pow (by omega) 109
  have t0 := tupc109_ok
  unfold tupc109 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*109*111^4*5^(2+x) = 81*5^(2+x)*37*41*109*111^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*109*111^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*109*111^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*109*111^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*109*111^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*111^4*109^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*111^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 109 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*109^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 111 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH109 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 111 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*109^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 109^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*109^d'*p^e*q^f*r^g with hM
  have en : n = 334839825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 334839825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 15430 := by
    by_contra hc
    push Not at hc
    have k1 : 111*113*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 334839825*(111*113*r)*r ≤ 334839825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 334839825*(111*113*15431)*15431 ≤ 334839825*(111*113*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1442445 ≤ M := by
    have : 111*113*115 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 323685735*M := by
    by_contra hc
    push Not at hc
    have k1 : 323685735*1442445 ≤ 323685735*M := Nat.mul_le_mul_left _ M3
    have k2 : 20299950870523 ≤ s := by omega
    have k3 : 334839825 * 1442445 * 20299950870523 ≤ 334839825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 15430 M := by
    have hp' : p ≤ 15430 := by omega
    have hq' : q ≤ 15430 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 117) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (334839825 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*109 * (5^a'*37^b'*41^c'*109^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 109 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (334839825 * M) := (show Odd 334839825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(334839825*M*s^h)+E = sig (334839825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 334839825*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*109^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl109 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 334839825) (K := 20977) (L := 23) (S := 323685735) (W := 15430)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB109])
    (by norm_num) (by norm_num) big chainB109 certB109 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH109 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(109,1,false)] 111 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*109^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH109 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 113: [3^4, 5^(≥2), 37^(≥1), 41^(≥1), 113^(≥1)] + 4 free primes ≥ 115 -/

private def chainB113 : List ℕ := [1,3,5,9,15,25,27,37,41,45,75,81,111,113,123,135,185,205,225,333,339,369,405,555,565,615,675,925,999,1017,1025,1107,1517,1665,1695,1845,2025,2775,2825,2997,3051,3075,3321,4181,4551,4633,4995,5085,5535,7585,8325,8475,9153,9225,12543,13653,13899,14985,15255,16605,20905,22755,23165,24975,25425,27675,37629,37925,40959,41697,45765,62715,68265,69495,74925,76275,83025,104525,112887,113775,115825,122877,125091,171421,188145,204795,208485,228825,313575,338661,341325,347475,375273,514263,564435,614385,625455,857105,940725,1023975,1042425,1542789,1693305,1876365,2571315,2822175,3071925,3127275,4285525,4628367,7713945,8466525,9381825,12856575,13885101,23141835,38569725,69425505,115709175]

private lemma certB113 : testChain 347127525 22918 23 335344419 0 0 chainB113 = true := by decide +kernel

private lemma sigB113 : sig 347127525 = 682471944 := by
  change sig (81*25*37*41*113) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*37*41) 113)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*37) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 37)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 37), sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 113)]

private def tupc113 : Bool :=
  eLoop (10^21) (81*37*41*113*115^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*41*113*115^4) 37 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*113*115^4) 41 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*115^4) 113 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 115) 40 (113^1) (geo 113 1)) 40 (41^1) (geo 41 1))
      40 (37^1) (geo 37 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc113_ok : tupc113 = true := by decide +kernel

private lemma excl113 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 115 R)
    (top : 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w) * R)
      = 2*(81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 115 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 115 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (37^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*37^(1+y)) (41^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)) (113^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w))
      = 121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 113 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 37 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 113 (by norm_num) (by norm_num)))
  have Rge : 115^(3+1) ≤ R := rest_ge 3 115 R hR
  have p37 : 37 ≤ 37^(1+y) := Nat.le_self_pow (by omega) 37
  have p41 : 41 ≤ 41^(1+z) := Nat.le_self_pow (by omega) 41
  have pX : 113 ≤ 113^(1+w) := Nat.le_self_pow (by omega) 113
  have t0 := tupc113_ok
  unfold tupc113 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*37*41*113*115^4*5^(2+x) = 81*5^(2+x)*37*41*113*115^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*41*113*115^4*37^(1+y) = 81*5^(2+x)*37^(1+y)*41*113*115^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)) pX) Rge
    calc 81*5^(2+x)*37^(1+y)*113*115^4*41^(1+z)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*113*115^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)) Rge
    calc 81*5^(2+x)*37^(1+y)*41^(1+z)*115^4*113^(1+w)
        = 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*115^(3+1) := by ring
      _ ≤ 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 22755 ∣ 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w) := by
    rw [show (22755:ℕ) = 3*5*37*41 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 37 (by omega)))
      (dvd_pow_self 41 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 37 (1+y)*geo 41 (1+z)*geo 113 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*37^(1+y)*41^(1+z)*113^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 115 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH113 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 115 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*37^b*41^c*113^d*p^e*q^f*r^g*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨b',rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have h37 : 1 ≤ 37^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 41^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 113^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^b'*41^c'*113^d'*p^e*q^f*r^g with hM
  have en : n = 347127525 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 347127525 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 14632 := by
    by_contra hc
    push Not at hc
    have k1 : 115*117*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 347127525*(115*117*r)*r ≤ 347127525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 347127525*(115*117*14633)*14633 ≤ 347127525*(115*117*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1601145 ≤ M := by
    have : 115*117*119 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 335344419*M := by
    by_contra hc
    push Not at hc
    have k1 : 335344419*1601145 ≤ 335344419*M := Nat.mul_le_mul_left _ M3
    have k2 : 23345001728683 ≤ s := by omega
    have k3 : 347127525 * 1601145 * 23345001728683 ≤ 347127525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 14632 M := by
    have hp' : p ≤ 14632 := by omega
    have hq' : q ≤ 14632 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 121) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (347127525 * M) s := by
    change Nat.Coprime (3^4*5^2*37*41*113 * (5^a'*37^b'*41^c'*113^d'*p^e*q^f*r^g)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
        (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (cps (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)
  have oddM : Odd M := by
    rw [hM]
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 113 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (347127525 * M) := (show Odd 347127525 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(347127525*M*s^h)+E = sig (347127525*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 347127525*M*s^h
          = 81*5^(2+a')*37^(1+b')*41^(1+c')*113^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl113 h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_zero Sp hs hh))))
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
  exact concludeTop (B := 347127525) (K := 22918) (L := 23) (S := 335344419) (W := 14632)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB113])
    (by norm_num) (by norm_num) big chainB113 certB113 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH113 :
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
  closes [(3,4,true),(5,2,false),(37,1,false),(41,1,false),(113,1,false)] 115 4 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  have en : n = 81*5^e1*37^e2*41^e3*113^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH113 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


private lemma noprime (x : ℕ) (h1 : 43 ≤ x) (h2 : x < 115) (hp : x.Prime) (e43 : ¬x = 43) (e47 : ¬x = 47) (e53 : ¬x = 53) (e59 : ¬x = 59) (e61 : ¬x = 61) (e67 : ¬x = 67) (e71 : ¬x = 71) (e73 : ¬x = 73) (e79 : ¬x = 79) (e83 : ¬x = 83) (e89 : ¬x = 89) (e97 : ¬x = 97) (e101 : ¬x = 101) (e103 : ¬x = 103) (e107 : ¬x = 107) (e109 : ¬x = 109) (e113 : ¬x = 113) : False := by
  interval_cases x
  · exact e43 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e47 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e53 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e59 rfl
  · norm_num at hp
  · exact e61 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e67 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e71 rfl
  · norm_num at hp
  · exact e73 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e79 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e83 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e89 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e97 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e101 rfl
  · norm_num at hp
  · exact e103 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e107 rfl
  · norm_num at hp
  · exact e109 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact e113 rfl
  · norm_num at hp


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hyp
  obtain ⟨h47, h53, h61, h67, h83, h97, h115⟩ := hyp
  intro xs ys h hpw
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨x,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,a⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,b⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨r,g⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx,x2,XP,oX,hc,hp,p2',P,oP,ha,hq,q2,Q,oQ,hb,hr,r2,R,oR,hg,hs,s2,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  intro n top hw hdd
  by_cases hbig : 115 ≤ x
  · refine h115 [(3,4),(5,e1),(37,e2),(41,e3)] [(x,c),(p,a),(q,b),(r,g),(s,k)] ⟨hs0, ?_, rfl⟩ hpw top hw hdd
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨hbig, x2, XP, oX, hc, hp, p2', P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, trivial⟩
  have hlt : x < 115 := by omega
  by_cases e43 : x = 43
  · subst e43
    refine caseH43 [(3,4),(5,e1),(37,e2),(41,e3),(43,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e47 : x = 47
  · subst e47
    refine h47 [(3,4),(5,e1),(37,e2),(41,e3),(47,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e53 : x = 53
  · subst e53
    refine h53 [(3,4),(5,e1),(37,e2),(41,e3),(53,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e59 : x = 59
  · subst e59
    refine caseH59 [(3,4),(5,e1),(37,e2),(41,e3),(59,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e61 : x = 61
  · subst e61
    refine h61 [(3,4),(5,e1),(37,e2),(41,e3),(61,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e67 : x = 67
  · subst e67
    refine h67 [(3,4),(5,e1),(37,e2),(41,e3),(67,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e71 : x = 71
  · subst e71
    refine caseH71 [(3,4),(5,e1),(37,e2),(41,e3),(71,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e73 : x = 73
  · subst e73
    refine caseH73 [(3,4),(5,e1),(37,e2),(41,e3),(73,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e79 : x = 79
  · subst e79
    refine caseH79 [(3,4),(5,e1),(37,e2),(41,e3),(79,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e83 : x = 83
  · subst e83
    refine h83 [(3,4),(5,e1),(37,e2),(41,e3),(83,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e89 : x = 89
  · subst e89
    refine caseH89 [(3,4),(5,e1),(37,e2),(41,e3),(89,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e97 : x = 97
  · subst e97
    refine h97 [(3,4),(5,e1),(37,e2),(41,e3),(97,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e101 : x = 101
  · subst e101
    refine caseH101 [(3,4),(5,e1),(37,e2),(41,e3),(101,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e103 : x = 103
  · subst e103
    refine caseH103 [(3,4),(5,e1),(37,e2),(41,e3),(103,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e107 : x = 107
  · subst e107
    refine caseH107 [(3,4),(5,e1),(37,e2),(41,e3),(107,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e109 : x = 109
  · subst e109
    refine caseH109 [(3,4),(5,e1),(37,e2),(41,e3),(109,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e113 : x = 113
  · subst e113
    refine caseH113 [(3,4),(5,e1),(37,e2),(41,e3),(113,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  exact noprime x hx hlt XP e43 e47 e53 e59 e61 e67 e71 e73 e79 e83 e89 e97 e101 e103 e107 e109 e113
