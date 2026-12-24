import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1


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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 103 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 104*L ≤ 102*S)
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
        have m_le : B*M + 104*L ≤ 102*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (104*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 104*L)*M = B*M + 104*L*M := by ring
          have : 102*S*M = 102*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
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



private def start : Finset ℕ := {1,3,5,9,13,15,25,27,39,45,65,75,81}
private lemma initial : band start 23 := by
  intro i lo hi
  change i+23 ≤ 403 at hi
  have u : i ≤ 380 := by omega
  interval_cases i
  · exact ⟨{1,9,13},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{13,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{3,13,15},by decide,by decide⟩
  · exact ⟨{5,27},by decide,by decide⟩
  · exact ⟨{5,13,15},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{9,13,15},by decide,by decide⟩
  · exact ⟨{13,25},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{3,13,25},by decide,by decide⟩
  · exact ⟨{15,27},by decide,by decide⟩
  · exact ⟨{5,13,25},by decide,by decide⟩
  · exact ⟨{5,39},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{9,13,25},by decide,by decide⟩
  · exact ⟨{9,39},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{9,15,27},by decide,by decide⟩
  · exact ⟨{25,27},by decide,by decide⟩
  · exact ⟨{13,15,25},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{13,15,27},by decide,by decide⟩
  · exact ⟨{3,13,15,25},by decide,by decide⟩
  · exact ⟨{5,25,27},by decide,by decide⟩
  · exact ⟨{13,45},by decide,by decide⟩
  · exact ⟨{5,15,39},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{9,25,27},by decide,by decide⟩
  · exact ⟨{9,13,15,25},by decide,by decide⟩
  · exact ⟨{9,15,39},by decide,by decide⟩
  · exact ⟨{25,39},by decide,by decide⟩
  · exact ⟨{65},by decide,by decide⟩
  · exact ⟨{27,39},by decide,by decide⟩
  · exact ⟨{15,25,27},by decide,by decide⟩
  · exact ⟨{3,65},by decide,by decide⟩
  · exact ⟨{5,25,39},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{5,27,39},by decide,by decide⟩
  · exact ⟨{27,45},by decide,by decide⟩
  · exact ⟨{9,25,39},by decide,by decide⟩
  · exact ⟨{9,65},by decide,by decide⟩
  · exact ⟨{75},by decide,by decide⟩
  · exact ⟨{1,75},by decide,by decide⟩
  · exact ⟨{13,25,39},by decide,by decide⟩
  · exact ⟨{13,65},by decide,by decide⟩
  · exact ⟨{15,25,39},by decide,by decide⟩
  · exact ⟨{15,65},by decide,by decide⟩
  · exact ⟨{81},by decide,by decide⟩
  · exact ⟨{1,81},by decide,by decide⟩
  · exact ⟨{13,25,45},by decide,by decide⟩
  · exact ⟨{39,45},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{5,81},by decide,by decide⟩
  · exact ⟨{15,27,45},by decide,by decide⟩
  · exact ⟨{13,75},by decide,by decide⟩
  · exact ⟨{5,39,45},by decide,by decide⟩
  · exact ⟨{25,65},by decide,by decide⟩
  · exact ⟨{25,27,39},by decide,by decide⟩
  · exact ⟨{27,65},by decide,by decide⟩
  · exact ⟨{9,39,45},by decide,by decide⟩
  · exact ⟨{13,81},by decide,by decide⟩
  · exact ⟨{5,25,65},by decide,by decide⟩
  · exact ⟨{15,81},by decide,by decide⟩
  · exact ⟨{25,27,45},by decide,by decide⟩
  · exact ⟨{13,15,25,45},by decide,by decide⟩
  · exact ⟨{15,39,45},by decide,by decide⟩
  · exact ⟨{25,75},by decide,by decide⟩
  · exact ⟨{9,27,65},by decide,by decide⟩
  · exact ⟨{27,75},by decide,by decide⟩
  · exact ⟨{13,25,65},by decide,by decide⟩
  · exact ⟨{39,65},by decide,by decide⟩
  · exact ⟨{15,25,65},by decide,by decide⟩
  · exact ⟨{25,81},by decide,by decide⟩
  · exact ⟨{15,27,65},by decide,by decide⟩
  · exact ⟨{27,81},by decide,by decide⟩
  · exact ⟨{25,39,45},by decide,by decide⟩
  · exact ⟨{45,65},by decide,by decide⟩
  · exact ⟨{27,39,45},by decide,by decide⟩
  · exact ⟨{15,25,27,45},by decide,by decide⟩
  · exact ⟨{9,39,65},by decide,by decide⟩
  · exact ⟨{39,75},by decide,by decide⟩
  · exact ⟨{5,45,65},by decide,by decide⟩
  · exact ⟨{5,27,39,45},by decide,by decide⟩
  · exact ⟨{25,27,65},by decide,by decide⟩
  · exact ⟨{9,25,39,45},by decide,by decide⟩
  · exact ⟨{15,39,65},by decide,by decide⟩
  · exact ⟨{45,75},by decide,by decide⟩
  · exact ⟨{1,45,75},by decide,by decide⟩
  · exact ⟨{13,25,39,45},by decide,by decide⟩
  · exact ⟨{13,45,65},by decide,by decide⟩
  · exact ⟨{15,25,39,45},by decide,by decide⟩
  · exact ⟨{15,45,65},by decide,by decide⟩
  · exact ⟨{45,81},by decide,by decide⟩
  · exact ⟨{25,27,75},by decide,by decide⟩
  · exact ⟨{9,15,39,65},by decide,by decide⟩
  · exact ⟨{25,39,65},by decide,by decide⟩
  · exact ⟨{13,25,27,65},by decide,by decide⟩
  · exact ⟨{27,39,65},by decide,by decide⟩
  · exact ⟨{15,25,27,65},by decide,by decide⟩
  · exact ⟨{13,45,75},by decide,by decide⟩
  · exact ⟨{5,25,39,65},by decide,by decide⟩
  · exact ⟨{25,45,65},by decide,by decide⟩
  · exact ⟨{25,27,39,45},by decide,by decide⟩
  · exact ⟨{27,45,65},by decide,by decide⟩
  · exact ⟨{9,25,39,65},by decide,by decide⟩
  · exact ⟨{25,39,75},by decide,by decide⟩
  · exact ⟨{65,75},by decide,by decide⟩
  · exact ⟨{27,39,75},by decide,by decide⟩
  · exact ⟨{13,25,39,65},by decide,by decide⟩
  · exact ⟨{3,65,75},by decide,by decide⟩
  · exact ⟨{15,25,39,65},by decide,by decide⟩
  · exact ⟨{25,45,75},by decide,by decide⟩
  · exact ⟨{65,81},by decide,by decide⟩
  · exact ⟨{27,45,75},by decide,by decide⟩
  · exact ⟨{13,25,45,65},by decide,by decide⟩
  · exact ⟨{39,45,65},by decide,by decide⟩
  · exact ⟨{15,25,45,65},by decide,by decide⟩
  · exact ⟨{25,45,81},by decide,by decide⟩
  · exact ⟨{15,27,45,65},by decide,by decide⟩
  · exact ⟨{13,65,75},by decide,by decide⟩
  · exact ⟨{5,39,45,65},by decide,by decide⟩
  · exact ⟨{15,65,75},by decide,by decide⟩
  · exact ⟨{75,81},by decide,by decide⟩
  · exact ⟨{1,75,81},by decide,by decide⟩
  · exact ⟨{9,39,45,65},by decide,by decide⟩
  · exact ⟨{39,45,75},by decide,by decide⟩
  · exact ⟨{15,25,45,75},by decide,by decide⟩
  · exact ⟨{15,65,81},by decide,by decide⟩
  · exact ⟨{25,27,45,65},by decide,by decide⟩
  · exact ⟨{13,15,25,45,65},by decide,by decide⟩
  · exact ⟨{15,39,45,65},by decide,by decide⟩
  · exact ⟨{25,65,75},by decide,by decide⟩
  · exact ⟨{25,27,39,75},by decide,by decide⟩
  · exact ⟨{27,65,75},by decide,by decide⟩
  · exact ⟨{9,39,45,75},by decide,by decide⟩
  · exact ⟨{13,75,81},by decide,by decide⟩
  · exact ⟨{5,25,65,75},by decide,by decide⟩
  · exact ⟨{25,65,81},by decide,by decide⟩
  · exact ⟨{25,27,45,75},by decide,by decide⟩
  · exact ⟨{27,65,81},by decide,by decide⟩
  · exact ⟨{25,39,45,65},by decide,by decide⟩
  · exact ⟨{13,25,27,45,65},by decide,by decide⟩
  · exact ⟨{27,39,45,65},by decide,by decide⟩
  · exact ⟨{15,25,27,45,65},by decide,by decide⟩
  · exact ⟨{13,25,65,75},by decide,by decide⟩
  · exact ⟨{39,65,75},by decide,by decide⟩
  · exact ⟨{15,25,65,75},by decide,by decide⟩
  · exact ⟨{25,75,81},by decide,by decide⟩
  · exact ⟨{15,27,65,75},by decide,by decide⟩
  · exact ⟨{27,75,81},by decide,by decide⟩
  · exact ⟨{25,39,45,75},by decide,by decide⟩
  · exact ⟨{45,65,75},by decide,by decide⟩
  · exact ⟨{27,39,45,75},by decide,by decide⟩
  · exact ⟨{13,25,39,45,65},by decide,by decide⟩
  · exact ⟨{9,39,65,75},by decide,by decide⟩
  · exact ⟨{15,25,39,45,65},by decide,by decide⟩
  · exact ⟨{5,45,65,75},by decide,by decide⟩
  · exact ⟨{45,65,81},by decide,by decide⟩
  · exact ⟨{25,27,65,75},by decide,by decide⟩
  · exact ⟨{9,25,39,45,75},by decide,by decide⟩
  · exact ⟨{15,39,65,75},by decide,by decide⟩
  · exact ⟨{39,75,81},by decide,by decide⟩
  · exact ⟨{5,45,65,81},by decide,by decide⟩
  · exact ⟨{13,25,39,45,75},by decide,by decide⟩
  · exact ⟨{13,45,65,75},by decide,by decide⟩
  · exact ⟨{15,25,39,45,75},by decide,by decide⟩
  · exact ⟨{15,45,65,75},by decide,by decide⟩
  · exact ⟨{45,75,81},by decide,by decide⟩
  · exact ⟨{1,45,75,81},by decide,by decide⟩
  · exact ⟨{9,15,39,65,75},by decide,by decide⟩
  · exact ⟨{25,39,65,75},by decide,by decide⟩
  · exact ⟨{13,25,27,65,75},by decide,by decide⟩
  · exact ⟨{27,39,65,75},by decide,by decide⟩
  · exact ⟨{15,25,27,65,75},by decide,by decide⟩
  · exact ⟨{25,27,75,81},by decide,by decide⟩
  · exact ⟨{5,25,39,65,75},by decide,by decide⟩
  · exact ⟨{25,45,65,75},by decide,by decide⟩
  · exact ⟨{25,27,39,45,75},by decide,by decide⟩
  · exact ⟨{27,45,65,75},by decide,by decide⟩
  · exact ⟨{9,25,39,65,75},by decide,by decide⟩
  · exact ⟨{13,45,75,81},by decide,by decide⟩
  · exact ⟨{9,27,39,65,75},by decide,by decide⟩
  · exact ⟨{25,45,65,81},by decide,by decide⟩
  · exact ⟨{13,25,39,65,75},by decide,by decide⟩
  · exact ⟨{27,45,65,81},by decide,by decide⟩
  · exact ⟨{15,25,39,65,75},by decide,by decide⟩
  · exact ⟨{25,39,75,81},by decide,by decide⟩
  · exact ⟨{65,75,81},by decide,by decide⟩
  · exact ⟨{27,39,75,81},by decide,by decide⟩
  · exact ⟨{13,25,45,65,75},by decide,by decide⟩
  · exact ⟨{39,45,65,75},by decide,by decide⟩
  · exact ⟨{15,25,45,65,75},by decide,by decide⟩
  · exact ⟨{25,45,75,81},by decide,by decide⟩
  · exact ⟨{15,27,45,65,75},by decide,by decide⟩
  · exact ⟨{27,45,75,81},by decide,by decide⟩
  · exact ⟨{5,39,45,65,75},by decide,by decide⟩
  · exact ⟨{39,45,65,81},by decide,by decide⟩
  · exact ⟨{25,27,39,65,75},by decide,by decide⟩
  · exact ⟨{13,15,25,39,65,75},by decide,by decide⟩
  · exact ⟨{9,39,45,65,75},by decide,by decide⟩
  · exact ⟨{13,65,75,81},by decide,by decide⟩
  · exact ⟨{5,39,45,65,81},by decide,by decide⟩
  · exact ⟨{15,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,45,65,75},by decide,by decide⟩
  · exact ⟨{13,15,25,45,65,75},by decide,by decide⟩
  · exact ⟨{15,39,45,65,75},by decide,by decide⟩
  · exact ⟨{39,45,75,81},by decide,by decide⟩
  · exact ⟨{15,25,45,75,81},by decide,by decide⟩
  · exact ⟨{5,25,27,45,65,75},by decide,by decide⟩
  · exact ⟨{25,27,45,65,81},by decide,by decide⟩
  · exact ⟨{13,25,27,39,65,75},by decide,by decide⟩
  · exact ⟨{15,39,45,65,81},by decide,by decide⟩
  · exact ⟨{25,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,75,81},by decide,by decide⟩
  · exact ⟨{27,65,75,81},by decide,by decide⟩
  · exact ⟨{25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{13,25,27,45,65,75},by decide,by decide⟩
  · exact ⟨{27,39,45,65,75},by decide,by decide⟩
  · exact ⟨{15,25,27,45,65,75},by decide,by decide⟩
  · exact ⟨{25,27,45,75,81},by decide,by decide⟩
  · exact ⟨{5,25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{25,39,45,65,81},by decide,by decide⟩
  · exact ⟨{5,27,39,45,65,75},by decide,by decide⟩
  · exact ⟨{27,39,45,65,81},by decide,by decide⟩
  · exact ⟨{9,25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{13,25,65,75,81},by decide,by decide⟩
  · exact ⟨{39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{15,27,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{25,39,45,75,81},by decide,by decide⟩
  · exact ⟨{45,65,75,81},by decide,by decide⟩
  · exact ⟨{27,39,45,75,81},by decide,by decide⟩
  · exact ⟨{13,25,39,45,65,81},by decide,by decide⟩
  · exact ⟨{9,39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,39,45,65,81},by decide,by decide⟩
  · exact ⟨{5,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,27,39,45,65,81},by decide,by decide⟩
  · exact ⟨{25,27,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,39,45,75,81},by decide,by decide⟩
  · exact ⟨{15,39,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,45,65,75},by decide,by decide⟩
  · exact ⟨{13,15,25,39,45,65,75},by decide,by decide⟩
  · exact ⟨{13,25,39,45,75,81},by decide,by decide⟩
  · exact ⟨{13,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,39,45,75,81},by decide,by decide⟩
  · exact ⟨{15,45,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,45,65,81},by decide,by decide⟩
  · exact ⟨{13,15,25,39,45,65,81},by decide,by decide⟩
  · exact ⟨{9,15,39,65,75,81},by decide,by decide⟩
  · exact ⟨{25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,65,75,81},by decide,by decide⟩
  · exact ⟨{27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,39,45,65,75},by decide,by decide⟩
  · exact ⟨{5,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{25,45,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,45,75,81},by decide,by decide⟩
  · exact ⟨{27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,39,45,65,81},by decide,by decide⟩
  · exact ⟨{9,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,39,45,65,81},by decide,by decide⟩
  · exact ⟨{13,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,27,39,45,75,81},by decide,by decide⟩
  · exact ⟨{15,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,45,65,75,81},by decide,by decide⟩
  · exact ⟨{39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,39,45,75,81},by decide,by decide⟩
  · exact ⟨{15,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,25,27,39,45,75,81},by decide,by decide⟩
  · exact ⟨{5,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,25,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,25,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{3,13,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{9,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,25,27,39,65,75,81},by decide,by decide⟩
  · exact ⟨{5,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{1,9,13,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,25,27,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{3,13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{1,5,13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{1,9,13,15,25,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{15,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{3,13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,9,13,15,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{1,5,13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{5,15,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{3,5,13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{9,13,25,27,39,45,65,75,81},by decide,by decide⟩
  · exact ⟨{1,9,13,25,27,39,45,65,75,81},by decide,by decide⟩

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

/-! ## congruence filter: 3, 5, 13 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 13 != 0 && x % 65 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 195 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 127 are coprime to the product of the odd primes 5..113 -/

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

/-! ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 2

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 6000 (st 1 p0 c sc) && pL Bd c sc j g Bd 6000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 127 ≤ p0 → 0 < c → 195 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2) : Good Bd E 0 (leafB Bd) := by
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
  rcases hs with hs | h2
  · omega
  · subst hE
    exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 127 ≤ p0) (cpos : 0 < c) (dc : 195 ∣ c) (cop : Nat.Coprime c R)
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

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 127 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 127 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 6000 _ h1 st1) (pL_sound 6000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## box [3^4, 5^2, 13] + 4 free primes ≥ 693; the first free prime X is a generic slot -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide

private lemma sig26325 : sig 26325 = 52514 := by
  rw [show (26325:ℕ) = 81*25*13 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 13)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 13)]

private lemma cop26325 {X : ℕ} (hX : X.Prime) (h : 14 ≤ X) : Nat.Coprime 26325 X := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hX]
  intro hd
  rw [show (26325:ℕ) = 3^4*5^2*13 by norm_num] at hd
  rcases (Nat.Prime.dvd_mul hX).mp hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hX).mp h1 with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hX (by norm_num : Nat.Prime 3)).mp (hX.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hX (by norm_num : Nat.Prime 5)).mp (hX.dvd_of_dvd_pow h2)
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hX (by norm_num : Nat.Prime 13)).mp h1
    omega

private lemma sigBX {X : ℕ} (hX : X.Prime) (h : 14 ≤ X) : sig (26325*X) = 52514*(1+X) := by
  rw [sig_mul (cop26325 hX h), sig26325, sig_prime hX]

private def mrg : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | f+1, x::xs, y::ys => if x < y then x :: mrg f xs (y::ys) else y :: mrg f (x::xs) ys

private def D0 : List ℕ := [1,3,5,9,13,15,25,27,39,45,65,75,81,117,135,195,225,325,351,405,585,675,975,1053,1755,2025,2925,5265,8775,26325]

private def chainOf (X : ℕ) : List ℕ :=
  (mrg 100 D0 (D0.map (fun d => d*X))).filter (fun d => decide (d < 26325*X))

/-- slot-exponent tuples X^(1+z) with the excess-2/7/11 search. -/
private def tupc (X : ℕ) : Bool :=
  eLoop (10^21) (26325*(X+2)^3) X 26325 52514 (fun F1 S1 =>
    !okm S1 || srch (10^21) 2 F1 S1 (X+2)) 40 (X^1) (geo X 1)

private def boxOK (X W : ℕ) : Bool :=
  decide (10^21 ≤ 26325*X*((X+2)*(W+1))*(W+1)) &&
  decide ((26189*X+52514-46)/(W+1)*W + 2*23 ≤ 26189*X+52514) &&
  decide ((26189*X+52514-46)/(W+1) + 2*23 ≤ 403) &&
  decide (23*(100000000000+2) ≤ (26189*X+52514)*((X+2)*(X+4))) &&
  decide (10^21 ≤ 26325*X*((X+2)*(X+4))*100000000000) &&
  testChain (26325*X) ((26189*X+52514-46)/(W+1)) 23 (26189*X+52514) 0 0 (chainOf X) &&
  tupc X

private lemma excl {X E z R : ℕ} (hX : X.Prime) (hX8 : 693 ≤ X) (ht : tupc X = true)
    (hE : E = 2 ∨ E = 7 ∨ E = 11) (hR : Rest 2 (X+2) R)
    (top : 26325*X^(1+z) * R < 10^21)
    (eqn : sig (26325*X^(1+z) * R) = 2*(26325*X^(1+z) * R) + E)
    (defi : ∀ d ∈ (26325*X^(1+z) * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < X+2 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 2 (X+2) R hR q hq hlt)
  have c26325 : Nat.Coprime 26325 R := by
    rw [show (26325:ℕ) = 3^4*5^2*13 by norm_num]
    exact Nat.Coprime.mul (Nat.Coprime.mul
      (Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by omega)))
      (Nat.Coprime.pow_left 2 (cpR 5 (by norm_num) (by omega))))
      (cpR 13 (by norm_num) (by omega))
  have cX : Nat.Coprime 26325 (X^(1+z)) := Nat.Coprime.pow_right _ (cop26325 hX (by omega))
  have hsig : sig (26325*X^(1+z)) = 52514*geo X (1+z) := by
    rw [sig_mul cX, sig26325, sig_pow_geo hX]
  have cop : Nat.Coprime (26325*X^(1+z)) R :=
    Nat.Coprime.mul c26325 (Nat.Coprime.pow_left _ (cpR X hX (by omega)))
  have hev : 2 ∣ sig (26325*X^(1+z) * R) := by
    rw [sig_mul cop, hsig]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
  have hE2 : E = 2 := by
    obtain ⟨t, ht⟩ := hev
    generalize sig (26325*X^(1+z) * R) = u at eqn ht
    generalize 26325*X^(1+z) * R = N at eqn
    rcases hE with h | h | h <;> omega
  clear hE
  have hE := hE2
  have Rge : (X+2)^(2+1) ≤ R := rest_ge 2 (X+2) R hR
  have t0 := ht
  unfold tupc at t0
  have t1 := eLoop_sound (by omega) 40 1 t0 z (by
    have := Nat.mul_le_mul_left (26325*X^(1+z)) Rge
    calc 26325*(X+2)^3*X^(1+z) = 26325*X^(1+z)*(X+2)^(2+1) := by ring
      _ ≤ 26325*X^(1+z)*R := this
      _ < 10^21 := top)
  have dQ : 195 ∣ 26325*X^(1+z) := Dvd.dvd.mul_right (by norm_num) _
  have hok : okm (52514*geo X (1+z)) = true := by
    apply okm_true (N := 26325*X^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dQ _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t1
  simp only [Bool.not_true, Bool.false_or] at t1
  rw [← hsig] at t1
  exact srch_good hE 2 _ (X+2) R t1 (by omega) (by positivity) dQ cop hR top eqn defi

private lemma start_sub : ∀ d ∈ start, d ∣ 26325 ∧ d < 26325 := by decide

private lemma wt_start : wt start = 403 := by decide

set_option maxHeartbeats 4000000 in
private lemma boxG (X W c e f h p q s : ℕ) (hX : X.Prime) (hX8 : 693 ≤ X)
    (hok : boxOK X W = true) (P : p.Prime) (Q : q.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oS : Odd s)
    (hp : X+2 ≤ p) (hq : p+2 ≤ q) (hs : q+2 ≤ s)
    (hc : 1 ≤ c) (he : 0 < e) (hf : 0 < f) (hh : 0 < h) :
    26325*X^c*p^e*q^f*s^h < 10^21 → (26325*X^c*p^e*q^f*s^h).Weird →
    (∀ x ∈ (26325*X^c*p^e*q^f*s^h).properDivisors, x.Deficient) → False := by
  intro top hw hdef
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f6⟩, f7⟩, cert⟩, tup⟩ := hok
  generalize hK : (26189*X+52514-46)/(W+1) = K at f2 f3 cert
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hX1 : 1 ≤ X^c' := Nat.one_le_pow _ _ (by omega)
  set M := X^c'*p^e*q^f with hM
  have en : 26325*X^(c'+1)*p^e*q^f*s^h = (26325*X) * M * s^h := by simp only [hM]; ring
  rw [en] at top hw hdef
  have Mpq : p*q ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hX1 hpe) hqf
    simpa [hM] using this
  have top' : (26325*X) * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have qW : q ≤ W := by
    by_contra hc
    push Not at hc
    have k1 : (X+2)*q ≤ p*q := Nat.mul_le_mul_right q hp
    have k2 : (26325*X)*((X+2)*q)*q ≤ (26325*X) * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpq)) (by omega)
    have k3 : 26325*X*((X+2)*(W+1))*(W+1) ≤ (26325*X)*((X+2)*q)*q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    exact absurd (lt_of_le_of_lt (f1.trans (k3.trans k2)) top') (lt_irrefl _)
  have M2 : (X+2)*(X+4) ≤ M := (Nat.mul_le_mul hp (by omega : X+4 ≤ q)).trans Mpq
  have Mpos : 0 < M := by
    have : 0 < (X+2)*(X+4) := by positivity
    omega
  have big : (s+2)*23 ≤ (26189*X+52514)*M := by
    by_contra hc
    push Not at hc
    have k1 : (26189*X+52514)*((X+2)*(X+4)) ≤ (26189*X+52514)*M := Nat.mul_le_mul_left _ M2
    have k0 := lt_of_le_of_lt (f6.trans k1) hc
    have k2 : 100000000000 ≤ s := by clear * - k0; omega
    have k3 : 26325*X*((X+2)*(X+4))*100000000000 ≤ (26325*X) * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M2) k2
    exact absurd (lt_of_le_of_lt (f7.trans k3) top') (lt_irrefl _)
  have mx : bounded W M := by
    have hp' : p ≤ W := by omega
    have hX' : X ≤ W := by omega
    exact bound_prod (bound_prod
      (bound_pwr hX hX' c') (bound_pwr P hp' e)) (bound_pwr Q qW f)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < s) : i.Coprime s := cop_small Sp lo hi
  have cop : Nat.Coprime ((26325*X) * M) s := by
    rw [show (26325:ℕ) = 81*25*13 by norm_num]
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have cXS : Nat.Coprime X s := (Nat.coprime_primes hX Sp).mpr (by omega)
    refine Nat.Coprime.mul (Nat.Coprime.mul (Nat.Coprime.mul
      (Nat.Coprime.mul (cps (by norm_num) (by omega)) (cps (by norm_num) (by omega)))
      (cps (by norm_num) (by omega))) cXS) ?_
    exact Nat.Coprime.mul (Nat.Coprime.mul
      (Nat.Coprime.pow_left _ cXS)
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)
  have oX : Odd X := hX.odd_of_ne_two (by omega)
  have oddM : Odd M := by
    rw [hM]
    exact ((oX.pow).mul oP.pow).mul oQ.pow
  have oddm : Odd ((26325*X) * M) := ((show Odd 26325 by decide).mul oX).mul oddM
  -- small excess: E < 23 is a subset sum of `start` unless E ∈ {2, 7, 11}; those are excluded
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*((26325*X)*M*s^h)+E = sig ((26325*X)*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 → False := by
      intro h3
      have eN : (26325*X)*M*s^h = 26325*X^(1+c') * (p^e*(q^f*s^h)) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl hX hX8 tup h3
        (rest_succ P hp he (rest_succ Q hq hf (rest_zero Sp hs hh)))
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
    · exact (ex (by omega)).elim
    · exact ⟨{3,9}, by decide, by decide⟩
    · exact ⟨{13}, by decide, by decide⟩
    · exact ⟨{5,9}, by decide, by decide⟩
    · exact ⟨{15}, by decide, by decide⟩
    · exact ⟨{3,13}, by decide, by decide⟩
    · exact ⟨{3,5,9}, by decide, by decide⟩
    · exact ⟨{5,13}, by decide, by decide⟩
    · exact ⟨{1,5,13}, by decide, by decide⟩
    · exact ⟨{5,15}, by decide, by decide⟩
    · exact ⟨{3,5,13}, by decide, by decide⟩
    · exact ⟨{9,13}, by decide, by decide⟩
  have sb : ∀ d ∈ start, d ∣ 26325*X ∧ d < 26325*X := by
    intro d hd
    obtain ⟨d1, d2⟩ := start_sub d hd
    refine ⟨Dvd.dvd.mul_right d1 X, ?_⟩
    have : 26325 ≤ 26325*X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact concludeTop (B := 26325*X) (K := K) (L := 23) (S := 26189*X+52514) (W := W)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) f2 (by rw [sigBX hX (by omega)]; omega)
    (by omega) (by omega) big (chainOf X) cert start sb initial (by rw [wt_start]; omega)
    small hw hdef


/-! ## kernel checks, one per remaining first free prime X in [693, 813) -/

set_option maxRecDepth 100000 in
private lemma ck701 : boxOK 701 277638 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck709 : boxOK 709 274509 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck719 : boxOK 719 270697 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck727 : boxOK 727 267722 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck739 : boxOK 739 263381 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck743 : boxOK 743 261964 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck757 : boxOK 757 257126 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck761 : boxOK 761 255776 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck769 : boxOK 769 253119 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck773 : boxOK 773 251811 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck787 : boxOK 787 247337 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck797 : boxOK 797 244238 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck809 : boxOK 809 240619 = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma ck811 : boxOK 811 240027 = true := by decide +kernel


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro hyp
  obtain ⟨h733, h751, h813, -, -, -⟩ := hyp
  intro xs ys h hpw
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain rfl := List.forall₂_nil_left_iff.mp hs3
  obtain ⟨⟨x,c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p,a⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q,b⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx,x2,XP,oX,hc,hp,p2',P,oP,ha,hq,q2,Q,oQ,hb,hs,s2,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq1 : 2 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  by_cases hbig : 813 ≤ x
  · refine h813 [(3,4),(5,2),(13,1)] [(x,c),(p,a),(q,b),(s,k)] ⟨hs0, ?_, rfl⟩ hpw top hw hdd
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨hbig, x2, XP, oX, hc, hp, p2', P, oP, ha, hq, q2, Q, oQ, hb, hs, s2, S, oS, hk, trivial⟩
  by_cases e733 : x = 733
  · subst e733
    refine h733 [(3,4),(5,2),(13,1),(733,c)] [(p,a),(q,b),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hp, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hs, by omega, S, oS, hk, trivial⟩
  by_cases e751 : x = 751
  · subst e751
    refine h751 [(3,4),(5,2),(13,1),(751,c)] [(p,a),(q,b),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil)))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hp, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hs, by omega, S, oS, hk, trivial⟩
  have en : n = 26325*x^c*p^a*q^b*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  clear hpw hs0
  have hlt : x < 813 := by omega
  interval_cases x
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 701 277638 c a b k p q s XP (by norm_num) ck701 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 709 274509 c a b k p q s XP (by norm_num) ck709 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 719 270697 c a b k p q s XP (by norm_num) ck719 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 727 267722 c a b k p q s XP (by norm_num) ck727 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd rfl e733
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 739 263381 c a b k p q s XP (by norm_num) ck739 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 743 261964 c a b k p q s XP (by norm_num) ck743 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd rfl e751
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 757 257126 c a b k p q s XP (by norm_num) ck757 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 761 255776 c a b k p q s XP (by norm_num) ck761 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 769 253119 c a b k p q s XP (by norm_num) ck769 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 773 251811 c a b k p q s XP (by norm_num) ck773 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 787 247337 c a b k p q s XP (by norm_num) ck787 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 797 244238 c a b k p q s XP (by norm_num) ck797 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact absurd XP (by norm_num)
  · exact boxG 809 240619 c a b k p q s XP (by norm_num) ck809 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
  · exact boxG 811 240027 c a b k p q s XP (by norm_num) ck811 P Q S oP oQ oS hp hq hs hc ha hb hk top hw hdd
  · exact absurd XP (by norm_num)
