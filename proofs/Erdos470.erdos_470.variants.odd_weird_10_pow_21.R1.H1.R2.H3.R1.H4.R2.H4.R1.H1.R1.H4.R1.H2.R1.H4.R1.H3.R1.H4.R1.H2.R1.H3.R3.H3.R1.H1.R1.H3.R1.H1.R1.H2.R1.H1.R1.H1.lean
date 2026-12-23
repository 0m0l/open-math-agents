import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1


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



private def start : Finset ℕ := {3321,3075,2115,2025,1927,1845,1269,1175,1107,1025,705,675,615,423,405,369,235,225,205,141,135,123,81,75,47,45,41,27,25,15,9,5,3,1}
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

/-! ## congruence filter: 3, 5, 41, 47 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 5 != 0 && x % 41 != 0 && x % 47 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 28905 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 49 are coprime to the product of the odd primes 5..47 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) :
    Nat.gcd p 102481630431415235 = 1 := by
  have e : PL.prod = 102481630431415235 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 49 := by decide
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
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 49 ≤ y → Cover Bd c sc j k cap y := by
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
  ∀ c p0 R, g c (sig c) p0 = true → 49 ≤ p0 → 0 < c → 28905 ∣ c → Nat.Coprime c R →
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
    (hp0 : 49 ≤ p0) (cpos : 0 < c) (dc : 28905 ∣ c) (cop : Nat.Coprime c R)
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
  · have st1 : 49 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 49 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## boxes [3^4, 5^(≥2), 41^(≥1), 47^(≥1), X^(≥1)] + 4 free primes ≥ P0 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide


/-! ### box 53: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 53^(≥1)] + 4 free primes ≥ 55 -/

private def chainB53 : List ℕ := [1,3,5,9,15,25,27,41,45,47,53,75,81,123,135,141,159,205,225,235,265,369,405,423,477,615,675,705,795,1025,1107,1175,1269,1325,1431,1845,1927,2025,2115,2173,2385,2491,3075,3321,3525,3807,3975,4293,5535,5781,6345,6519,7155,7473,9225,9635,10575,10865,11925,12455,16605,17343,19035,19557,21465,22419,27675,28905,31725,32595,35775,37365,48175,52029,54325,58671,62275,67257,83025,86715,95175,97785,102131,107325,112095,144525,156087,162975,176013,186825,201771,260145,293355,306393,336285,433575,488925,510655,560475,780435,880065,919179,1008855,1300725,1466775,1531965,1681425,2553275,2757537,3902175,4400325,4595895,5044275,7659825,8272611,13787685,22979475,41363055,68938425]

private lemma certB53 : testChain 206815275 5131 23 201533589 0 0 chainB53 = true := by decide +kernel

private lemma sigB53 : sig 206815275 = 408348864 := by
  change sig (81*25*41*47*53) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 53)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 53)]

private def tupc53 : Bool :=
  eLoop (10^21) (81*41*47*53*55^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*53*55^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*53*55^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*55^4) 53 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 55) 40 (53^1) (geo 53 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc53_ok : tupc53 = true := by decide +kernel

private lemma excl53 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 55 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 55 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 55 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (53^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 53 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 53 (by norm_num) (by norm_num)))
  have Rge : 55^(3+1) ≤ R := rest_ge 3 55 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 53 ≤ 53^(1+w) := Nat.le_self_pow (by omega) 53
  have t0 := tupc53_ok
  unfold tupc53 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*53*55^4*5^(2+x) = 81*5^(2+x)*41*47*53*55^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*53*55^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*53*55^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*53*55^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*53*55^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*55^4*53^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*55^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 53 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*53^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 55 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH53 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*41^b*47^c*53^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 53^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*53^d'*p^e*q^f*r^g with hM
  have en : n = 206815275 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 206815275 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 39272 := by
    by_contra hc
    push Not at hc
    have k1 : 55*57*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 206815275*(55*57*r)*r ≤ 206815275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 206815275*(55*57*39273)*39273 ≤ 206815275*(55*57*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 184965 ≤ M := by
    have : 55*57*59 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 201533589*M := by
    by_contra hc
    push Not at hc
    have k1 : 201533589*184965 ≤ 201533589*M := Nat.mul_le_mul_left _ M3
    have k2 : 1620724360406 ≤ s := by omega
    have k3 : 206815275 * 184965 * 1620724360406 ≤ 206815275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 39272 M := by
    have hp' : p ≤ 39272 := by omega
    have hq' : q ≤ 39272 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 61) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (206815275 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*53 * (5^a'*41^b'*47^c'*53^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 53 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (206815275 * M) := (show Odd 206815275 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(206815275*M*s^h)+E = sig (206815275*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 206815275*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*53^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl53 h3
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
  exact concludeTop (B := 206815275) (K := 5131) (L := 23) (S := 201533589) (W := 39272)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB53])
    (by norm_num) (by norm_num) big chainB53 certB53 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH53 :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(53,1,false)] 55 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*53^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH53 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 59: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 59^(≥1)] + 4 free primes ≥ 61 -/

private def chainB59 : List ℕ := [1,3,5,9,15,25,27,41,45,47,59,75,81,123,135,141,177,205,225,235,295,369,405,423,531,615,675,705,885,1025,1107,1175,1269,1475,1593,1845,1927,2025,2115,2419,2655,2773,3075,3321,3525,3807,4425,4779,5535,5781,6345,7257,7965,8319,9225,9635,10575,12095,13275,13865,16605,17343,19035,21771,23895,24957,27675,28905,31725,36285,39825,41595,48175,52029,60475,65313,69325,74871,83025,86715,95175,108855,113693,119475,124785,144525,156087,181425,195939,207975,224613,260145,326565,341079,374355,433575,544275,568465,623925,780435,979695,1023237,1123065,1300725,1632825,1705395,1871775,2842325,3069711,3902175,4898475,5116185,5615325,8526975,9209133,15348555,25580925,46045665,76742775]

private lemma certB59 : testChain 230228325 6647 23 223492635 0 0 chainB59 = true := by decide +kernel

private lemma sigB59 : sig 230228325 = 453720960 := by
  change sig (81*25*41*47*59) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 59)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 59)]

private def tupc59 : Bool :=
  eLoop (10^21) (81*41*47*59*61^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*59*61^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*59*61^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*61^4) 59 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 61) 40 (59^1) (geo 59 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc59_ok : tupc59 = true := by decide +kernel

private lemma excl59 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 61 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 61 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 61 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (59^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 59 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 59 (by norm_num) (by norm_num)))
  have Rge : 61^(3+1) ≤ R := rest_ge 3 61 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 59 ≤ 59^(1+w) := Nat.le_self_pow (by omega) 59
  have t0 := tupc59_ok
  unfold tupc59 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*59*61^4*5^(2+x) = 81*5^(2+x)*41*47*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*59*61^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*59*61^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*59*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*61^4*59^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*61^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 59 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*59^(1+w)*R) (sR := sig R)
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
    let n := 81*5^a*41^b*47^c*59^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 59^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*59^d'*p^e*q^f*r^g with hM
  have en : n = 230228325 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 230228325 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 33619 := by
    by_contra hc
    push Not at hc
    have k1 : 61*63*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 230228325*(61*63*r)*r ≤ 230228325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 230228325*(61*63*33620)*33620 ≤ 230228325*(61*63*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 249795 ≤ M := by
    have : 61*63*65 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 223492635*M := by
    by_contra hc
    push Not at hc
    have k1 : 223492635*249795 ≤ 223492635*M := Nat.mul_le_mul_left _ M3
    have k2 : 2427275772164 ≤ s := by omega
    have k3 : 230228325 * 249795 * 2427275772164 ≤ 230228325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 33619 M := by
    have hp' : p ≤ 33619 := by omega
    have hq' : q ≤ 33619 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 67) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (230228325 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*59 * (5^a'*41^b'*47^c'*59^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 59 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (230228325 * M) := (show Odd 230228325 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(230228325*M*s^h)+E = sig (230228325*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 230228325*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*59^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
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
  exact concludeTop (B := 230228325) (K := 6647) (L := 23) (S := 223492635) (W := 33619)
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(59,1,false)] 61 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*59^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH59 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 71: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 71^(≥1)] + 4 free primes ≥ 73 -/

private def chainB71 : List ℕ := [1,3,5,9,15,25,27,41,45,47,71,75,81,123,135,141,205,213,225,235,355,369,405,423,615,639,675,705,1025,1065,1107,1175,1269,1775,1845,1917,1927,2025,2115,2911,3075,3195,3321,3337,3525,3807,5325,5535,5751,5781,6345,8733,9225,9585,9635,10011,10575,14555,15975,16605,16685,17343,19035,26199,27675,28755,28905,30033,31725,43665,47925,48175,50055,52029,72775,78597,83025,83425,86715,90099,95175,130995,136817,143775,144525,150165,156087,218325,235791,250275,260145,270297,392985,410451,433575,450495,654975,684085,750825,780435,1178955,1231353,1300725,1351485,1964925,2052255,2252475,3420425,3694059,3902175,5894775,6156765,6757425,10261275,11082177,18470295,30783825,55410885,92351475]

private lemma certB71 : testChain 277054425 10415 23 267410727 0 0 chainB71 = true := by decide +kernel

private lemma sigB71 : sig 277054425 = 544465152 := by
  change sig (81*25*41*47*71) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 71)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 71)]

private def tupc71 : Bool :=
  eLoop (10^21) (81*41*47*71*73^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*71*73^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*71*73^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*73^4) 71 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 73) 40 (71^1) (geo 71 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc71_ok : tupc71 = true := by decide +kernel

private lemma excl71 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 73 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 73 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 73 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (71^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 71 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 71 (by norm_num) (by norm_num)))
  have Rge : 73^(3+1) ≤ R := rest_ge 3 73 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 71 ≤ 71^(1+w) := Nat.le_self_pow (by omega) 71
  have t0 := tupc71_ok
  unfold tupc71 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*71*73^4*5^(2+x) = 81*5^(2+x)*41*47*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*71*73^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*71*73^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*71*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*73^4*71^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*73^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 71 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*71^(1+w)*R) (sR := sig R)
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
    let n := 81*5^a*41^b*47^c*71^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 71^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*71^d'*p^e*q^f*r^g with hM
  have en : n = 277054425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 277054425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 25675 := by
    by_contra hc
    push Not at hc
    have k1 : 73*75*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 277054425*(73*75*r)*r ≤ 277054425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 277054425*(73*75*25676)*25676 ≤ 277054425*(73*75*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 421575 ≤ M := by
    have : 73*75*77 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 267410727*M := by
    by_contra hc
    push Not at hc
    have k1 : 267410727*421575 ≤ 267410727*M := Nat.mul_le_mul_left _ M3
    have k2 : 4901464227607 ≤ s := by omega
    have k3 : 277054425 * 421575 * 4901464227607 ≤ 277054425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 25675 M := by
    have hp' : p ≤ 25675 := by omega
    have hq' : q ≤ 25675 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 79) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (277054425 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*71 * (5^a'*41^b'*47^c'*71^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 71 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (277054425 * M) := (show Odd 277054425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(277054425*M*s^h)+E = sig (277054425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 277054425*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*71^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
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
  exact concludeTop (B := 277054425) (K := 10415) (L := 23) (S := 267410727) (W := 25675)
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(71,1,false)] 73 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*71^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH71 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 79: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 79^(≥1)] + 4 free primes ≥ 81 -/

private def chainB79 : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,79,81,123,135,141,205,225,235,237,369,395,405,423,615,675,705,711,1025,1107,1175,1185,1269,1845,1927,1975,2025,2115,2133,3075,3239,3321,3525,3555,3713,3807,5535,5781,5925,6345,6399,9225,9635,9717,10575,10665,11139,16195,16605,17343,17775,18565,19035,27675,28905,29151,31725,31995,33417,48175,48585,52029,53325,55695,80975,83025,86715,87453,92825,95175,100251,144525,145755,152233,156087,159975,167085,242925,260145,262359,278475,300753,433575,437265,456699,501255,728775,761165,780435,835425,1300725,1311795,1370097,1503765,2186325,2283495,2506275,3805825,3902175,4110291,6558975,6850485,7518825,11417475,12330873,20551455,34252425,61654365,102757275]

private lemma certB79 : testChain 308271825 13506 23 296689455 0 0 chainB79 = true := by decide +kernel

private lemma sigB79 : sig 308271825 = 604961280 := by
  change sig (81*25*41*47*79) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 79)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 79)]

private def tupc79 : Bool :=
  eLoop (10^21) (81*41*47*79*81^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*79*81^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*79*81^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*81^4) 79 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 81) 40 (79^1) (geo 79 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc79_ok : tupc79 = true := by decide +kernel

private lemma excl79 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 81 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 81 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 81 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (79^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 79 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 79 (by norm_num) (by norm_num)))
  have Rge : 81^(3+1) ≤ R := rest_ge 3 81 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 79 ≤ 79^(1+w) := Nat.le_self_pow (by omega) 79
  have t0 := tupc79_ok
  unfold tupc79 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*79*81^4*5^(2+x) = 81*5^(2+x)*41*47*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*79*81^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*79*81^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*79*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*81^4*79^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*81^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 79 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*79^(1+w)*R) (sR := sig R)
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
    let n := 81*5^a*41^b*47^c*79^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 79^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*79^d'*p^e*q^f*r^g with hM
  have en : n = 308271825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 308271825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 21966 := by
    by_contra hc
    push Not at hc
    have k1 : 81*83*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 308271825*(81*83*r)*r ≤ 308271825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 308271825*(81*83*21967)*21967 ≤ 308271825*(81*83*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 571455 ≤ M := by
    have : 81*83*85 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 296689455*M := by
    by_contra hc
    push Not at hc
    have k1 : 296689455*571455 ≤ 296689455*M := Nat.mul_le_mul_left _ M3
    have k2 : 7371507500303 ≤ s := by omega
    have k3 : 308271825 * 571455 * 7371507500303 ≤ 308271825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 21966 M := by
    have hp' : p ≤ 21966 := by omega
    have hq' : q ≤ 21966 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 87) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (308271825 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*79 * (5^a'*41^b'*47^c'*79^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 79 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (308271825 * M) := (show Odd 308271825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(308271825*M*s^h)+E = sig (308271825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 308271825*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*79^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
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
  exact concludeTop (B := 308271825) (K := 13506) (L := 23) (S := 296689455) (W := 21966)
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(79,1,false)] 81 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*79^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH79 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 83: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 83^(≥1)] + 4 free primes ≥ 85 -/

private def chainB83 : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,81,83,123,135,141,205,225,235,249,369,405,415,423,615,675,705,747,1025,1107,1175,1245,1269,1845,1927,2025,2075,2115,2241,3075,3321,3403,3525,3735,3807,3901,5535,5781,6225,6345,6723,9225,9635,10209,10575,11205,11703,16605,17015,17343,18675,19035,19505,27675,28905,30627,31725,33615,35109,48175,51045,52029,56025,58515,83025,85075,86715,91881,95175,97525,105327,144525,153135,156087,159941,168075,175545,255225,260145,275643,292575,315981,433575,459405,479823,526635,765675,780435,799705,877725,1300725,1378215,1439469,1579905,2297025,2399115,2633175,3902175,3998525,4318407,6891075,7197345,7899525,11995575,12955221,21592035,35986725,64776105,107960175]

private lemma certB83 : testChain 323880525 15236 23 311328819 0 0 chainB83 = true := by decide +kernel

private lemma sigB83 : sig 323880525 = 635209344 := by
  change sig (81*25*41*47*83) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 83)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 83)]

private def tupc83 : Bool :=
  eLoop (10^21) (81*41*47*83*85^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*83*85^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*83*85^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*85^4) 83 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 85) 40 (83^1) (geo 83 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc83_ok : tupc83 = true := by decide +kernel

private lemma excl83 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 85 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 85 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 85 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (83^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 83 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 83 (by norm_num) (by norm_num)))
  have Rge : 85^(3+1) ≤ R := rest_ge 3 85 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 83 ≤ 83^(1+w) := Nat.le_self_pow (by omega) 83
  have t0 := tupc83_ok
  unfold tupc83 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*83*85^4*5^(2+x) = 81*5^(2+x)*41*47*83*85^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*83*85^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*83*85^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*83*85^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*83*85^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*85^4*83^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*85^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 83 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*83^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 85 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH83 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*41^b*47^c*83^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 83^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*83^d'*p^e*q^f*r^g with hM
  have en : n = 323880525 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 323880525 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 20433 := by
    by_contra hc
    push Not at hc
    have k1 : 85*87*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 323880525*(85*87*r)*r ≤ 323880525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 323880525*(85*87*20434)*20434 ≤ 323880525*(85*87*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 658155 ≤ M := by
    have : 85*87*89 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 311328819*M := by
    by_contra hc
    push Not at hc
    have k1 : 311328819*658155 ≤ 311328819*M := Nat.mul_le_mul_left _ M3
    have k2 : 8908809516039 ≤ s := by omega
    have k3 : 323880525 * 658155 * 8908809516039 ≤ 323880525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 20433 M := by
    have hp' : p ≤ 20433 := by omega
    have hq' : q ≤ 20433 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 91) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (323880525 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*83 * (5^a'*41^b'*47^c'*83^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 83 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (323880525 * M) := (show Odd 323880525 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(323880525*M*s^h)+E = sig (323880525*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 323880525*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*83^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl83 h3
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
  exact concludeTop (B := 323880525) (K := 15236) (L := 23) (S := 311328819) (W := 20433)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB83])
    (by norm_num) (by norm_num) big chainB83 certB83 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH83 :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(83,1,false)] 85 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*83^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH83 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 89: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 89^(≥1)] + 4 free primes ≥ 91 -/

private def chainB89 : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,81,89,123,135,141,205,225,235,267,369,405,423,445,615,675,705,801,1025,1107,1175,1269,1335,1845,1927,2025,2115,2225,2403,3075,3321,3525,3649,3807,4005,4183,5535,5781,6345,6675,7209,9225,9635,10575,10947,12015,12549,16605,17343,18245,19035,20025,20915,27675,28905,31725,32841,36045,37647,48175,52029,54735,60075,62745,83025,86715,91225,95175,98523,104575,112941,144525,156087,164205,171503,180225,188235,260145,273675,295569,313725,338823,433575,492615,514509,564705,780435,821025,857515,941175,1300725,1477845,1543527,1694115,2463075,2572545,2823525,3902175,4287575,4630581,7389225,7717635,8470575,12862725,13891743,23152905,38588175,69458715,115764525]

private lemma certB89 : testChain 347293575 18069 23 333287865 0 0 chainB89 = true := by decide +kernel

private lemma sigB89 : sig 347293575 = 680581440 := by
  change sig (81*25*41*47*89) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 89)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 89)]

private def tupc89 : Bool :=
  eLoop (10^21) (81*41*47*89*91^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*89*91^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*89*91^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*91^4) 89 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 91) 40 (89^1) (geo 89 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc89_ok : tupc89 = true := by decide +kernel

private lemma excl89 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 91 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 91 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 91 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (89^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 89 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 89 (by norm_num) (by norm_num)))
  have Rge : 91^(3+1) ≤ R := rest_ge 3 91 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 89 ≤ 89^(1+w) := Nat.le_self_pow (by omega) 89
  have t0 := tupc89_ok
  unfold tupc89 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*89*91^4*5^(2+x) = 81*5^(2+x)*41*47*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*89*91^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*89*91^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*89*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*91^4*89^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*91^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 89 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*89^(1+w)*R) (sR := sig R)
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
    let n := 81*5^a*41^b*47^c*89^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 89^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*89^d'*p^e*q^f*r^g with hM
  have en : n = 347293575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 347293575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 18445 := by
    by_contra hc
    push Not at hc
    have k1 : 91*93*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 347293575*(91*93*r)*r ≤ 347293575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 347293575*(91*93*18446)*18446 ≤ 347293575*(91*93*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 803985 ≤ M := by
    have : 91*93*95 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 333287865*M := by
    by_contra hc
    push Not at hc
    have k1 : 333287865*803985 ≤ 333287865*M := Nat.mul_le_mul_left _ M3
    have k2 : 11650367136607 ≤ s := by omega
    have k3 : 347293575 * 803985 * 11650367136607 ≤ 347293575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 18445 M := by
    have hp' : p ≤ 18445 := by omega
    have hq' : q ≤ 18445 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 97) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (347293575 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*89 * (5^a'*41^b'*47^c'*89^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 89 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (347293575 * M) := (show Odd 347293575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(347293575*M*s^h)+E = sig (347293575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 347293575*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*89^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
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
  exact concludeTop (B := 347293575) (K := 18069) (L := 23) (S := 333287865) (W := 18445)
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(89,1,false)] 91 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*89^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH89 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


/-! ### box 97: [3^4, 5^(≥2), 41^(≥1), 47^(≥1), 97^(≥1)] + 4 free primes ≥ 99 -/

private def chainB97 : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,81,97,123,135,141,205,225,235,291,369,405,423,485,615,675,705,873,1025,1107,1175,1269,1455,1845,1927,2025,2115,2425,2619,3075,3321,3525,3807,3977,4365,4559,5535,5781,6345,7275,7857,9225,9635,10575,11931,13095,13677,16605,17343,19035,19885,21825,22795,27675,28905,31725,35793,39285,41031,48175,52029,59655,65475,68385,83025,86715,95175,99425,107379,113975,123093,144525,156087,178965,186919,196425,205155,260145,298275,322137,341925,369279,433575,536895,560757,615465,780435,894825,934595,1025775,1300725,1610685,1682271,1846395,2684475,2803785,3077325,3902175,4672975,5046813,8053425,8411355,9231975,14018925,15140439,25234065,42056775,75702195,126170325]

private lemma certB97 : testChain 378510975 22306 23 362566593 0 0 chainB97 = true := by decide +kernel

private lemma sigB97 : sig 378510975 = 741077568 := by
  change sig (81*25*41*47*97) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*41*47) 97)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*41) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 41)]
  rw [sig_mul (by decide : Nat.Coprime 81 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 41), sig_prime (by norm_num : Nat.Prime 47),
    sig_prime (by norm_num : Nat.Prime 97)]

private def tupc97 : Bool :=
  eLoop (10^21) (81*41*47*97*99^4) 5 81 121 (fun F1 S1 =>
    eLoop (10^21) (F1*47*97*99^4) 41 F1 S1 (fun F2 S2 =>
      eLoop (10^21) (F2*97*99^4) 47 F2 S2 (fun F3 S3 =>
        eLoop (10^21) (F3*99^4) 97 F3 S3 (fun F4 S4 =>
          !okm S4 || srch (10^21) 3 F4 S4 99) 40 (97^1) (geo 97 1)) 40 (47^1) (geo 47 1))
      40 (41^1) (geo 41 1))
    40 (5^2) (geo 5 2)

set_option maxHeartbeats 0 in
private lemma tupc97_ok : tupc97 = true := by decide +kernel

private lemma excl97 {E x y z w R : ℕ} (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (hR : Rest 3 99 R)
    (top : 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w) * R < 10^21)
    (eqn : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w) * R)
      = 2*(81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w) * R) + E)
    (defi : ∀ d ∈ (81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w) * R).properDivisors, sig d < 2*d) :
    False := by
  have cpR : ∀ q, q.Prime → q < 99 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 3 99 R hR q hq hlt)
  have c81 : Nat.Coprime 81 R := by
    rw [show (81:ℕ) = 3^4 by norm_num]
    exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
  have c5 : Nat.Coprime 81 (5^(2+x)) := Nat.Coprime.pow_right _ (by norm_num)
  have c37 : Nat.Coprime (81*5^(2+x)) (41^(1+y)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
  have c41 : Nat.Coprime (81*5^(2+x)*41^(1+y)) (47^(1+z)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have cX : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)) (97^(1+w)) := Nat.Coprime.pow_right _
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by norm_num)
      (Nat.Coprime.pow_left _ (by norm_num))) (Nat.Coprime.pow_left _ (by norm_num)))
      (Nat.Coprime.pow_left _ (by norm_num)))
  have hsig : sig (81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w))
      = 121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 97 (1+w) := by
    rw [sig_mul cX, sig_mul c41, sig_mul c37, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_pow_geo (by norm_num), sig_pow_geo (by norm_num), sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)) R :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c81
      (Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 41 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 47 (by norm_num) (by norm_num))))
      (Nat.Coprime.pow_left _ (cpR 97 (by norm_num) (by norm_num)))
  have Rge : 99^(3+1) ≤ R := rest_ge 3 99 R hR
  have p37 : 41 ≤ 41^(1+y) := Nat.le_self_pow (by omega) 41
  have p41 : 47 ≤ 47^(1+z) := Nat.le_self_pow (by omega) 47
  have pX : 97 ≤ 97^(1+w) := Nat.le_self_pow (by omega) 97
  have t0 := tupc97_ok
  unfold tupc97 at t0
  have t1 := eLoop_sound (by norm_num) 40 2 t0 x (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (81*5^(2+x)) p37) p41) pX) Rge
    calc 81*41*47*97*99^4*5^(2+x) = 81*5^(2+x)*41*47*97*99^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*R := this
      _ < 10^21 := top)
  have t2 := eLoop_sound (by norm_num) 40 1 t1 y (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)) p41) pX) Rge
    calc 81*5^(2+x)*47*97*99^4*41^(1+y) = 81*5^(2+x)*41^(1+y)*47*97*99^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*R := this
      _ < 10^21 := top)
  have t3 := eLoop_sound (by norm_num) 40 1 t2 z (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)) pX) Rge
    calc 81*5^(2+x)*41^(1+y)*97*99^4*47^(1+z)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*97*99^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*R := this
      _ < 10^21 := top)
  have t4 := eLoop_sound (by norm_num) 40 1 t3 w (by
    have := Nat.mul_le_mul_left (81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)) Rge
    calc 81*5^(2+x)*41^(1+y)*47^(1+z)*99^4*97^(1+w)
        = 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*99^(3+1) := by ring
      _ ≤ 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*R := this
      _ < 10^21 := top)
  have dK : 28905 ∣ 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w) := by
    rw [show (28905:ℕ) = 3*5*41*47 by norm_num]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by norm_num : (3:ℕ) ∣ 81) (dvd_pow_self 5 (by omega))) (dvd_pow_self 41 (by omega)))
      (dvd_pow_self 47 (by omega))) _
  have hok : okm (121*geo 5 (2+x)*geo 41 (1+y)*geo 47 (1+z)*geo 97 (1+w)) = true := by
    apply okm_true (N := 81*5^(2+x)*41^(1+y)*47^(1+z)*97^(1+w)*R) (sR := sig R)
      (dvd_mul_of_dvd_left dK _) _ hE
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t4
  simp only [Bool.not_true, Bool.false_or] at t4
  rw [← hsig] at t4
  exact srch_good hE 3 _ 99 R t4 (by norm_num) (by positivity) dK cop hR top eqn defi

set_option maxHeartbeats 4000000 in
private lemma boxH97 (a b c d e f g h p q r s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oS : Odd s)
    (hp : 99 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) :
    let n := 81*5^a*41^b*47^c*97^d*p^e*q^f*r^g*s^h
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
  have h37 : 1 ≤ 41^b' := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 47^c' := Nat.one_le_pow _ _ (by norm_num)
  have hX : 1 ≤ 97^d' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^b'*47^c'*97^d'*p^e*q^f*r^g with hM
  have en : n = 378510975 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h5 h37) h41) hX) hpe) hqf) hrg
    simpa [hM] using this
  have top' : 378510975 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have rW : r ≤ 16254 := by
    by_contra hc
    push Not at hc
    have k1 : 99*101*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    have k2 : 378510975*(99*101*r)*r ≤ 378510975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 378510975*(99*101*16255)*16255 ≤ 378510975*(99*101*r)*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1029897 ≤ M := by
    have : 99*101*103 ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 362566593*M := by
    by_contra hc
    push Not at hc
    have k1 : 362566593*1029897 ≤ 362566593*M := Nat.mul_le_mul_left _ M3
    have k2 : 16235054192646 ≤ s := by omega
    have k3 : 378510975 * 1029897 * 16235054192646 ≤ 378510975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 16254 M := by
    have hp' : p ≤ 16254 := by omega
    have hq' : q ≤ 16254 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) b'))
      (bound_pwr (by norm_num) (by norm_num) c')) (bound_pwr (by norm_num) (by norm_num) d'))
      (bound_pwr P hp' e)) (bound_pwr Q hq' f)) (bound_pwr R rW g)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 105) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (378510975 * M) s := by
    change Nat.Coprime (3^4*5^2*41*47*97 * (5^a'*41^b'*47^c'*97^d'*p^e*q^f*r^g)) s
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
    exact ((((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 97 by decide).pow).mul oP.pow).mul
      oQ.pow).mul oR.pow)
  have oddm : Odd (378510975 * M) := (show Odd 378510975 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(378510975*M*s^h)+E = sig (378510975*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have ex : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 → False := by
      intro h3
      have eN : 378510975*M*s^h
          = 81*5^(2+a')*41^(1+b')*47^(1+c')*97^(1+d') * (p^e*(q^f*(r^g*s^h))) := by
        rw [hM]; ring
      rw [eN] at hE top hdef
      exact excl97 h3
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
  exact concludeTop (B := 378510975) (K := 22306) (L := 23) (S := 362566593) (W := 16254)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB97])
    (by norm_num) (by norm_num) big chainB97 certB97 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH97 :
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
  closes [(3,4,true),(5,2,false),(41,1,false),(47,1,false),(97,1,false)] 99 4 (10^21) := by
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
  have en : n = 81*5^e1*41^e2*47^e3*97^e4*p^a*q^b*r^c*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH97 e1 e2 e3 e4 a b c k p q r s P Q R S oP oQ oR oS hp hq hr hs he1 he2 he3 he4
    ha hb hc hk top hw hdd


private lemma noprime (x : ℕ) (h1 : 49 ≤ x) (h2 : x < 99) (hp : x.Prime) (e53 : ¬x = 53) (e59 : ¬x = 59) (e61 : ¬x = 61) (e67 : ¬x = 67) (e71 : ¬x = 71) (e73 : ¬x = 73) (e79 : ¬x = 79) (e83 : ¬x = 83) (e89 : ¬x = 89) (e97 : ¬x = 97) : False := by
  interval_cases x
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


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hyp
  obtain ⟨h61, h67, h73, h99⟩ := hyp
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
  by_cases hbig : 99 ≤ x
  · refine h99 [(3,4),(5,e1),(41,e2),(47,e3)] [(x,c),(p,a),(q,b),(r,g),(s,k)] ⟨hs0, ?_, rfl⟩ hpw top hw hdd
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨hbig, x2, XP, oX, hc, hp, p2', P, oP, ha, hq, q2, Q, oQ, hb, hr, r2, R, oR, hg, hs, s2, S, oS, hk, trivial⟩
  have hlt : x < 99 := by omega
  by_cases e53 : x = 53
  · subst e53
    refine caseH53 [(3,4),(5,e1),(41,e2),(47,e3),(53,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e59 : x = 59
  · subst e59
    refine caseH59 [(3,4),(5,e1),(41,e2),(47,e3),(59,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e61 : x = 61
  · subst e61
    refine h61 [(3,4),(5,e1),(41,e2),(47,e3),(61,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e67 : x = 67
  · subst e67
    refine h67 [(3,4),(5,e1),(41,e2),(47,e3),(67,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e71 : x = 71
  · subst e71
    refine caseH71 [(3,4),(5,e1),(41,e2),(47,e3),(71,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e73 : x = 73
  · subst e73
    refine h73 [(3,4),(5,e1),(41,e2),(47,e3),(73,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e79 : x = 79
  · subst e79
    refine caseH79 [(3,4),(5,e1),(41,e2),(47,e3),(79,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e83 : x = 83
  · subst e83
    refine caseH83 [(3,4),(5,e1),(41,e2),(47,e3),(83,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e89 : x = 89
  · subst e89
    refine caseH89 [(3,4),(5,e1),(41,e2),(47,e3),(89,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  by_cases e97 : x = 97
  · subst e97
    refine caseH97 [(3,4),(5,e1),(41,e2),(47,e3),(97,c)] [(p,a),(q,b),(r,g),(s,k)] ⟨?_, ?_, rfl⟩ hpw top hw hdd
    · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨by norm_num, rfl, he1, fun h => absurd h (by decide)⟩
        (.cons ⟨by norm_num, rfl, he2, fun h => absurd h (by decide)⟩ (.cons ⟨by norm_num, rfl, he3, fun h => absurd h (by decide)⟩
        (.cons ⟨XP, rfl, hc, fun h => absurd h (by decide)⟩ .nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨by omega, by omega, P, oP, ha, hq, by omega, Q, oQ, hb, hr, by omega, R, oR, hg, hs, by omega, S, oS, hk, trivial⟩
  exact noprime x hx hlt XP e53 e59 e61 e67 e71 e73 e79 e83 e89 e97
