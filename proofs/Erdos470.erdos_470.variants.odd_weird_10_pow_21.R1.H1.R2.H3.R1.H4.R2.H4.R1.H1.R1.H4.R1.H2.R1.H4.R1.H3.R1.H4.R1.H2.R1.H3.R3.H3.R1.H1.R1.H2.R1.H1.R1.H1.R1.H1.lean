import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1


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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 41 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 42*L ≤ 40*S)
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
        have m_le : B*M + 42*L ≤ 40*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (42*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 42*L)*M = B*M + 42*L*M := by ring
          have : 40*S*M = 40*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 41*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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



private def start : Finset ℕ := {45,29,27,25,15,9,5,3,1}
private lemma initial : band start 23 := by
  intro i lo hi
  change i+23 ≤ 159 at hi
  have u : i ≤ 136 := by omega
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
  · exact ⟨{1,3,5,25,29},by decide,by decide⟩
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
  · exact ⟨{5,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,29},by decide,by decide⟩
  · exact ⟨{1,9,25,27,29},by decide,by decide⟩
  · exact ⟨{5,15,27,45},by decide,by decide⟩
  · exact ⟨{3,9,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,29},by decide,by decide⟩
  · exact ⟨{5,9,25,27,29},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,29},by decide,by decide⟩
  · exact ⟨{1,15,25,27,29},by decide,by decide⟩
  · exact ⟨{3,5,9,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,29},by decide,by decide⟩
  · exact ⟨{5,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,29},by decide,by decide⟩
  · exact ⟨{1,3,5,9,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,29,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,27,29,45},by decide,by decide⟩
  · exact ⟨{1,3,5,25,27,29,45},by decide,by decide⟩
  · exact ⟨{1,9,25,27,29,45},by decide,by decide⟩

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

/-! ## congruence filter: 3, 11, 13, 67 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 3 != 0 && x % 11 != 0 && x % 13 != 0 && x % 67 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 28743 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 2 ∨ E = 10) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## numbers ≥ 33 coprime to the product of the odd primes 5..31 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) :
    Nat.gcd p 33426748355 = 1 := by
  have e : PL.prod = 33426748355 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 33 := by decide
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
      else (Nat.gcd p 33426748355 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 33 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 33426748355 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 33 ≤ y → Cover Bd c sc j k cap y := by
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
  decide (2*c ≤ sc) || (chkE Bd c sc p0 2 && chkE Bd c sc p0 10)

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 33 ≤ p0 → 0 < c → 28743 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 2 ∨ E = 10) : Good Bd E 0 (leafB Bd) := by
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
  rcases hs with hs | ⟨h2, h10⟩
  · omega
  · rcases hE with rfl | rfl
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h2
    · exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h10

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 10)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 33 ≤ p0) (cpos : 0 < c) (dc : 28743 ∣ c) (cop : Nat.Coprime c R)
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
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by rcases hE with h|h <;> omega) Ypos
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

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 2 ∨ E = 10)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 33 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 33 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 2 ∨ E = 10) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## boxes [3^4, 5^(≥2), 29, Q^(≥1) (, Q2^(≥1))] + free primes -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private lemma sig81 : sig 81 = 121 := by decide
private lemma sig25 : sig 25 = 31 := by decide


/-! ### box 1: [3^4, 5^(≥2), 29, 31^(≥1)] + 5 free primes ≥ 49 -/

private def chainB1 : List ℕ := [1,3,5,9,15,25,27,29,31,45,75,81,87,93,135,145,155,225,261,279,405,435,465,675,725,775,783,837,899,1305,1395,2025,2175,2325,2349,2511,2697,3915,4185,4495,6525,6975,8091,11745,12555,13485,19575,20925,22475,24273,40455,58725,62775,67425,72819,121365,202275,364095,606825]

private lemma certB1 : testChain 1820475 27 23 1780485 0 0 chainB1 = true := by decide +kernel

private lemma sigB1 : sig 1820475 = 3600960 := by
  change sig (81*25*29*31) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 31)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 31)]

set_option maxHeartbeats 4000000 in
private lemma boxH1 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*31^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 31^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*31^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 1820475 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 1820475 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 64400 := by
    by_contra hc
    push Not at hc
    have k1 : 49*51*53*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 1820475*(49*51*53*t)*t ≤ 1820475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 1820475*(49*51*53*64401)*64401 ≤ 1820475*(49*51*53*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 7284585 ≤ M := by
    have : 49*51*53*55 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 1780485*M := by
    by_contra hc
    push Not at hc
    have k1 : 1780485*7284585 ≤ 1780485*M := Nat.mul_le_mul_left _ M3
    have k2 : 563917144507 ≤ s := by omega
    have k3 : 1820475 * 7284585 * 563917144507 ≤ 1820475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 64400 M := by
    have p' : p ≤ 64400 := by omega
    have q' : q ≤ 64400 := by omega
    have r' : r ≤ 64400 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 57) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (1820475 * M) s := by
    change Nat.Coprime (3^4*5^2*29*31 * (5^a'*31^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 31 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (1820475 * M) := (show Odd 1820475 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(1820475*M*s^h)+E = sig (1820475*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 1820475*M*s^h = 29 * (62775*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (62775*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (1820475*M*s^h) = 30 * sig (62775*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 1820475*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 1820475) (K := 27) (L := 23) (S := 1780485) (W := 64400)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB1])
    (by norm_num) (by norm_num) big chainB1 certB1 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH1 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(31,1,false)] 49 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*31^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH1 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 2: [3^4, 5^(≥2), 29, 31^(≥1), 37^(≥1)] + 4 free primes ≥ 39 -/

private def chainB2 : List ℕ := [1,3,5,9,15,25,27,29,31,37,45,75,81,87,93,111,135,145,155,185,225,261,279,333,405,435,465,555,675,725,775,783,837,899,925,999,1073,1147,1305,1395,1665,2025,2175,2325,2349,2511,2697,2775,2997,3219,3441,3915,4185,4495,4995,5365,5735,6525,6975,8091,8325,9657,10323,11745,12555,13485,14985,16095,17205,19575,20925,22475,24273,24975,26825,28675,28971,30969,33263,40455,48285,51615,58725,62775,67425,72819,74925,80475,86025,86913,92907,99789,121365,144855,154845,166315,202275,241425,258075,299367,364095,434565,464535,498945,606825,724275,774225,831575,898101,1496835,1820475,2172825,2322675,2494725,2694303,4490505,7484175,13471515,22452525]

private lemma certB2 : testChain 67357575 27 23 69478905 0 0 chainB2 = true := by decide +kernel

private lemma sigB2 : sig 67357575 = 136836480 := by
  change sig (81*25*29*31*37) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29*31) 37)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 31)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 31), sig_prime (by norm_num : Nat.Prime 37)]

set_option maxHeartbeats 4000000 in
private lemma boxH2 (a c0 c1 p q t s e f k h : ℕ) (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oSp : Odd s) (hp : 39 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*31^c0*37^c1*p^e*q^f*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  obtain ⟨c1',rfl⟩ : ∃ c1', c1 = c1'+1 := ⟨c1-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 31^c0' := Nat.one_le_pow _ _ (by norm_num)
  have hc11 : 1 ≤ 37^c1' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*31^c0'*37^c1'*p^e*q^f*t^k with hM
  have en : n = 67357575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hc11) hpe) hqf) htk
    simpa [hM] using this
  have top' : 67357575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 96356 := by
    by_contra hc
    push Not at hc
    have k1 : 39*41*t ≤ p*q*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (hp) (by omega))
    have k2 : 67357575*(39*41*t)*t ≤ 67357575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 67357575*(39*41*96357)*96357 ≤ 67357575*(39*41*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 68757 ≤ M := by
    have : 39*41*43 ≤ p*q*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 69478905*M := by
    by_contra hc
    push Not at hc
    have k1 : 69478905*68757 ≤ 69478905*M := Nat.mul_le_mul_left _ M3
    have k2 : 207702655262 ≤ s := by omega
    have k3 : 67357575 * 68757 * 207702655262 ≤ 67357575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 96356 M := by
    have p' : p ≤ 96356 := by omega
    have q' : q ≤ 96356 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr (by norm_num) (by norm_num) c1')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 45) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (67357575 * M) s := by
    change Nat.Coprime (3^4*5^2*29*31*37 * (5^a'*31^c0'*37^c1'*p^e*q^f*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 37 by decide).pow).mul oP.pow).mul oQ.pow).mul oT.pow
  have oddm : Odd (67357575 * M) := (show Odd 67357575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(67357575*M*s^h)+E = sig (67357575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 67357575*M*s^h = 29 * (2322675*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (2322675*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (67357575*M*s^h) = 30 * sig (2322675*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 67357575*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 67357575) (K := 27) (L := 23) (S := 69478905) (W := 96356)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB2])
    (by norm_num) (by norm_num) big chainB2 certB2 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH2 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(31,1,false),(37,1,false)] 39 4 (10^21) := by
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
  obtain ⟨⟨t,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*31^e3*37^e4*p^a*q^b*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH2 e1 e3 e4 p q t s a b d k P Q T S oP oQ oT oS hp hq ht hs he1 he3 he4
    ha hb hd hk top hw hdd

/-! ### box 3: [3^4, 5^(≥2), 29, 31^(≥1), 41^(≥1)] + 4 free primes ≥ 43 -/

private def chainB3 : List ℕ := [1,3,5,9,15,25,27,29,31,41,45,75,81,87,93,123,135,145,155,205,225,261,279,369,405,435,465,615,675,725,775,783,837,899,1025,1107,1189,1271,1305,1395,1845,2025,2175,2325,2349,2511,2697,3075,3321,3567,3813,3915,4185,4495,5535,5945,6355,6525,6975,8091,9225,10701,11439,11745,12555,13485,16605,17835,19065,19575,20925,22475,24273,27675,29725,31775,32103,34317,36859,40455,53505,57195,58725,62775,67425,72819,83025,89175,95325,96309,102951,110577,121365,160515,171585,184295,202275,267525,285975,331731,364095,481545,514755,552885,606825,802575,857925,921475,995193,1658655,1820475,2407725,2573775,2764425,2985579,4975965,8293275,14927895,24879825]

private lemma certB3 : testChain 74639475 27 23 76600845 0 0 chainB3 = true := by decide +kernel

private lemma sigB3 : sig 74639475 = 151240320 := by
  change sig (81*25*29*31*41) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29*31) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 31)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 31), sig_prime (by norm_num : Nat.Prime 41)]

set_option maxHeartbeats 4000000 in
private lemma boxH3 (a c0 c1 p q t s e f k h : ℕ) (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oSp : Odd s) (hp : 43 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*31^c0*41^c1*p^e*q^f*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  obtain ⟨c1',rfl⟩ : ∃ c1', c1 = c1'+1 := ⟨c1-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 31^c0' := Nat.one_le_pow _ _ (by norm_num)
  have hc11 : 1 ≤ 41^c1' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*31^c0'*41^c1'*p^e*q^f*t^k with hM
  have en : n = 74639475 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hc11) hpe) hqf) htk
    simpa [hM] using this
  have top' : 74639475 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 83209 := by
    by_contra hc
    push Not at hc
    have k1 : 43*45*t ≤ p*q*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (hp) (by omega))
    have k2 : 74639475*(43*45*t)*t ≤ 74639475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 74639475*(43*45*83210)*83210 ≤ 74639475*(43*45*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 90945 ≤ M := by
    have : 43*45*47 ≤ p*q*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 76600845*M := by
    by_contra hc
    push Not at hc
    have k1 : 76600845*90945 ≤ 76600845*M := Nat.mul_le_mul_left _ M3
    have k2 : 302889732542 ≤ s := by omega
    have k3 : 74639475 * 90945 * 302889732542 ≤ 74639475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 83209 M := by
    have p' : p ≤ 83209 := by omega
    have q' : q ≤ 83209 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr (by norm_num) (by norm_num) c1')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 49) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (74639475 * M) s := by
    change Nat.Coprime (3^4*5^2*29*31*41 * (5^a'*31^c0'*41^c1'*p^e*q^f*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 41 by decide).pow).mul oP.pow).mul oQ.pow).mul oT.pow
  have oddm : Odd (74639475 * M) := (show Odd 74639475 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(74639475*M*s^h)+E = sig (74639475*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 74639475*M*s^h = 29 * (2573775*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (2573775*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (74639475*M*s^h) = 30 * sig (2573775*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 74639475*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 74639475) (K := 27) (L := 23) (S := 76600845) (W := 83209)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB3])
    (by norm_num) (by norm_num) big chainB3 certB3 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH3 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(31,1,false),(41,1,false)] 43 4 (10^21) := by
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
  obtain ⟨⟨t,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*31^e3*41^e4*p^a*q^b*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH3 e1 e3 e4 p q t s a b d k P Q T S oP oQ oT oS hp hq ht hs he1 he3 he4
    ha hb hd hk top hw hdd

/-! ### box 4: [3^4, 5^(≥2), 29, 31^(≥1), 43^(≥1)] + 4 free primes ≥ 45 -/

private def chainB4 : List ℕ := [1,3,5,9,15,25,27,29,31,43,45,75,81,87,93,129,135,145,155,215,225,261,279,387,405,435,465,645,675,725,775,783,837,899,1075,1161,1247,1305,1333,1395,1935,2025,2175,2325,2349,2511,2697,3225,3483,3741,3915,3999,4185,4495,5805,6235,6525,6665,6975,8091,9675,11223,11745,11997,12555,13485,17415,18705,19575,19995,20925,22475,24273,29025,31175,33325,33669,35991,38657,40455,56115,58725,59985,62775,67425,72819,87075,93525,99975,101007,107973,115971,121365,168345,179955,193285,202275,280575,299925,347913,364095,505035,539865,579855,606825,841725,899775,966425,1043739,1739565,1820475,2525175,2699325,2899275,3131217,5218695,8697825,15656085,26093475]

private lemma certB4 : testChain 78280425 27 23 80161815 0 0 chainB4 = true := by decide +kernel

private lemma sigB4 : sig 78280425 = 158442240 := by
  change sig (81*25*29*31*43) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29*31) 43)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 31)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 31), sig_prime (by norm_num : Nat.Prime 43)]

set_option maxHeartbeats 4000000 in
private lemma boxH4 (a c0 c1 p q t s e f k h : ℕ) (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oSp : Odd s) (hp : 45 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*31^c0*43^c1*p^e*q^f*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  obtain ⟨c1',rfl⟩ : ∃ c1', c1 = c1'+1 := ⟨c1-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 31^c0' := Nat.one_le_pow _ _ (by norm_num)
  have hc11 : 1 ≤ 43^c1' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*31^c0'*43^c1'*p^e*q^f*t^k with hM
  have en : n = 78280425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hc11) hpe) hqf) htk
    simpa [hM] using this
  have top' : 78280425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 77717 := by
    by_contra hc
    push Not at hc
    have k1 : 45*47*t ≤ p*q*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (hp) (by omega))
    have k2 : 78280425*(45*47*t)*t ≤ 78280425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 78280425*(45*47*77718)*77718 ≤ 78280425*(45*47*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 103635 ≤ M := by
    have : 45*47*49 ≤ p*q*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 80161815*M := by
    by_contra hc
    push Not at hc
    have k1 : 80161815*103635 ≤ 80161815*M := Nat.mul_le_mul_left _ M3
    have k2 : 361198682499 ≤ s := by omega
    have k3 : 78280425 * 103635 * 361198682499 ≤ 78280425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 77717 M := by
    have p' : p ≤ 77717 := by omega
    have q' : q ≤ 77717 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr (by norm_num) (by norm_num) c1')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 51) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (78280425 * M) s := by
    change Nat.Coprime (3^4*5^2*29*31*43 * (5^a'*31^c0'*43^c1'*p^e*q^f*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 43 by decide).pow).mul oP.pow).mul oQ.pow).mul oT.pow
  have oddm : Odd (78280425 * M) := (show Odd 78280425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(78280425*M*s^h)+E = sig (78280425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 78280425*M*s^h = 29 * (2699325*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (2699325*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (78280425*M*s^h) = 30 * sig (2699325*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 78280425*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 78280425) (K := 27) (L := 23) (S := 80161815) (W := 77717)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB4])
    (by norm_num) (by norm_num) big chainB4 certB4 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH4 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(31,1,false),(43,1,false)] 45 4 (10^21) := by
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
  obtain ⟨⟨t,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*31^e3*43^e4*p^a*q^b*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH4 e1 e3 e4 p q t s a b d k P Q T S oP oQ oT oS hp hq ht hs he1 he3 he4
    ha hb hd hk top hw hdd

/-! ### box 5: [3^4, 5^(≥2), 29, 31^(≥1), 47^(≥1)] + 4 free primes ≥ 49 -/

private def chainB5 : List ℕ := [1,3,5,9,15,25,27,29,31,45,47,75,81,87,93,135,141,145,155,225,235,261,279,405,423,435,465,675,705,725,775,783,837,899,1175,1269,1305,1363,1395,1457,2025,2115,2175,2325,2349,2511,2697,3525,3807,3915,4089,4185,4371,4495,6345,6525,6815,6975,7285,8091,10575,11745,12267,12555,13113,13485,19035,19575,20445,20925,21855,22475,24273,31725,34075,36425,36801,39339,40455,42253,58725,61335,62775,65565,67425,72819,95175,102225,109275,110403,118017,121365,126759,184005,196695,202275,211265,306675,327825,364095,380277,552015,590085,606825,633795,920025,983475,1056325,1140831,1820475,1901385,2760075,2950425,3168975,3422493,5704155,9506925,17112465,28520775]

private lemma certB5 : testChain 85562325 27 23 87283755 0 0 chainB5 = true := by decide +kernel

private lemma sigB5 : sig 85562325 = 172846080 := by
  change sig (81*25*29*31*47) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29*31) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 31)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 31), sig_prime (by norm_num : Nat.Prime 47)]

set_option maxHeartbeats 4000000 in
private lemma boxH5 (a c0 c1 p q t s e f k h : ℕ) (P : p.Prime) (Q : q.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oT : Odd t) (oSp : Odd s) (hp : 49 ≤ p) (hq : p+2 ≤ q) (ht : q+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*31^c0*47^c1*p^e*q^f*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  obtain ⟨c1',rfl⟩ : ∃ c1', c1 = c1'+1 := ⟨c1-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 31^c0' := Nat.one_le_pow _ _ (by norm_num)
  have hc11 : 1 ≤ 47^c1' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*31^c0'*47^c1'*p^e*q^f*t^k with hM
  have en : n = 85562325 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hc11) hpe) hqf) htk
    simpa [hM] using this
  have top' : 85562325 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 68387 := by
    by_contra hc
    push Not at hc
    have k1 : 49*51*t ≤ p*q*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (hp) (by omega))
    have k2 : 85562325*(49*51*t)*t ≤ 85562325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 85562325*(49*51*68388)*68388 ≤ 85562325*(49*51*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 132447 ≤ M := by
    have : 49*51*53 ≤ p*q*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 87283755*M := by
    by_contra hc
    push Not at hc
    have k1 : 87283755*132447 ≤ 87283755*M := Nat.mul_le_mul_left _ M3
    have k2 : 502629195584 ≤ s := by omega
    have k3 : 85562325 * 132447 * 502629195584 ≤ 85562325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 68387 M := by
    have p' : p ≤ 68387 := by omega
    have q' : q ≤ 68387 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr (by norm_num) (by norm_num) c1')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 55) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (85562325 * M) s := by
    change Nat.Coprime (3^4*5^2*29*31*47 * (5^a'*31^c0'*47^c1'*p^e*q^f*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 47 by decide).pow).mul oP.pow).mul oQ.pow).mul oT.pow
  have oddm : Odd (85562325 * M) := (show Odd 85562325 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(85562325*M*s^h)+E = sig (85562325*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 85562325*M*s^h = 29 * (2950425*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (2950425*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (85562325*M*s^h) = 30 * sig (2950425*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 85562325*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 85562325) (K := 27) (L := 23) (S := 87283755) (W := 68387)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB5])
    (by norm_num) (by norm_num) big chainB5 certB5 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH5 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(31,1,false),(47,1,false)] 49 4 (10^21) := by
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
  obtain ⟨⟨t,d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,k⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*31^e3*47^e4*p^a*q^b*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH5 e1 e3 e4 p q t s a b d k P Q T S oP oQ oT oS hp hq ht hs he1 he3 he4
    ha hb hd hk top hw hdd

/-! ### box 6: [3^4, 5^(≥2), 29, 37^(≥1)] + 5 free primes ≥ 41 -/

private def chainB6 : List ℕ := [1,3,5,9,15,25,27,29,37,45,75,81,87,111,135,145,185,225,261,333,405,435,555,675,725,783,925,999,1073,1305,1665,2025,2175,2349,2775,2997,3219,3915,4995,5365,6525,8325,9657,11745,14985,16095,19575,24975,26825,28971,48285,58725,74925,80475,86913,144855,241425,434565,724275]

private lemma certB6 : testChain 2172825 27 23 2103315 0 0 chainB6 = true := by decide +kernel

private lemma sigB6 : sig 2172825 = 4276140 := by
  change sig (81*25*29*37) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 37)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 37)]

set_option maxHeartbeats 4000000 in
private lemma boxH6 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 41 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*37^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 37^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*37^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 2172825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 2172825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 76164 := by
    by_contra hc
    push Not at hc
    have k1 : 41*43*45*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 2172825*(41*43*45*t)*t ≤ 2172825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 2172825*(41*43*45*76165)*76165 ≤ 2172825*(41*43*45*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 3728745 ≤ M := by
    have : 41*43*45*47 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 2103315*M := by
    by_contra hc
    push Not at hc
    have k1 : 2103315*3728745 ≤ 2103315*M := Nat.mul_le_mul_left _ M3
    have k2 : 340988056070 ≤ s := by omega
    have k3 : 2172825 * 3728745 * 340988056070 ≤ 2172825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 76164 M := by
    have p' : p ≤ 76164 := by omega
    have q' : q ≤ 76164 := by omega
    have r' : r ≤ 76164 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 49) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (2172825 * M) s := by
    change Nat.Coprime (3^4*5^2*29*37 * (5^a'*37^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 37 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (2172825 * M) := (show Odd 2172825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(2172825*M*s^h)+E = sig (2172825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 2172825*M*s^h = 29 * (74925*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (74925*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (2172825*M*s^h) = 30 * sig (74925*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 2172825*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 2172825) (K := 27) (L := 23) (S := 2103315) (W := 76164)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB6])
    (by norm_num) (by norm_num) big chainB6 certB6 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH6 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(37,1,false)] 39 5 (10^21) := by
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
  replace hp : 41 ≤ p := by
    by_contra hc
    interval_cases p <;> norm_num at P
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*37^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH6 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 7: [3^4, 5^(≥2), 29, 41^(≥1)] + 5 free primes ≥ 43 -/

private def chainB7 : List ℕ := [1,3,5,9,15,25,27,29,41,45,75,81,87,123,135,145,205,225,261,369,405,435,615,675,725,783,1025,1107,1189,1305,1845,2025,2175,2349,3075,3321,3567,3915,5535,5945,6525,9225,10701,11745,16605,17835,19575,27675,29725,32103,53505,58725,83025,89175,96309,160515,267525,481545,802575]

private lemma certB7 : testChain 2407725 27 23 2318535 0 0 chainB7 = true := by decide +kernel

private lemma sigB7 : sig 2407725 = 4726260 := by
  change sig (81*25*29*41) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 41)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 41)]

set_option maxHeartbeats 4000000 in
private lemma boxH7 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 43 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*41^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 41^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*41^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 2407725 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 2407725 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 67578 := by
    by_contra hc
    push Not at hc
    have k1 : 43*45*47*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 2407725*(43*45*47*t)*t ≤ 2407725 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 2407725*(43*45*47*67579)*67579 ≤ 2407725*(43*45*47*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 4456305 ≤ M := by
    have : 43*45*47*49 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 2318535*M := by
    by_contra hc
    push Not at hc
    have k1 : 2318535*4456305 ≤ 2318535*M := Nat.mul_le_mul_left _ M3
    have k2 : 449221700570 ≤ s := by omega
    have k3 : 2407725 * 4456305 * 449221700570 ≤ 2407725 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 67578 M := by
    have p' : p ≤ 67578 := by omega
    have q' : q ≤ 67578 := by omega
    have r' : r ≤ 67578 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 51) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (2407725 * M) s := by
    change Nat.Coprime (3^4*5^2*29*41 * (5^a'*41^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 41 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (2407725 * M) := (show Odd 2407725 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(2407725*M*s^h)+E = sig (2407725*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 2407725*M*s^h = 29 * (83025*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (83025*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (2407725*M*s^h) = 30 * sig (83025*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 2407725*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 2407725) (K := 27) (L := 23) (S := 2318535) (W := 67578)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB7])
    (by norm_num) (by norm_num) big chainB7 certB7 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH7 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(41,1,false)] 43 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*41^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH7 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 8: [3^4, 5^(≥2), 29, 43^(≥1)] + 5 free primes ≥ 45 -/

private def chainB8 : List ℕ := [1,3,5,9,15,25,27,29,43,45,75,81,87,129,135,145,215,225,261,387,405,435,645,675,725,783,1075,1161,1247,1305,1935,2025,2175,2349,3225,3483,3741,3915,5805,6235,6525,9675,11223,11745,17415,18705,19575,29025,31175,33669,56115,58725,87075,93525,101007,168345,280575,505035,841725]

private lemma certB8 : testChain 2525175 27 23 2426145 0 0 chainB8 = true := by decide +kernel

private lemma sigB8 : sig 2525175 = 4951320 := by
  change sig (81*25*29*43) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 43)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 43)]

set_option maxHeartbeats 4000000 in
private lemma boxH8 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 45 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*43^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 43^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*43^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 2525175 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 2525175 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 61816 := by
    by_contra hc
    push Not at hc
    have k1 : 45*47*49*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 2525175*(45*47*49*t)*t ≤ 2525175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 2525175*(45*47*49*61817)*61817 ≤ 2525175*(45*47*49*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 5285385 ≤ M := by
    have : 45*47*49*51 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 2426145*M := by
    by_contra hc
    push Not at hc
    have k1 : 2426145*5285385 ≤ 2426145*M := Nat.mul_le_mul_left _ M3
    have k2 : 557526538729 ≤ s := by omega
    have k3 : 2525175 * 5285385 * 557526538729 ≤ 2525175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 61816 M := by
    have p' : p ≤ 61816 := by omega
    have q' : q ≤ 61816 := by omega
    have r' : r ≤ 61816 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 53) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (2525175 * M) s := by
    change Nat.Coprime (3^4*5^2*29*43 * (5^a'*43^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 43 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (2525175 * M) := (show Odd 2525175 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(2525175*M*s^h)+E = sig (2525175*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 2525175*M*s^h = 29 * (87075*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (87075*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (2525175*M*s^h) = 30 * sig (87075*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 2525175*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 2525175) (K := 27) (L := 23) (S := 2426145) (W := 61816)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB8])
    (by norm_num) (by norm_num) big chainB8 certB8 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH8 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(43,1,false)] 45 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*43^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH8 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 9: [3^4, 5^(≥2), 29, 47^(≥1)] + 5 free primes ≥ 49 -/

private def chainB9 : List ℕ := [1,3,5,9,15,25,27,29,45,47,75,81,87,135,141,145,225,235,261,405,423,435,675,705,725,783,1175,1269,1305,1363,2025,2115,2175,2349,3525,3807,3915,4089,6345,6525,6815,10575,11745,12267,19035,19575,20445,31725,34075,36801,58725,61335,95175,102225,110403,184005,306675,552015,920025]

private lemma certB9 : testChain 2760075 27 23 2641365 0 0 chainB9 = true := by decide +kernel

private lemma sigB9 : sig 2760075 = 5401440 := by
  change sig (81*25*29*47) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 47)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 47)]

set_option maxHeartbeats 4000000 in
private lemma boxH9 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*47^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 47^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*47^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 2760075 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 2760075 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 52302 := by
    by_contra hc
    push Not at hc
    have k1 : 49*51*53*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 2760075*(49*51*53*t)*t ≤ 2760075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 2760075*(49*51*53*52303)*52303 ≤ 2760075*(49*51*53*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 7284585 ≤ M := by
    have : 49*51*53*55 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 2641365*M := by
    by_contra hc
    push Not at hc
    have k1 : 2641365*7284585 ≤ 2641365*M := Nat.mul_le_mul_left _ M3
    have k2 : 836575993846 ≤ s := by omega
    have k3 : 2760075 * 7284585 * 836575993846 ≤ 2760075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 52302 M := by
    have p' : p ≤ 52302 := by omega
    have q' : q ≤ 52302 := by omega
    have r' : r ≤ 52302 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 57) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (2760075 * M) s := by
    change Nat.Coprime (3^4*5^2*29*47 * (5^a'*47^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 47 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (2760075 * M) := (show Odd 2760075 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(2760075*M*s^h)+E = sig (2760075*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 2760075*M*s^h = 29 * (95175*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (95175*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (2760075*M*s^h) = 30 * sig (95175*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 2760075*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 2760075) (K := 27) (L := 23) (S := 2641365) (W := 52302)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB9])
    (by norm_num) (by norm_num) big chainB9 certB9 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH9 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(47,1,false)] 49 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*47^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH9 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 10: [3^4, 5^(≥2), 29, 53^(≥1)] + 5 free primes ≥ 55 -/

private def chainB10 : List ℕ := [1,3,5,9,15,25,27,29,45,53,75,81,87,135,145,159,225,261,265,405,435,477,675,725,783,795,1305,1325,1431,1537,2025,2175,2349,2385,3915,3975,4293,4611,6525,7155,7685,11745,11925,13833,19575,21465,23055,35775,38425,41499,58725,69165,107325,115275,124497,207495,345825,622485,1037475]

private lemma certB10 : testChain 3112425 27 23 2964195 0 0 chainB10 = true := by decide +kernel

private lemma sigB10 : sig 3112425 = 6076620 := by
  change sig (81*25*29*53) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 53)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 53)]

set_option maxHeartbeats 4000000 in
private lemma boxH10 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*53^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 53^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*53^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 3112425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 3112425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 41677 := by
    by_contra hc
    push Not at hc
    have k1 : 55*57*59*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 3112425*(55*57*59*t)*t ≤ 3112425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 3112425*(55*57*59*41678)*41678 ≤ 3112425*(55*57*59*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 11282865 ≤ M := by
    have : 55*57*59*61 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 2964195*M := by
    by_contra hc
    push Not at hc
    have k1 : 2964195*11282865 ≤ 2964195*M := Nat.mul_le_mul_left _ M3
    have k2 : 1454113566027 ≤ s := by omega
    have k3 : 3112425 * 11282865 * 1454113566027 ≤ 3112425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 41677 M := by
    have p' : p ≤ 41677 := by omega
    have q' : q ≤ 41677 := by omega
    have r' : r ≤ 41677 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 63) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (3112425 * M) s := by
    change Nat.Coprime (3^4*5^2*29*53 * (5^a'*53^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 53 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (3112425 * M) := (show Odd 3112425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(3112425*M*s^h)+E = sig (3112425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 3112425*M*s^h = 29 * (107325*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (107325*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (3112425*M*s^h) = 30 * sig (107325*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 3112425*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 3112425) (K := 27) (L := 23) (S := 2964195) (W := 41677)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB10])
    (by norm_num) (by norm_num) big chainB10 certB10 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH10 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(53,1,false)] 55 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*53^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH10 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 11: [3^4, 5^(≥2), 29, 59^(≥1)] + 5 free primes ≥ 61 -/

private def chainB11 : List ℕ := [1,3,5,9,15,25,27,29,45,59,75,81,87,135,145,177,225,261,295,405,435,531,675,725,783,885,1305,1475,1593,1711,2025,2175,2349,2655,3915,4425,4779,5133,6525,7965,8555,11745,13275,15399,19575,23895,25665,39825,42775,46197,58725,76995,119475,128325,138591,230985,384975,692955,1154925]

private lemma certB11 : testChain 3464775 27 23 3287025 0 0 chainB11 = true := by decide +kernel

private lemma sigB11 : sig 3464775 = 6751800 := by
  change sig (81*25*29*59) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 59)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 59)]

set_option maxHeartbeats 4000000 in
private lemma boxH11 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*59^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 59^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*59^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 3464775 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 3464775 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 33991 := by
    by_contra hc
    push Not at hc
    have k1 : 61*63*65*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 3464775*(61*63*65*t)*t ≤ 3464775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 3464775*(61*63*65*33992)*33992 ≤ 3464775*(61*63*65*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 16736265 ≤ M := by
    have : 61*63*65*67 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 3287025*M := by
    by_contra hc
    push Not at hc
    have k1 : 3287025*16736265 ≤ 3287025*M := Nat.mul_le_mul_left _ M3
    have k2 : 2391848759199 ≤ s := by omega
    have k3 : 3464775 * 16736265 * 2391848759199 ≤ 3464775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 33991 M := by
    have p' : p ≤ 33991 := by omega
    have q' : q ≤ 33991 := by omega
    have r' : r ≤ 33991 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 69) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (3464775 * M) s := by
    change Nat.Coprime (3^4*5^2*29*59 * (5^a'*59^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 59 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (3464775 * M) := (show Odd 3464775 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(3464775*M*s^h)+E = sig (3464775*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 3464775*M*s^h = 29 * (119475*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (119475*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (3464775*M*s^h) = 30 * sig (119475*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 3464775*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 3464775) (K := 27) (L := 23) (S := 3287025) (W := 33991)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB11])
    (by norm_num) (by norm_num) big chainB11 certB11 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH11 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(59,1,false)] 61 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*59^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH11 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 12: [3^4, 5^(≥2), 29, 61^(≥1)] + 5 free primes ≥ 63 -/

private def chainB12 : List ℕ := [1,3,5,9,15,25,27,29,45,61,75,81,87,135,145,183,225,261,305,405,435,549,675,725,783,915,1305,1525,1647,1769,2025,2175,2349,2745,3915,4575,4941,5307,6525,8235,8845,11745,13725,15921,19575,24705,26535,41175,44225,47763,58725,79605,123525,132675,143289,238815,398025,716445,1194075]

private lemma certB12 : testChain 3582225 27 23 3394635 0 0 chainB12 = true := by decide +kernel

private lemma sigB12 : sig 3582225 = 6976860 := by
  change sig (81*25*29*61) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 61)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 61)]

set_option maxHeartbeats 4000000 in
private lemma boxH12 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 63 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*61^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 61^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*61^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 3582225 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 3582225 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 31897 := by
    by_contra hc
    push Not at hc
    have k1 : 63*65*67*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 3582225*(63*65*67*t)*t ≤ 3582225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 3582225*(63*65*67*31898)*31898 ≤ 3582225*(63*65*67*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 18931185 ≤ M := by
    have : 63*65*67*69 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 3394635*M := by
    by_contra hc
    push Not at hc
    have k1 : 3394635*18931185 ≤ 3394635*M := Nat.mul_le_mul_left _ M3
    have k2 : 2794107095323 ≤ s := by omega
    have k3 : 3582225 * 18931185 * 2794107095323 ≤ 3582225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 31897 M := by
    have p' : p ≤ 31897 := by omega
    have q' : q ≤ 31897 := by omega
    have r' : r ≤ 31897 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 71) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (3582225 * M) s := by
    change Nat.Coprime (3^4*5^2*29*61 * (5^a'*61^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 61 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (3582225 * M) := (show Odd 3582225 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(3582225*M*s^h)+E = sig (3582225*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 3582225*M*s^h = 29 * (123525*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (123525*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (3582225*M*s^h) = 30 * sig (123525*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 3582225*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 3582225) (K := 27) (L := 23) (S := 3394635) (W := 31897)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB12])
    (by norm_num) (by norm_num) big chainB12 certB12 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH12 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(61,1,false)] 63 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*61^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH12 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 13: [3^4, 5^(≥2), 29, 67^(≥1)] + 5 free primes ≥ 69 -/

private def chainB13 : List ℕ := [1,3,5,9,15,25,27,29,45,67,75,81,87,135,145,201,225,261,335,405,435,603,675,725,783,1005,1305,1675,1809,1943,2025,2175,2349,3015,3915,5025,5427,5829,6525,9045,9715,11745,15075,17487,19575,27135,29145,45225,48575,52461,58725,87435,135675,145725,157383,262305,437175,786915,1311525]

private lemma certB13 : testChain 3934575 27 23 3717465 0 0 chainB13 = true := by decide +kernel

private lemma sigB13 : sig 3934575 = 7652040 := by
  change sig (81*25*29*67) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 67)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 67)]

set_option maxHeartbeats 4000000 in
private lemma boxH13 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 69 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*67^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 67^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*67^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 3934575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 3934575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 26658 := by
    by_contra hc
    push Not at hc
    have k1 : 69*71*73*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 3934575*(69*71*73*t)*t ≤ 3934575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 3934575*(69*71*73*26659)*26659 ≤ 3934575*(69*71*73*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 26822025 ≤ M := by
    have : 69*71*73*75 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 3717465*M := by
    by_contra hc
    push Not at hc
    have k1 : 3717465*26822025 ≤ 3717465*M := Nat.mul_le_mul_left _ M3
    have k2 : 4335214746373 ≤ s := by omega
    have k3 : 3934575 * 26822025 * 4335214746373 ≤ 3934575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 26658 M := by
    have p' : p ≤ 26658 := by omega
    have q' : q ≤ 26658 := by omega
    have r' : r ≤ 26658 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 77) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (3934575 * M) s := by
    change Nat.Coprime (3^4*5^2*29*67 * (5^a'*67^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 67 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (3934575 * M) := (show Odd 3934575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(3934575*M*s^h)+E = sig (3934575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 3934575*M*s^h = 29 * (135675*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (135675*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (3934575*M*s^h) = 30 * sig (135675*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 3934575*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 3934575) (K := 27) (L := 23) (S := 3717465) (W := 26658)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB13])
    (by norm_num) (by norm_num) big chainB13 certB13 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH13 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(67,1,false)] 69 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*67^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH13 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 14: [3^4, 5^(≥2), 29, 71^(≥1)] + 5 free primes ≥ 73 -/

private def chainB14 : List ℕ := [1,3,5,9,15,25,27,29,45,71,75,81,87,135,145,213,225,261,355,405,435,639,675,725,783,1065,1305,1775,1917,2025,2059,2175,2349,3195,3915,5325,5751,6177,6525,9585,10295,11745,15975,18531,19575,28755,30885,47925,51475,55593,58725,92655,143775,154425,166779,277965,463275,833895,1389825]

private lemma certB14 : testChain 4169475 27 23 3932685 0 0 chainB14 = true := by decide +kernel

private lemma sigB14 : sig 4169475 = 8102160 := by
  change sig (81*25*29*71) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 71)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 71)]

set_option maxHeartbeats 4000000 in
private lemma boxH14 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*71^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 71^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*71^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 4169475 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 4169475 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 23851 := by
    by_contra hc
    push Not at hc
    have k1 : 73*75*77*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 4169475*(73*75*77*t)*t ≤ 4169475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 4169475*(73*75*77*23852)*23852 ≤ 4169475*(73*75*77*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 33304425 ≤ M := by
    have : 73*75*77*79 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 3932685*M := by
    by_contra hc
    push Not at hc
    have k1 : 3932685*33304425 ≤ 3932685*M := Nat.mul_le_mul_left _ M3
    have k2 : 5694600549177 ≤ s := by omega
    have k3 : 4169475 * 33304425 * 5694600549177 ≤ 4169475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 23851 M := by
    have p' : p ≤ 23851 := by omega
    have q' : q ≤ 23851 := by omega
    have r' : r ≤ 23851 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 81) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (4169475 * M) s := by
    change Nat.Coprime (3^4*5^2*29*71 * (5^a'*71^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 71 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (4169475 * M) := (show Odd 4169475 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(4169475*M*s^h)+E = sig (4169475*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 4169475*M*s^h = 29 * (143775*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (143775*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (4169475*M*s^h) = 30 * sig (143775*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 4169475*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 4169475) (K := 27) (L := 23) (S := 3932685) (W := 23851)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB14])
    (by norm_num) (by norm_num) big chainB14 certB14 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH14 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(71,1,false)] 73 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*71^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH14 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 15: [3^4, 5^(≥2), 29, 73^(≥1)] + 5 free primes ≥ 75 -/

private def chainB15 : List ℕ := [1,3,5,9,15,25,27,29,45,73,75,81,87,135,145,219,225,261,365,405,435,657,675,725,783,1095,1305,1825,1971,2025,2117,2175,2349,3285,3915,5475,5913,6351,6525,9855,10585,11745,16425,19053,19575,29565,31755,49275,52925,57159,58725,95265,147825,158775,171477,285795,476325,857385,1428975]

private lemma certB15 : testChain 4286925 27 23 4040295 0 0 chainB15 = true := by decide +kernel

private lemma sigB15 : sig 4286925 = 8327220 := by
  change sig (81*25*29*73) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 73)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 73)]

set_option maxHeartbeats 4000000 in
private lemma boxH15 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*73^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 73^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*73^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 4286925 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 4286925 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 22611 := by
    by_contra hc
    push Not at hc
    have k1 : 75*77*79*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 4286925*(75*77*79*t)*t ≤ 4286925 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 4286925*(75*77*79*22612)*22612 ≤ 4286925*(75*77*79*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 36954225 ≤ M := by
    have : 75*77*79*81 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 4040295*M := by
    by_contra hc
    push Not at hc
    have k1 : 4040295*36954225 ≤ 4040295*M := Nat.mul_le_mul_left _ M3
    have k2 : 6491563934623 ≤ s := by omega
    have k3 : 4286925 * 36954225 * 6491563934623 ≤ 4286925 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 22611 M := by
    have p' : p ≤ 22611 := by omega
    have q' : q ≤ 22611 := by omega
    have r' : r ≤ 22611 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 83) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (4286925 * M) s := by
    change Nat.Coprime (3^4*5^2*29*73 * (5^a'*73^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 73 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (4286925 * M) := (show Odd 4286925 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(4286925*M*s^h)+E = sig (4286925*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 4286925*M*s^h = 29 * (147825*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (147825*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (4286925*M*s^h) = 30 * sig (147825*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 4286925*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 4286925) (K := 27) (L := 23) (S := 4040295) (W := 22611)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB15])
    (by norm_num) (by norm_num) big chainB15 certB15 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH15 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(73,1,false)] 75 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*73^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH15 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 16: [3^4, 5^(≥2), 29, 79^(≥1)] + 5 free primes ≥ 81 -/

private def chainB16 : List ℕ := [1,3,5,9,15,25,27,29,45,75,79,81,87,135,145,225,237,261,395,405,435,675,711,725,783,1185,1305,1975,2025,2133,2175,2291,2349,3555,3915,5925,6399,6525,6873,10665,11455,11745,17775,19575,20619,31995,34365,53325,57275,58725,61857,103095,159975,171825,185571,309285,515475,927855,1546425]

private lemma certB16 : testChain 4639275 27 23 4363125 0 0 chainB16 = true := by decide +kernel

private lemma sigB16 : sig 4639275 = 9002400 := by
  change sig (81*25*29*79) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 79)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 79)]

set_option maxHeartbeats 4000000 in
private lemma boxH16 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 81 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*79^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 79^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*79^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 4639275 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 4639275 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 19421 := by
    by_contra hc
    push Not at hc
    have k1 : 81*83*85*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 4639275*(81*83*85*t)*t ≤ 4639275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 4639275*(81*83*85*19422)*19422 ≤ 4639275*(81*83*85*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 49716585 ≤ M := by
    have : 81*83*85*87 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 4363125*M := by
    by_contra hc
    push Not at hc
    have k1 : 4363125*49716585 ≤ 4363125*M := Nat.mul_le_mul_left _ M3
    have k2 : 9431290214264 ≤ s := by omega
    have k3 : 4639275 * 49716585 * 9431290214264 ≤ 4639275 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 19421 M := by
    have p' : p ≤ 19421 := by omega
    have q' : q ≤ 19421 := by omega
    have r' : r ≤ 19421 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 89) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (4639275 * M) s := by
    change Nat.Coprime (3^4*5^2*29*79 * (5^a'*79^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 79 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (4639275 * M) := (show Odd 4639275 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(4639275*M*s^h)+E = sig (4639275*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 4639275*M*s^h = 29 * (159975*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (159975*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (4639275*M*s^h) = 30 * sig (159975*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 4639275*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 4639275) (K := 27) (L := 23) (S := 4363125) (W := 19421)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB16])
    (by norm_num) (by norm_num) big chainB16 certB16 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH16 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(79,1,false)] 81 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*79^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH16 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 17: [3^4, 5^(≥2), 29, 83^(≥1)] + 5 free primes ≥ 85 -/

private def chainB17 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,83,87,135,145,225,249,261,405,415,435,675,725,747,783,1245,1305,2025,2075,2175,2241,2349,2407,3735,3915,6225,6525,6723,7221,11205,11745,12035,18675,19575,21663,33615,36105,56025,58725,60175,64989,108315,168075,180525,194967,324945,541575,974835,1624725]

private lemma certB17 : testChain 4874175 27 23 4578345 0 0 chainB17 = true := by decide +kernel

private lemma sigB17 : sig 4874175 = 9452520 := by
  change sig (81*25*29*83) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 83)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 83)]

set_option maxHeartbeats 4000000 in
private lemma boxH17 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*83^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 83^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*83^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 4874175 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 4874175 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 17655 := by
    by_contra hc
    push Not at hc
    have k1 : 85*87*89*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 4874175*(85*87*89*t)*t ≤ 4874175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 4874175*(85*87*89*17656)*17656 ≤ 4874175*(85*87*89*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 59892105 ≤ M := by
    have : 85*87*89*91 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 4578345*M := by
    by_contra hc
    push Not at hc
    have k1 : 4578345*59892105 ≤ 4578345*M := Nat.mul_le_mul_left _ M3
    have k2 : 11922031281138 ≤ s := by omega
    have k3 : 4874175 * 59892105 * 11922031281138 ≤ 4874175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 17655 M := by
    have p' : p ≤ 17655 := by omega
    have q' : q ≤ 17655 := by omega
    have r' : r ≤ 17655 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 93) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (4874175 * M) s := by
    change Nat.Coprime (3^4*5^2*29*83 * (5^a'*83^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 83 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (4874175 * M) := (show Odd 4874175 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(4874175*M*s^h)+E = sig (4874175*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 4874175*M*s^h = 29 * (168075*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (168075*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (4874175*M*s^h) = 30 * sig (168075*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 4874175*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 4874175) (K := 27) (L := 23) (S := 4578345) (W := 17655)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB17])
    (by norm_num) (by norm_num) big chainB17 certB17 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH17 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(83,1,false)] 85 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*83^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH17 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 18: [3^4, 5^(≥2), 29, 89^(≥1)] + 5 free primes ≥ 91 -/

private def chainB18 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,89,135,145,225,261,267,405,435,445,675,725,783,801,1305,1335,2025,2175,2225,2349,2403,2581,3915,4005,6525,6675,7209,7743,11745,12015,12905,19575,20025,23229,36045,38715,58725,60075,64525,69687,116145,180225,193575,209061,348435,580725,1045305,1742175]

private lemma certB18 : testChain 5226525 27 23 4901175 0 0 chainB18 = true := by decide +kernel

private lemma sigB18 : sig 5226525 = 10127700 := by
  change sig (81*25*29*89) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 89)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 89)]

set_option maxHeartbeats 4000000 in
private lemma boxH18 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 91 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*89^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 89^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*89^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 5226525 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 5226525 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 15426 := by
    by_contra hc
    push Not at hc
    have k1 : 91*93*95*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 5226525*(91*93*95*t)*t ≤ 5226525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 5226525*(91*93*95*15427)*15427 ≤ 5226525*(91*93*95*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 77986545 ≤ M := by
    have : 91*93*95*97 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 4901175*M := by
    by_contra hc
    push Not at hc
    have k1 : 4901175*77986545 ≤ 4901175*M := Nat.mul_le_mul_left _ M3
    have k2 : 16618508899579 ≤ s := by omega
    have k3 : 5226525 * 77986545 * 16618508899579 ≤ 5226525 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 15426 M := by
    have p' : p ≤ 15426 := by omega
    have q' : q ≤ 15426 := by omega
    have r' : r ≤ 15426 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 99) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5226525 * M) s := by
    change Nat.Coprime (3^4*5^2*29*89 * (5^a'*89^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 89 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (5226525 * M) := (show Odd 5226525 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(5226525*M*s^h)+E = sig (5226525*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 5226525*M*s^h = 29 * (180225*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (180225*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (5226525*M*s^h) = 30 * sig (180225*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 5226525*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 5226525) (K := 27) (L := 23) (S := 4901175) (W := 15426)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB18])
    (by norm_num) (by norm_num) big chainB18 certB18 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH18 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(89,1,false)] 91 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*89^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH18 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 19: [3^4, 5^(≥2), 29, 97^(≥1)] + 5 free primes ≥ 99 -/

private def chainB19 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,97,135,145,225,261,291,405,435,485,675,725,783,873,1305,1455,2025,2175,2349,2425,2619,2813,3915,4365,6525,7275,7857,8439,11745,13095,14065,19575,21825,25317,39285,42195,58725,65475,70325,75951,126585,196425,210975,227853,379755,632925,1139265,1898775]

private lemma certB19 : testChain 5696325 27 23 5331615 0 0 chainB19 = true := by decide +kernel

private lemma sigB19 : sig 5696325 = 11027940 := by
  change sig (81*25*29*97) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 97)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 97)]

set_option maxHeartbeats 4000000 in
private lemma boxH19 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 99 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*97^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 97^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*97^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 5696325 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 5696325 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 13055 := by
    by_contra hc
    push Not at hc
    have k1 : 99*101*103*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 5696325*(99*101*103*t)*t ≤ 5696325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 5696325*(99*101*103*13056)*13056 ≤ 5696325*(99*101*103*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 108139185 ≤ M := by
    have : 99*101*103*105 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5331615*M := by
    by_contra hc
    push Not at hc
    have k1 : 5331615*108139185 ≤ 5331615*M := Nat.mul_le_mul_left _ M3
    have k2 : 25067673949292 ≤ s := by omega
    have k3 : 5696325 * 108139185 * 25067673949292 ≤ 5696325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 13055 M := by
    have p' : p ≤ 13055 := by omega
    have q' : q ≤ 13055 := by omega
    have r' : r ≤ 13055 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 107) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5696325 * M) s := by
    change Nat.Coprime (3^4*5^2*29*97 * (5^a'*97^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 97 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (5696325 * M) := (show Odd 5696325 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(5696325*M*s^h)+E = sig (5696325*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 5696325*M*s^h = 29 * (196425*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (196425*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (5696325*M*s^h) = 30 * sig (196425*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 5696325*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 5696325) (K := 27) (L := 23) (S := 5331615) (W := 13055)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB19])
    (by norm_num) (by norm_num) big chainB19 certB19 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH19 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(97,1,false)] 99 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*97^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH19 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 20: [3^4, 5^(≥2), 29, 101^(≥1)] + 5 free primes ≥ 103 -/

private def chainB20 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,101,135,145,225,261,303,405,435,505,675,725,783,909,1305,1515,2025,2175,2349,2525,2727,2929,3915,4545,6525,7575,8181,8787,11745,13635,14645,19575,22725,26361,40905,43935,58725,68175,73225,79083,131805,204525,219675,237249,395415,659025,1186245,1977075]

private lemma certB20 : testChain 5931225 27 23 5546835 0 0 chainB20 = true := by decide +kernel

private lemma sigB20 : sig 5931225 = 11478060 := by
  change sig (81*25*29*101) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 101)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 101)]

set_option maxHeartbeats 4000000 in
private lemma boxH20 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 103 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*101^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 101^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*101^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 5931225 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 5931225 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 12070 := by
    by_contra hc
    push Not at hc
    have k1 : 103*105*107*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 5931225*(103*105*107*t)*t ≤ 5931225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 5931225*(103*105*107*12071)*12071 ≤ 5931225*(103*105*107*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 126135345 ≤ M := by
    have : 103*105*107*109 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5546835*M := by
    by_contra hc
    push Not at hc
    have k1 : 5546835*126135345 ≤ 5546835*M := Nat.mul_le_mul_left _ M3
    have k2 : 30419649842740 ≤ s := by omega
    have k3 : 5931225 * 126135345 * 30419649842740 ≤ 5931225 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 12070 M := by
    have p' : p ≤ 12070 := by omega
    have q' : q ≤ 12070 := by omega
    have r' : r ≤ 12070 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 111) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (5931225 * M) s := by
    change Nat.Coprime (3^4*5^2*29*101 * (5^a'*101^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 101 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (5931225 * M) := (show Odd 5931225 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(5931225*M*s^h)+E = sig (5931225*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 5931225*M*s^h = 29 * (204525*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (204525*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (5931225*M*s^h) = 30 * sig (204525*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 5931225*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 5931225) (K := 27) (L := 23) (S := 5546835) (W := 12070)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB20])
    (by norm_num) (by norm_num) big chainB20 certB20 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH20 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(101,1,false)] 103 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*101^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH20 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 21: [3^4, 5^(≥2), 29, 103^(≥1)] + 5 free primes ≥ 105 -/

private def chainB21 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,103,135,145,225,261,309,405,435,515,675,725,783,927,1305,1545,2025,2175,2349,2575,2781,2987,3915,4635,6525,7725,8343,8961,11745,13905,14935,19575,23175,26883,41715,44805,58725,69525,74675,80649,134415,208575,224025,241947,403245,672075,1209735,2016225]

private lemma certB21 : testChain 6048675 27 23 5654445 0 0 chainB21 = true := by decide +kernel

private lemma sigB21 : sig 6048675 = 11703120 := by
  change sig (81*25*29*103) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 103)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 103)]

set_option maxHeartbeats 4000000 in
private lemma boxH21 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 105 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*103^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 103^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*103^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 6048675 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6048675 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 11619 := by
    by_contra hc
    push Not at hc
    have k1 : 105*107*109*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 6048675*(105*107*109*t)*t ≤ 6048675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 6048675*(105*107*109*11620)*11620 ≤ 6048675*(105*107*109*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 135932265 ≤ M := by
    have : 105*107*109*111 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5654445*M := by
    by_contra hc
    push Not at hc
    have k1 : 5654445*135932265 ≤ 5654445*M := Nat.mul_le_mul_left _ M3
    have k2 : 33418326789907 ≤ s := by omega
    have k3 : 6048675 * 135932265 * 33418326789907 ≤ 6048675 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 11619 M := by
    have p' : p ≤ 11619 := by omega
    have q' : q ≤ 11619 := by omega
    have r' : r ≤ 11619 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 113) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6048675 * M) s := by
    change Nat.Coprime (3^4*5^2*29*103 * (5^a'*103^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 103 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6048675 * M) := (show Odd 6048675 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6048675*M*s^h)+E = sig (6048675*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 6048675*M*s^h = 29 * (208575*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (208575*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (6048675*M*s^h) = 30 * sig (208575*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 6048675*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 6048675) (K := 27) (L := 23) (S := 5654445) (W := 11619)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB21])
    (by norm_num) (by norm_num) big chainB21 certB21 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH21 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(103,1,false)] 105 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*103^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH21 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 22: [3^4, 5^(≥2), 29, 107^(≥1)] + 5 free primes ≥ 109 -/

private def chainB22 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,107,135,145,225,261,321,405,435,535,675,725,783,963,1305,1605,2025,2175,2349,2675,2889,3103,3915,4815,6525,8025,8667,9309,11745,14445,15515,19575,24075,27927,43335,46545,58725,72225,77575,83781,139635,216675,232725,251343,418905,698175,1256715,2094525]

private lemma certB22 : testChain 6283575 27 23 5869665 0 0 chainB22 = true := by decide +kernel

private lemma sigB22 : sig 6283575 = 12153240 := by
  change sig (81*25*29*107) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 107)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 107)]

set_option maxHeartbeats 4000000 in
private lemma boxH22 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 109 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*107^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 107^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*107^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 6283575 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6283575 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 10789 := by
    by_contra hc
    push Not at hc
    have k1 : 109*111*113*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 6283575*(109*111*113*t)*t ≤ 6283575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 6283575*(109*111*113*10790)*10790 ≤ 6283575*(109*111*113*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 157226505 ≤ M := by
    have : 109*111*113*115 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5869665*M := by
    by_contra hc
    push Not at hc
    have k1 : 5869665*157226505 ≤ 5869665*M := Nat.mul_le_mul_left _ M3
    have k2 : 40124648411773 ≤ s := by omega
    have k3 : 6283575 * 157226505 * 40124648411773 ≤ 6283575 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 10789 M := by
    have p' : p ≤ 10789 := by omega
    have q' : q ≤ 10789 := by omega
    have r' : r ≤ 10789 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 117) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6283575 * M) s := by
    change Nat.Coprime (3^4*5^2*29*107 * (5^a'*107^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 107 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6283575 * M) := (show Odd 6283575 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6283575*M*s^h)+E = sig (6283575*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 6283575*M*s^h = 29 * (216675*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (216675*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (6283575*M*s^h) = 30 * sig (216675*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 6283575*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 6283575) (K := 27) (L := 23) (S := 5869665) (W := 10789)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB22])
    (by norm_num) (by norm_num) big chainB22 certB22 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH22 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(107,1,false)] 109 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*107^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH22 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 23: [3^4, 5^(≥2), 29, 109^(≥1)] + 5 free primes ≥ 111 -/

private def chainB23 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,109,135,145,225,261,327,405,435,545,675,725,783,981,1305,1635,2025,2175,2349,2725,2943,3161,3915,4905,6525,8175,8829,9483,11745,14715,15805,19575,24525,28449,44145,47415,58725,73575,79025,85347,142245,220725,237075,256041,426735,711225,1280205,2133675]

private lemma certB23 : testChain 6401025 27 23 5977275 0 0 chainB23 = true := by decide +kernel

private lemma sigB23 : sig 6401025 = 12378300 := by
  change sig (81*25*29*109) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 109)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 109)]

set_option maxHeartbeats 4000000 in
private lemma boxH23 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 111 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*109^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 109^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*109^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 6401025 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6401025 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 10407 := by
    by_contra hc
    push Not at hc
    have k1 : 111*113*115*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 6401025*(111*113*115*t)*t ≤ 6401025 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 6401025*(111*113*115*10408)*10408 ≤ 6401025*(111*113*115*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 168766065 ≤ M := by
    have : 111*113*115*117 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 5977275*M := by
    by_contra hc
    push Not at hc
    have k1 : 5977275*168766065 ≤ 5977275*M := Nat.mul_le_mul_left _ M3
    have k2 : 43859181790123 ≤ s := by omega
    have k3 : 6401025 * 168766065 * 43859181790123 ≤ 6401025 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 10407 M := by
    have p' : p ≤ 10407 := by omega
    have q' : q ≤ 10407 := by omega
    have r' : r ≤ 10407 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 119) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6401025 * M) s := by
    change Nat.Coprime (3^4*5^2*29*109 * (5^a'*109^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 109 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6401025 * M) := (show Odd 6401025 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6401025*M*s^h)+E = sig (6401025*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 6401025*M*s^h = 29 * (220725*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (220725*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (6401025*M*s^h) = 30 * sig (220725*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 6401025*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 6401025) (K := 27) (L := 23) (S := 5977275) (W := 10407)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB23])
    (by norm_num) (by norm_num) big chainB23 certB23 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH23 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(109,1,false)] 111 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*109^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH23 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 24: [3^4, 5^(≥2), 29, 113^(≥1)] + 5 free primes ≥ 115 -/

private def chainB24 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,113,135,145,225,261,339,405,435,565,675,725,783,1017,1305,1695,2025,2175,2349,2825,3051,3277,3915,5085,6525,8475,9153,9831,11745,15255,16385,19575,25425,29493,45765,49155,58725,76275,81925,88479,147465,228825,245775,265437,442395,737325,1327185,2211975]

private lemma certB24 : testChain 6635925 27 23 6192495 0 0 chainB24 = true := by decide +kernel

private lemma sigB24 : sig 6635925 = 12828420 := by
  change sig (81*25*29*113) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 113)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 113)]

set_option maxHeartbeats 4000000 in
private lemma boxH24 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 115 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*113^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 113^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*113^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 6635925 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 6635925 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 9701 := by
    by_contra hc
    push Not at hc
    have k1 : 115*117*119*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 6635925*(115*117*119*t)*t ≤ 6635925 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 6635925*(115*117*119*9702)*9702 ≤ 6635925*(115*117*119*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 193738545 ≤ M := by
    have : 115*117*119*121 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 6192495*M := by
    by_contra hc
    push Not at hc
    have k1 : 6192495*193738545 ≤ 6192495*M := Nat.mul_le_mul_left _ M3
    have k2 : 52161955270423 ≤ s := by omega
    have k3 : 6635925 * 193738545 * 52161955270423 ≤ 6635925 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 9701 M := by
    have p' : p ≤ 9701 := by omega
    have q' : q ≤ 9701 := by omega
    have r' : r ≤ 9701 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 123) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6635925 * M) s := by
    change Nat.Coprime (3^4*5^2*29*113 * (5^a'*113^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 113 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (6635925 * M) := (show Odd 6635925 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(6635925*M*s^h)+E = sig (6635925*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 6635925*M*s^h = 29 * (228825*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (228825*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (6635925*M*s^h) = 30 * sig (228825*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 6635925*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 6635925) (K := 27) (L := 23) (S := 6192495) (W := 9701)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB24])
    (by norm_num) (by norm_num) big chainB24 certB24 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH24 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(113,1,false)] 115 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*113^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH24 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 25: [3^4, 5^(≥2), 29, 127^(≥1)] + 5 free primes ≥ 129 -/

private def chainB25 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,127,135,145,225,261,381,405,435,635,675,725,783,1143,1305,1905,2025,2175,2349,3175,3429,3683,3915,5715,6525,9525,10287,11049,11745,17145,18415,19575,28575,33147,51435,55245,58725,85725,92075,99441,165735,257175,276225,298323,497205,828675,1491615,2486025]

private lemma certB25 : testChain 7458075 27 23 6945765 0 0 chainB25 = true := by decide +kernel

private lemma sigB25 : sig 7458075 = 14403840 := by
  change sig (81*25*29*127) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 127)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 127)]

set_option maxHeartbeats 4000000 in
private lemma boxH25 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 129 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*127^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 127^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*127^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 7458075 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 7458075 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 7723 := by
    by_contra hc
    push Not at hc
    have k1 : 129*131*133*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 7458075*(129*131*133*t)*t ≤ 7458075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 7458075*(129*131*133*7724)*7724 ≤ 7458075*(129*131*133*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 303421545 ≤ M := by
    have : 129*131*133*135 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 6945765*M := by
    by_contra hc
    push Not at hc
    have k1 : 6945765*303421545 ≤ 6945765*M := Nat.mul_le_mul_left _ M3
    have k2 : 91630206413342 ≤ s := by omega
    have k3 : 7458075 * 303421545 * 91630206413342 ≤ 7458075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 7723 M := by
    have p' : p ≤ 7723 := by omega
    have q' : q ≤ 7723 := by omega
    have r' : r ≤ 7723 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 137) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (7458075 * M) s := by
    change Nat.Coprime (3^4*5^2*29*127 * (5^a'*127^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 127 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (7458075 * M) := (show Odd 7458075 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(7458075*M*s^h)+E = sig (7458075*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 7458075*M*s^h = 29 * (257175*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (257175*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (7458075*M*s^h) = 30 * sig (257175*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 7458075*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 7458075) (K := 27) (L := 23) (S := 6945765) (W := 7723)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB25])
    (by norm_num) (by norm_num) big chainB25 certB25 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH25 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(127,1,false)] 129 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*127^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH25 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 26: [3^4, 5^(≥2), 29, 131^(≥1)] + 5 free primes ≥ 133 -/

private def chainB26 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,131,135,145,225,261,393,405,435,655,675,725,783,1179,1305,1965,2025,2175,2349,3275,3537,3799,3915,5895,6525,9825,10611,11397,11745,17685,18995,19575,29475,34191,53055,56985,58725,88425,94975,102573,170955,265275,284925,307719,512865,854775,1538595,2564325]

private lemma certB26 : testChain 7692975 27 23 7160985 0 0 chainB26 = true := by decide +kernel

private lemma sigB26 : sig 7692975 = 14853960 := by
  change sig (81*25*29*131) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 131)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 131)]

set_option maxHeartbeats 4000000 in
private lemma boxH26 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 133 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*131^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 131^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*131^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 7692975 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 7692975 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 7269 := by
    by_contra hc
    push Not at hc
    have k1 : 133*135*137*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 7692975*(133*135*137*t)*t ≤ 7692975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 7692975*(133*135*137*7270)*7270 ≤ 7692975*(133*135*137*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 341917065 ≤ M := by
    have : 133*135*137*139 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7160985*M := by
    by_contra hc
    push Not at hc
    have k1 : 7160985*341917065 ≤ 7160985*M := Nat.mul_le_mul_left _ M3
    have k2 : 106454911900390 ≤ s := by omega
    have k3 : 7692975 * 341917065 * 106454911900390 ≤ 7692975 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 7269 M := by
    have p' : p ≤ 7269 := by omega
    have q' : q ≤ 7269 := by omega
    have r' : r ≤ 7269 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 141) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (7692975 * M) s := by
    change Nat.Coprime (3^4*5^2*29*131 * (5^a'*131^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 131 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (7692975 * M) := (show Odd 7692975 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(7692975*M*s^h)+E = sig (7692975*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 7692975*M*s^h = 29 * (265275*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (265275*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (7692975*M*s^h) = 30 * sig (265275*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 7692975*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 7692975) (K := 27) (L := 23) (S := 7160985) (W := 7269)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB26])
    (by norm_num) (by norm_num) big chainB26 certB26 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH26 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(131,1,false)] 133 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*131^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH26 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 27: [3^4, 5^(≥2), 29, 137^(≥1)] + 5 free primes ≥ 139 -/

private def chainB27 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,137,145,225,261,405,411,435,675,685,725,783,1233,1305,2025,2055,2175,2349,3425,3699,3915,3973,6165,6525,10275,11097,11745,11919,18495,19575,19865,30825,35757,55485,58725,59595,92475,99325,107271,178785,277425,297975,321813,536355,893925,1609065,2681775]

private lemma certB27 : testChain 8045325 27 23 7483815 0 0 chainB27 = true := by decide +kernel

private lemma sigB27 : sig 8045325 = 15529140 := by
  change sig (81*25*29*137) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 137)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 137)]

set_option maxHeartbeats 4000000 in
private lemma boxH27 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 139 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*137^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 137^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*137^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 8045325 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8045325 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 6659 := by
    by_contra hc
    push Not at hc
    have k1 : 139*141*143*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 8045325*(139*141*143*t)*t ≤ 8045325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 8045325*(139*141*143*6660)*6660 ≤ 8045325*(139*141*143*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 406385265 ≤ M := by
    have : 139*141*143*145 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7483815*M := by
    by_contra hc
    push Not at hc
    have k1 : 7483815*406385265 ≤ 7483815*M := Nat.mul_le_mul_left _ M3
    have k2 : 132230962695040 ≤ s := by omega
    have k3 : 8045325 * 406385265 * 132230962695040 ≤ 8045325 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 6659 M := by
    have p' : p ≤ 6659 := by omega
    have q' : q ≤ 6659 := by omega
    have r' : r ≤ 6659 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 147) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8045325 * M) s := by
    change Nat.Coprime (3^4*5^2*29*137 * (5^a'*137^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 137 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8045325 * M) := (show Odd 8045325 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8045325*M*s^h)+E = sig (8045325*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 8045325*M*s^h = 29 * (277425*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (277425*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (8045325*M*s^h) = 30 * sig (277425*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 8045325*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 8045325) (K := 27) (L := 23) (S := 7483815) (W := 6659)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB27])
    (by norm_num) (by norm_num) big chainB27 certB27 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH27 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(137,1,false)] 139 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*137^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH27 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 28: [3^4, 5^(≥2), 29, 139^(≥1)] + 5 free primes ≥ 141 -/

private def chainB28 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,139,145,225,261,405,417,435,675,695,725,783,1251,1305,2025,2085,2175,2349,3475,3753,3915,4031,6255,6525,10425,11259,11745,12093,18765,19575,20155,31275,36279,56295,58725,60465,93825,100775,108837,181395,281475,302325,326511,544185,906975,1632555,2720925]

private lemma certB28 : testChain 8162775 27 23 7591425 0 0 chainB28 = true := by decide +kernel

private lemma sigB28 : sig 8162775 = 15754200 := by
  change sig (81*25*29*139) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 139)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 139)]

set_option maxHeartbeats 4000000 in
private lemma boxH28 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 141 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*139^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 139^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*139^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 8162775 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8162775 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 6473 := by
    by_contra hc
    push Not at hc
    have k1 : 141*143*145*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 8162775*(141*143*145*t)*t ≤ 8162775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 8162775*(141*143*145*6474)*6474 ≤ 8162775*(141*143*145*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 429774345 ≤ M := by
    have : 141*143*145*147 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 7591425*M := by
    by_contra hc
    push Not at hc
    have k1 : 7591425*429774345 ≤ 7591425*M := Nat.mul_le_mul_left _ M3
    have k2 : 141852161173546 ≤ s := by omega
    have k3 : 8162775 * 429774345 * 141852161173546 ≤ 8162775 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 6473 M := by
    have p' : p ≤ 6473 := by omega
    have q' : q ≤ 6473 := by omega
    have r' : r ≤ 6473 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 149) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8162775 * M) s := by
    change Nat.Coprime (3^4*5^2*29*139 * (5^a'*139^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 139 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8162775 * M) := (show Odd 8162775 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8162775*M*s^h)+E = sig (8162775*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 8162775*M*s^h = 29 * (281475*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (281475*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (8162775*M*s^h) = 30 * sig (281475*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 8162775*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 8162775) (K := 27) (L := 23) (S := 7591425) (W := 6473)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB28])
    (by norm_num) (by norm_num) big chainB28 certB28 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH28 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(139,1,false)] 141 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*139^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH28 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 29: [3^4, 5^(≥2), 29, 149^(≥1)] + 5 free primes ≥ 151 -/

private def chainB29 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,149,225,261,405,435,447,675,725,745,783,1305,1341,2025,2175,2235,2349,3725,3915,4023,4321,6525,6705,11175,11745,12069,12963,19575,20115,21605,33525,38889,58725,60345,64815,100575,108025,116667,194445,301725,324075,350001,583335,972225,1750005,2916675]

private lemma certB29 : testChain 8750025 27 23 8129475 0 0 chainB29 = true := by decide +kernel

private lemma sigB29 : sig 8750025 = 16879500 := by
  change sig (81*25*29*149) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 149)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 149)]

set_option maxHeartbeats 4000000 in
private lemma boxH29 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 151 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*149^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 149^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*149^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 8750025 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8750025 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 5649 := by
    by_contra hc
    push Not at hc
    have k1 : 151*153*155*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 8750025*(151*153*155*t)*t ≤ 8750025 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 8750025*(151*153*155*5650)*5650 ≤ 8750025*(151*153*155*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 562211505 ≤ M := by
    have : 151*153*155*157 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8129475*M := by
    by_contra hc
    push Not at hc
    have k1 : 8129475*562211505 ≤ 8129475*M := Nat.mul_le_mul_left _ M3
    have k2 : 198716711939557 ≤ s := by omega
    have k3 : 8750025 * 562211505 * 198716711939557 ≤ 8750025 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 5649 M := by
    have p' : p ≤ 5649 := by omega
    have q' : q ≤ 5649 := by omega
    have r' : r ≤ 5649 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 159) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8750025 * M) s := by
    change Nat.Coprime (3^4*5^2*29*149 * (5^a'*149^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 149 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8750025 * M) := (show Odd 8750025 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8750025*M*s^h)+E = sig (8750025*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 8750025*M*s^h = 29 * (301725*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (301725*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (8750025*M*s^h) = 30 * sig (301725*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 8750025*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 8750025) (K := 27) (L := 23) (S := 8129475) (W := 5649)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB29])
    (by norm_num) (by norm_num) big chainB29 certB29 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH29 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(149,1,false)] 151 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*149^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH29 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 30: [3^4, 5^(≥2), 29, 151^(≥1)] + 5 free primes ≥ 153 -/

private def chainB30 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,151,225,261,405,435,453,675,725,755,783,1305,1359,2025,2175,2265,2349,3775,3915,4077,4379,6525,6795,11325,11745,12231,13137,19575,20385,21895,33975,39411,58725,61155,65685,101925,109475,118233,197055,305775,328425,354699,591165,985275,1773495,2955825]

private lemma certB30 : testChain 8867475 27 23 8237085 0 0 chainB30 = true := by decide +kernel

private lemma sigB30 : sig 8867475 = 17104560 := by
  change sig (81*25*29*151) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 151)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 151)]

set_option maxHeartbeats 4000000 in
private lemma boxH30 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 153 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*151^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 151^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*151^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 8867475 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 8867475 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 5503 := by
    by_contra hc
    push Not at hc
    have k1 : 153*155*157*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 8867475*(153*155*157*t)*t ≤ 8867475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 8867475*(153*155*157*5504)*5504 ≤ 8867475*(153*155*157*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 591997545 ≤ M := by
    have : 153*155*157*159 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8237085*M := by
    by_contra hc
    push Not at hc
    have k1 : 8237085*591997545 ≤ 8237085*M := Nat.mul_le_mul_left _ M3
    have k2 : 212014525998099 ≤ s := by omega
    have k3 : 8867475 * 591997545 * 212014525998099 ≤ 8867475 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 5503 M := by
    have p' : p ≤ 5503 := by omega
    have q' : q ≤ 5503 := by omega
    have r' : r ≤ 5503 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 161) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (8867475 * M) s := by
    change Nat.Coprime (3^4*5^2*29*151 * (5^a'*151^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 151 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (8867475 * M) := (show Odd 8867475 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(8867475*M*s^h)+E = sig (8867475*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 8867475*M*s^h = 29 * (305775*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (305775*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (8867475*M*s^h) = 30 * sig (305775*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 8867475*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 8867475) (K := 27) (L := 23) (S := 8237085) (W := 5503)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB30])
    (by norm_num) (by norm_num) big chainB30 certB30 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH30 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(151,1,false)] 153 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*151^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH30 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 31: [3^4, 5^(≥2), 29, 157^(≥1)] + 5 free primes ≥ 159 -/

private def chainB31 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,157,225,261,405,435,471,675,725,783,785,1305,1413,2025,2175,2349,2355,3915,3925,4239,4553,6525,7065,11745,11775,12717,13659,19575,21195,22765,35325,40977,58725,63585,68295,105975,113825,122931,204885,317925,341475,368793,614655,1024425,1843965,3073275]

private lemma certB31 : testChain 9219825 27 23 8559915 0 0 chainB31 = true := by decide +kernel

private lemma sigB31 : sig 9219825 = 17779740 := by
  change sig (81*25*29*157) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 157)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 157)]

set_option maxHeartbeats 4000000 in
private lemma boxH31 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 159 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*157^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 157^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*157^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 9219825 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 9219825 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 5098 := by
    by_contra hc
    push Not at hc
    have k1 : 159*161*163*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 9219825*(159*161*163*t)*t ≤ 9219825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 9219825*(159*161*163*5099)*5099 ≤ 9219825*(159*161*163*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 688485105 ≤ M := by
    have : 159*161*163*165 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8559915*M := by
    by_contra hc
    push Not at hc
    have k1 : 8559915*688485105 ≤ 8559915*M := Nat.mul_le_mul_left _ M3
    have k2 : 256233651198523 ≤ s := by omega
    have k3 : 9219825 * 688485105 * 256233651198523 ≤ 9219825 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 5098 M := by
    have p' : p ≤ 5098 := by omega
    have q' : q ≤ 5098 := by omega
    have r' : r ≤ 5098 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 167) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (9219825 * M) s := by
    change Nat.Coprime (3^4*5^2*29*157 * (5^a'*157^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 157 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (9219825 * M) := (show Odd 9219825 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(9219825*M*s^h)+E = sig (9219825*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 9219825*M*s^h = 29 * (317925*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (317925*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (9219825*M*s^h) = 30 * sig (317925*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 9219825*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 9219825) (K := 27) (L := 23) (S := 8559915) (W := 5098)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB31])
    (by norm_num) (by norm_num) big chainB31 certB31 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH31 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(157,1,false)] 159 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*157^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH31 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 32: [3^4, 5^(≥2), 29, 163^(≥1)] + 5 free primes ≥ 165 -/

private def chainB32 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,163,225,261,405,435,489,675,725,783,815,1305,1467,2025,2175,2349,2445,3915,4075,4401,4727,6525,7335,11745,12225,13203,14181,19575,22005,23635,36675,42543,58725,66015,70905,110025,118175,127629,212715,330075,354525,382887,638145,1063575,1914435,3190725]

private lemma certB32 : testChain 9572175 27 23 8882745 0 0 chainB32 = true := by decide +kernel

private lemma sigB32 : sig 9572175 = 18454920 := by
  change sig (81*25*29*163) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 163)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 163)]

set_option maxHeartbeats 4000000 in
private lemma boxH32 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 165 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*163^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 163^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*163^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 9572175 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 9572175 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 4736 := by
    by_contra hc
    push Not at hc
    have k1 : 165*167*169*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 9572175*(165*167*169*t)*t ≤ 9572175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 9572175*(165*167*169*4737)*4737 ≤ 9572175*(165*167*169*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 796311945 ≤ M := by
    have : 165*167*169*171 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 8882745*M := by
    by_contra hc
    push Not at hc
    have k1 : 8882745*796311945 ≤ 8882745*M := Nat.mul_le_mul_left _ M3
    have k2 : 307540693386477 ≤ s := by omega
    have k3 : 9572175 * 796311945 * 307540693386477 ≤ 9572175 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 4736 M := by
    have p' : p ≤ 4736 := by omega
    have q' : q ≤ 4736 := by omega
    have r' : r ≤ 4736 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 173) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (9572175 * M) s := by
    change Nat.Coprime (3^4*5^2*29*163 * (5^a'*163^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 163 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (9572175 * M) := (show Odd 9572175 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(9572175*M*s^h)+E = sig (9572175*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 9572175*M*s^h = 29 * (330075*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (330075*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (9572175*M*s^h) = 30 * sig (330075*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 9572175*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 9572175) (K := 27) (L := 23) (S := 8882745) (W := 4736)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB32])
    (by norm_num) (by norm_num) big chainB32 certB32 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH32 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(163,1,false)] 165 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*163^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH32 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 33: [3^4, 5^(≥2), 29, 167^(≥1)] + 5 free primes ≥ 169 -/

private def chainB33 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,167,225,261,405,435,501,675,725,783,835,1305,1503,2025,2175,2349,2505,3915,4175,4509,4843,6525,7515,11745,12525,13527,14529,19575,22545,24215,37575,43587,58725,67635,72645,112725,121075,130761,217935,338175,363225,392283,653805,1089675,1961415,3269025]

private lemma certB33 : testChain 9807075 27 23 9097965 0 0 chainB33 = true := by decide +kernel

private lemma sigB33 : sig 9807075 = 18905040 := by
  change sig (81*25*29*167) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 167)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 167)]

set_option maxHeartbeats 4000000 in
private lemma boxH33 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 169 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*167^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 167^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*167^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 9807075 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 9807075 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 4516 := by
    by_contra hc
    push Not at hc
    have k1 : 169*171*173*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 9807075*(169*171*173*t)*t ≤ 9807075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 9807075*(169*171*173*4517)*4517 ≤ 9807075*(169*171*173*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 874917225 ≤ M := by
    have : 169*171*173*175 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 9097965*M := by
    by_contra hc
    push Not at hc
    have k1 : 9097965*874917225 ≤ 9097965*M := Nat.mul_le_mul_left _ M3
    have k2 : 346085490910742 ≤ s := by omega
    have k3 : 9807075 * 874917225 * 346085490910742 ≤ 9807075 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 4516 M := by
    have p' : p ≤ 4516 := by omega
    have q' : q ≤ 4516 := by omega
    have r' : r ≤ 4516 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 177) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (9807075 * M) s := by
    change Nat.Coprime (3^4*5^2*29*167 * (5^a'*167^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 167 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (9807075 * M) := (show Odd 9807075 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(9807075*M*s^h)+E = sig (9807075*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 9807075*M*s^h = 29 * (338175*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (338175*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (9807075*M*s^h) = 30 * sig (338175*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 9807075*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 9807075) (K := 27) (L := 23) (S := 9097965) (W := 4516)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB33])
    (by norm_num) (by norm_num) big chainB33 certB33 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH33 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(167,1,false)] 169 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*167^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH33 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ### box 34: [3^4, 5^(≥2), 29, 173^(≥1)] + 5 free primes ≥ 175 -/

private def chainB34 : List ℕ := [1,3,5,9,15,25,27,29,45,75,81,87,135,145,173,225,261,405,435,519,675,725,783,865,1305,1557,2025,2175,2349,2595,3915,4325,4671,5017,6525,7785,11745,12975,14013,15051,19575,23355,25085,38925,45153,58725,70065,75255,116775,125425,135459,225765,350325,376275,406377,677295,1128825,2031885,3386475]

private lemma certB34 : testChain 10159425 27 23 9420795 0 0 chainB34 = true := by decide +kernel

private lemma sigB34 : sig 10159425 = 19580220 := by
  change sig (81*25*29*173) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25*29) 173)]
  rw [sig_mul (by decide : Nat.Coprime (81*25) 29)]
  rw [sig_mul (by decide : Nat.Coprime (81) 25)]
  rw [sig81, sig25, sig_prime (by norm_num : Nat.Prime 29), sig_prime (by norm_num : Nat.Prime 173)]

set_option maxHeartbeats 4000000 in
private lemma boxH34 (a c0 p q r t s e f g k h : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oSp : Odd s) (hp : 175 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s) (ha : 2 ≤ a) (hc0 : 1 ≤ c0) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 81*5^a*29*173^c0*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨a',rfl⟩ : ∃ a', a = a'+2 := ⟨a-2, by omega⟩
  obtain ⟨c0',rfl⟩ : ∃ c0', c0 = c0'+1 := ⟨c0-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h5 : 1 ≤ 5^a' := Nat.one_le_pow _ _ (by norm_num)
  have hc01 : 1 ≤ 173^c0' := Nat.one_le_pow _ _ (by norm_num)
  set M := 5^a'*173^c0'*p^e*q^f*r^g*t^k with hM
  have en : n = 10159425 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqr : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5 hc01) hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 10159425 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 4213 := by
    by_contra hc
    push Not at hc
    have k1 : 175*177*179*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega))
    have k2 : 10159425*(175*177*179*t)*t ≤ 10159425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqr)) (by omega)
    have k3 : 10159425*(175*177*179*4214)*4214 ≤ 10159425*(175*177*179*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M3 : 1003559025 ≤ M := by
    have : 175*177*179*181 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*23 ≤ 9420795*M := by
    by_contra hc
    push Not at hc
    have k1 : 9420795*1003559025 ≤ 9420795*M := Nat.mul_le_mul_left _ M3
    have k2 : 411057558474992 ≤ s := by omega
    have k3 : 10159425 * 1003559025 * 411057558474992 ≤ 10159425 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M3) k2
    omega
  have mx : bounded 4213 M := by
    have p' : p ≤ 4213 := by omega
    have q' : q ≤ 4213 := by omega
    have r' : r ≤ 4213 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num) (by norm_num) a') (bound_pwr (by norm_num) (by norm_num) c0')) (bound_pwr P p' e)) (bound_pwr Q q' f)) (bound_pwr R r' g)) (bound_pwr T tW k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 183) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (10159425 * M) s := by
    change Nat.Coprime (3^4*5^2*29*173 * (5^a'*173^c0'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (cps (by norm_num) (by norm_num))) (cps (by norm_num) (by norm_num)))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num))) (Nat.Coprime.pow_left _ (cps (by norm_num) (by norm_num)))) (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((((show Odd 5 by decide).pow).mul (show Odd 173 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (10159425 * M) := (show Odd 10159425 by decide).mul oddM
  have small : ∀ E : ℕ, 0 < E → E < 23 → 2*(10159425*M*s^h)+E = sig (10159425*M*s^h) →
      hits start E := by
    intro E pos lo hE
    exfalso
    have e29 : 10159425*M*s^h = 29 * (350325*M*s^h) := by ring
    have c29M : Nat.Coprime 29 M := by
      rw [hM]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) P).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Q).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) R).mpr (by omega)))) (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) T).mpr (by omega)))
    have c29 : Nat.Coprime 29 (350325*M*s^h) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) c29M)
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) Sp).mpr (by omega)))
    have h30 : sig (10159425*M*s^h) = 30 * sig (350325*M*s^h) := by
      rw [e29, sig_mul c29, sig_prime (by norm_num : Nat.Prime 29)]
    have h15 : 15 ∣ 10159425*M*s^h := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    obtain ⟨u, hu⟩ := h15
    rw [h30, hu] at hE
    omega
  exact concludeTop (B := 10159425) (K := 27) (L := 23) (S := 9420795) (W := 4213)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB34])
    (by norm_num) (by norm_num) big chainB34 certB34 start (by decide) initial (by decide)
    small hw hdef

private lemma caseH34 :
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
  closes [(3,4,true),(5,2,false),(29,1,true),(173,1,false)] 175 5 (10^21) := by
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
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hdd
  have en : n = 81*5^e1*29*173^e3*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH34 e1 e3 p q r t s a b c d k P Q R T S oP oQ oR oT oS hp hq hr ht hs he1 he3
    ha hb hc hd hk top hw hdd

/-! ## tail: first free prime ≥ 179, abundancy -/

private lemma caseTail :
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
  closes [(3,4,true),(5,2,false),(29,1,true)] 179 6 (10^21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain rfl := List.forall₂_nil_left_iff.mp hs3
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨u,l⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨s,k⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hu,_,U,oU,hl,hs,_,S,oS,hk,_⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n _ hw _
  have hR : Rest 5 179 (p^a*(q^b*(r^c*(t^d*(u^l*s^k))))) :=
    rest_succ P hp ha (rest_succ Q hq hb (rest_succ R hr hc (rest_succ T ht hd
      (rest_succ U hu hl (rest_zero S hs hk)))))
  set Rr := p^a*(q^b*(r^c*(t^d*(u^l*s^k)))) with hRr
  have en : n = 81*5^e1*29*Rr := by simp [n, hRr]; ring
  rw [en] at hw
  have cpR : ∀ x, x.Prime → x < 179 → Nat.Coprime x Rr := fun x hx hlt =>
    (Nat.Prime.coprime_iff_not_dvd hx).mpr (rest_ndvd 5 179 Rr hR x hx hlt)
  have c5 : Nat.Coprime 81 (5^e1) := Nat.Coprime.pow_right _ (by norm_num)
  have c29 : Nat.Coprime (81*5^e1) 29 :=
    Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.pow_left _ (by norm_num))
  have cR : Nat.Coprime (81*5^e1*29) Rr := by
    refine Nat.Coprime.mul_left (Nat.Coprime.mul ?_ ?_) (cpR 29 (by norm_num) (by norm_num))
    · rw [show (81:ℕ) = 3^4 by norm_num]
      exact Nat.Coprime.pow_left 4 (cpR 3 (by norm_num) (by norm_num))
    · exact Nat.Coprime.pow_left _ (cpR 5 (by norm_num) (by norm_num))
  have hsig : sig (81*5^e1*29*Rr) = 121 * geo 5 e1 * 30 * sig Rr := by
    rw [sig_mul cR, sig_mul c29, sig_mul c5, sig81, sig_pow_geo (by norm_num),
      sig_prime (by norm_num : Nat.Prime 29)]
  have ab := hw.1
  unfold Nat.Abundant at ab
  have se := sig_eq (81*5^e1*29*Rr)
  rw [hsig] at se
  have g5 := geo_mul 5 (by norm_num) e1
  have rs := rest_sig 5 179 Rr hR 179 (by norm_num) le_rfl
  rw [pow_succ] at g5
  generalize 5^e1 = X at *
  generalize geo 5 e1 = G at *
  generalize sig Rr = σ at *
  have rs' : σ * 178^6 ≤ 179^6 * Rr := rs
  have g5' : 4*G ≤ 5*X := by omega
  have h1 := Nat.mul_le_mul g5' rs'
  linarith


private lemma caseAll :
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
  closes [(3,4,true),(5,2,false),(29,1,true)] 31 6 (10^21) := by
  intro closes xs ys h hpw
  rcases h with ⟨hslots, hys, hlen⟩
  obtain ⟨⟨p,e⟩, ys', rfl, hl'⟩ := List.length_eq_succ_iff.mp hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hp, h2, P, oP, he, hrest⟩ := hys
  have cT := caseTail
  dsimp only at cT
  by_cases h179 : 179 ≤ p
  · exact cT xs ((p,e)::ys') ⟨hslots, ⟨h179, h2, P, oP, he, hrest⟩, by simp [hl']⟩ hpw
  rcases hslots with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩
  rename_i x1 x2 x3

  have c1 := caseH1
  have c2 := caseH2
  have c3 := caseH3
  have c4 := caseH4
  have c5 := caseH5
  have c6 := caseH6
  have c7 := caseH7
  have c8 := caseH8
  have c9 := caseH9
  have c10 := caseH10
  have c11 := caseH11
  have c12 := caseH12
  have c13 := caseH13
  have c14 := caseH14
  have c15 := caseH15
  have c16 := caseH16
  have c17 := caseH17
  have c18 := caseH18
  have c19 := caseH19
  have c20 := caseH20
  have c21 := caseH21
  have c22 := caseH22
  have c23 := caseH23
  have c24 := caseH24
  have c25 := caseH25
  have c26 := caseH26
  have c27 := caseH27
  have c28 := caseH28
  have c29 := caseH29
  have c30 := caseH30
  have c31 := caseH31
  have c32 := caseH32
  have c33 := caseH33
  have c34 := caseH34
  dsimp only at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34
  interval_cases p
  · obtain ⟨⟨q,f⟩, ys2, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl'
    simp only [List.foldr_cons] at hrest
    obtain ⟨hq, h2q, Q, oQ, hf, hrest2⟩ := hrest
    by_cases h49 : 49 ≤ q
    · exact c1 [x1, x2, x3, (31, e)] ((q,f)::ys2)
        ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), ⟨h49, h2q, Q, oQ, hf, hrest2⟩, hl'⟩ hpw
    interval_cases q
    · norm_num at Q
    · norm_num at Q
    · norm_num at Q
    · norm_num at Q
    · exact c2 [x1, x2, x3, (31, e), (37, f)] ys2
        ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ (.cons ⟨Q, rfl, hf, by simp⟩ .nil)))), hrest2, by simpa using hl2⟩ hpw
    · norm_num at Q
    · norm_num at Q
    · norm_num at Q
    · exact c3 [x1, x2, x3, (31, e), (41, f)] ys2
        ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ (.cons ⟨Q, rfl, hf, by simp⟩ .nil)))), hrest2, by simpa using hl2⟩ hpw
    · norm_num at Q
    · exact c4 [x1, x2, x3, (31, e), (43, f)] ys2
        ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ (.cons ⟨Q, rfl, hf, by simp⟩ .nil)))), hrest2, by simpa using hl2⟩ hpw
    · norm_num at Q
    · norm_num at Q
    · norm_num at Q
    · exact c5 [x1, x2, x3, (31, e), (47, f)] ys2
        ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ (.cons ⟨Q, rfl, hf, by simp⟩ .nil)))), hrest2, by simpa using hl2⟩ hpw
    · norm_num at Q
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c6 [x1, x2, x3, (37, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c7 [x1, x2, x3, (41, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c8 [x1, x2, x3, (43, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c9 [x1, x2, x3, (47, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c10 [x1, x2, x3, (53, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c11 [x1, x2, x3, (59, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c12 [x1, x2, x3, (61, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c13 [x1, x2, x3, (67, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c14 [x1, x2, x3, (71, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c15 [x1, x2, x3, (73, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c16 [x1, x2, x3, (79, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c17 [x1, x2, x3, (83, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c18 [x1, x2, x3, (89, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c19 [x1, x2, x3, (97, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c20 [x1, x2, x3, (101, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c21 [x1, x2, x3, (103, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c22 [x1, x2, x3, (107, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c23 [x1, x2, x3, (109, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c24 [x1, x2, x3, (113, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c25 [x1, x2, x3, (127, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c26 [x1, x2, x3, (131, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c27 [x1, x2, x3, (137, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c28 [x1, x2, x3, (139, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c29 [x1, x2, x3, (149, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · exact c30 [x1, x2, x3, (151, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c31 [x1, x2, x3, (157, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c32 [x1, x2, x3, (163, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c33 [x1, x2, x3, (167, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · exact c34 [x1, x2, x3, (173, e)] ys'
      ⟨.cons ha (.cons hb (.cons hc (.cons ⟨P, rfl, he, by simp⟩ .nil))), hrest, hl'⟩ hpw
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P
  · norm_num at P


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := caseAll
