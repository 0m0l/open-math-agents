import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1

/-!
# The second 143 exceptional partners for A247824

Credit @para1lel. Zhi-Wei Sun's question and Chang Zhang's numerical
verification are discussed in https://oeis.org/A247824. We use the packed
witnesses from #253001 and adapt the wheel and counting lemmas of #277072
and the preceding prime-index partner step. Their sources include @ksepehr
#272451, @Eloitor #263289, @Dolcruz, Neal Patel, @i-kacba #125387,
@VestigeClub #30900, Physbuzz #9315, Daniel Veljjanoski and rleshner
(https://github.com/veljjanoski/oeis100475-palomar), and Genbox's A111291 sieve.

To reach the last band, above 75 billion, expand Legendre's recurrence twice.
In the second difference exchange the two prime indices. For each smaller prime
this leaves a list of queries on a single partial sieve, in increasing order.
The same batched sieve computes the semiprime correction at the cube root.
Finally, from these five absolute counts a segmented sieve checks the individual
primes and their ranks.
-/

open Finset

namespace RankBands
/-- At a cube-root cutoff, every surviving composite has exactly two prime factors,
with multiplicity. Sorting the factors makes this parametrization injective. -/
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card := by
  classical
  let R := (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)
  let T := R.filter (fun n => n ≠ 1 ∧ ¬n.Prime)
  let B := (Nat.primesLE z).filter (y < ·)
  let Q (p : ℕ) := (Nat.primesLE (x/p)).filter (p ≤ ·)
  have memR (n) : n ∈ R ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ Nat.primesLE y, ¬ p ∣ n := by simp [R]
  have memT (n) : n ∈ T ↔ n ∈ R ∧ n ≠ 1 ∧ ¬n.Prime := by simp [T]
  have memB (p) : p ∈ B ↔ (p ≤ z ∧ p.Prime) ∧ y < p := by simp [B, Nat.mem_primesLE]
  have memQ (p q) : q ∈ Q p ↔ (q ≤ x/p ∧ q.Prime) ∧ p ≤ q := by simp [Q, Nat.mem_primesLE]
  have least {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) : (p*q).minFac = p := by
    have hn : p*q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hm := Nat.minFac_prime hn
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a | b
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp a).symm.le
    · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp b).symm
  have pair : (B.sigma Q).card = T.card := by
    apply card_bij (fun a _ => a.1 * a.2)
    · intro ⟨p,q⟩ h
      obtain ⟨hb,hq⟩ := mem_sigma.mp h
      obtain ⟨⟨_,pp⟩,yp⟩ := (memB p).mp hb
      obtain ⟨⟨ub,qp⟩,ord⟩ := (memQ p q).mp hq
      have pos := Nat.mul_pos pp.pos qp.pos
      have bound : p*q ≤ x := by simpa [mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp ub
      apply (memT _).mpr
      refine ⟨(memR _).mpr ⟨⟨pos,bound⟩, ?_⟩, ?_, ?_⟩
      · intro r hr hd
        obtain ⟨ry,rp⟩ := Nat.mem_primesLE.mp hr
        rcases rp.dvd_mul.mp hd with a | b
        · have := (Nat.prime_dvd_prime_iff_eq rp pp).mp a; omega
        · have := (Nat.prime_dvd_prime_iff_eq rp qp).mp b; omega
      · have := pp.two_le; have := qp.two_le; dsimp; nlinarith
      · intro prime
        have := (Nat.prime_dvd_prime_iff_eq pp prime).mp (dvd_mul_right p q)
        have := pp.two_le; have := qp.two_le; dsimp at *; nlinarith
    · intro ⟨p,q⟩ ha ⟨r,s⟩ hb eq
      obtain ⟨ha,hq⟩ := mem_sigma.mp ha
      obtain ⟨hb,hs⟩ := mem_sigma.mp hb
      obtain ⟨⟨_,pp⟩,_⟩ := (memB p).mp ha
      obtain ⟨⟨_,rp⟩,_⟩ := (memB r).mp hb
      obtain ⟨⟨_,qp⟩,a⟩ := (memQ p q).mp hq
      obtain ⟨⟨_,sp⟩,b⟩ := (memQ r s).mp hs
      change p*q=r*s at eq
      have same := (least pp qp a).symm.trans ((congrArg Nat.minFac eq).trans (least rp sp b))
      subst r
      obtain rfl := Nat.eq_of_mul_eq_mul_left pp.pos eq
      rfl
    · intro n hn
      obtain ⟨hr,ne,np⟩ := (memT n).mp hn
      obtain ⟨⟨pos,bound⟩,rough⟩ := (memR n).mp hr
      let p := n.minFac
      let q := n / p
      have pp : p.Prime := Nat.minFac_prime ne
      have product : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have ord : p ≤ q := Nat.minFac_le_div pos np
      have yp : y < p := by
        by_contra! h
        exact rough _ (Nat.mem_primesLE.mpr ⟨h,pp⟩) (Nat.minFac_dvd n)
      have qp : q.Prime := by
        by_contra hq
        have qpos : 0 < q := pp.pos.trans_le ord
        have qq := Nat.minFac_sq_le_self qpos hq
        have qne : q ≠ 1 := by have := pp.two_le; omega
        have rprime := Nat.minFac_prime qne
        have yr : y < q.minFac := by
          by_contra! h
          apply rough _ (Nat.mem_primesLE.mpr ⟨h,rprime⟩)
          rw [← product]
          exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
        have b := Nat.mul_le_mul (show y+1 ≤ p by omega)
          (le_trans (Nat.pow_le_pow_left (show y+1 ≤ q.minFac by omega) 2) qq)
        nlinarith only [product,b,bound,cube]
      have pz : p ≤ z := by
        by_contra! h
        have a := Nat.mul_le_mul (show z+1≤p by omega) (show z+1≤q by omega)
        nlinarith only [product,a,sq,bound]
      refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨(memB _).mpr ⟨⟨pz,pp⟩,yp⟩,
        (memQ _ _).mpr ⟨⟨(Nat.le_div_iff_mul_le pp.pos).mpr ?_,qp⟩,ord⟩⟩, product⟩
      simpa [mul_comm,product] using (product.le.trans bound)
  have primepart : R.filter Nat.Prime = (Nat.primesLE x).filter (fun n => ¬ n ≤ y) := by
    ext n
    simp only [mem_filter,memR,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,ub⟩,r⟩,np⟩
      exact ⟨⟨ub,np⟩,fun h => r n ⟨h,np⟩ (dvd_refl n)⟩
    · rintro ⟨⟨ub,np⟩,gt⟩
      refine ⟨⟨⟨np.one_le,ub⟩,fun p hp hd => ?_⟩, np⟩
      exact gt (((Nat.prime_dvd_prime_iff_eq hp.2 np).mp hd) ▸ hp.1)
  have low : (Nat.primesLE x).filter (· ≤ y) = Nat.primesLE y := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  have other : R.filter (fun n => ¬n.Prime) = insert 1 T := by
    ext n
    simp only [mem_filter,mem_insert,memT]
    constructor
    · rintro ⟨hr,hp⟩; by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨hr,h,hp⟩
    · rintro (rfl | ⟨hr,_,hp⟩)
      · exact ⟨(memR _).mpr ⟨⟨le_rfl,hx⟩,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩,Nat.not_prime_one⟩
      · exact ⟨hr,hp⟩
  have one : 1 ∉ T := fun h => ((memT 1).mp h).2.1 rfl
  have v := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have w := card_filter_add_card_filter_not (s:=Nat.primesLE x) (· ≤ y)
  rw [primepart,other,card_insert_of_notMem one] at v
  rw [low] at w
  rw [card_sigma] at pair
  change R.card + _ = 1 + _ + ∑ p ∈ B, (Q p).card
  omega

private def band (a b : ℕ) := (Nat.primesLE b).filter (a < ·)

private lemma mem_band {a b p : ℕ} : p ∈ band a b ↔ (p ≤ b ∧ p.Prime) ∧ a < p := by
  simp [band,Nat.mem_primesLE]

private def phi (y x : ℕ) :=
  ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card

private theorem split_phi {p : ℕ} (hp : p.Prime) (x : ℕ) :
    phi (p-1) x = phi p x + phi (p-1) (x/p) := by
  let ps := Nat.primesLE (p-1)
  let sieveSet (x : ℕ) := (Icc 1 x).filter (fun n => ∀ q ∈ ps, ¬ q ∣ n)
  have mem_sieveSet {x n : ℕ} : n ∈ sieveSet x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ q ∈ ps, ¬ q ∣ n := by
    simp [sieveSet]
  have hps (q : ℕ) (h : q ∈ ps) : q.Prime ∧ q ≠ p := by
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp h
    exact ⟨h2,by have := hp.two_le; omega⟩
  have hsplit : phi p x = ((sieveSet x).filter (fun n => ¬ p ∣ n)).card := by
    have hstep : Nat.primesLE p = insert p ps := by
      ext q
      simp only [ps,mem_insert,Nat.mem_primesLE]
      by_cases eq : q=p
      · simp [eq,hp]
      · simp [eq,show (q≤p) ↔ (q≤p-1) by omega]
    unfold phi
    rw [hstep]
    congr 1
    ext n
    simp [sieveSet]; tauto
  have himage : (sieveSet x).filter (fun n => p ∣ n) = (sieveSet (x / p)).image (p * ·) := by
    ext n
    simp only [Finset.mem_filter, mem_sieveSet, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact hx)
      · intro q hq' hdvd
        exact hq q hq' (dvd_mul_of_dvd_right hdvd p)
    · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
      · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
      · intro q hq' hdvd
        obtain ⟨hqp, hqne⟩ := hps q hq'
        rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
        · exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 h)
        · exact hq q hq' h
  have hcard := Finset.card_filter_add_card_filter_not (s := sieveSet x) (fun n => p ∣ n)
  rw [himage, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at hcard
  rw [hsplit]
  exact hcard.symm.trans (Nat.add_comm _ _)

private theorem diff (x b y : ℕ) (hy : b ≤ y) :
    phi b x = phi y x + ∑ p ∈ band b y, phi (p-1) (x/p) := by
  induction y,hy using Nat.le_induction with
  | base =>
    have e : band b b = ∅ := eq_empty_iff_forall_notMem.mpr (by simp only [mem_band]; grind)
    simp [e]
  | succ n hn ih =>
    by_cases h : (n+1).Prime
    · have e : band b (n+1) = insert (n+1) (band b n) := by
        ext q
        simp only [mem_band,mem_insert]
        by_cases eq : q=n+1
        · simp [eq,h,show b<n+1 by omega]
        · simp [eq,show (q≤n+1) ↔ (q≤n) by omega]
      have ne : n+1 ∉ band b n := by simp [mem_band]
      rw [e,sum_insert ne]
      have h' := split_phi h x
      rw [Nat.succ_sub_one] at h' ⊢
      omega
    · have e : Nat.primesLE (n+1) = Nat.primesLE n := by
        ext k
        simp only [Nat.mem_primesLE]
        by_cases eq : k=n+1
        · simp [eq,h]
        · rw [show (k≤n+1) ↔ (k≤n) by omega]
      simpa only [phi,band,e] using ih

private def second (x y j : ℕ) := ∑ p ∈ band j y, phi (j-1) ((x/p)/j)

private theorem twice (x b y : ℕ) (hy : b ≤ y) :
    phi b x + (∑ j ∈ band b y, second x y j) =
      phi y x + (∑ p ∈ band b y, phi b (x/p)) := by
  have rearrange : (∑ p ∈ band b y, phi b (x/p)) =
      (∑ p ∈ band b y, phi (p-1) (x/p)) + ∑ j ∈ band b y, second x y j := by
    have a : ∀ p ∈ band b y, phi b (x/p) = phi (p-1) (x/p) +
        ∑ j ∈ band b y, if j<p then phi (j-1) ((x/p)/j) else 0 := by
      intro p hp
      obtain ⟨⟨py,_⟩,bp⟩ := mem_band.mp hp
      have hm : (band b y).filter (· < p) = band b (p-1) := by
        ext k; simp only [mem_filter,mem_band]; grind
      rw [←sum_filter,hm]
      exact diff _ _ _ (by omega)
    rw [sum_congr rfl a,sum_add_distrib,sum_comm (s:=band b y) (t:=band b y)]
    congr 1
    apply sum_congr rfl
    intro j hj
    have bj := (mem_band.mp hj).2
    have hm : (band b y).filter (j < ·) = band j y := by
      ext k; simp only [mem_filter,mem_band]; grind
    rw [←sum_filter,hm]
    rfl
  rw [rearrange, diff x b y hy, add_assoc]


private theorem triangular (B : Finset ℕ) :
    (∑ p ∈ B, (B.filter (· ≤ p)).card) = B.card * (B.card+1)/2 := by
  have h (p : ℕ) (hp : p ∈ B) : (B.filter (· ≤ p)).card + (B.filter (p ≤ ·)).card = B.card+1 := by
    have d : B.filter (p ≤ ·) = insert p (B.filter (fun n => ¬n ≤ p)) := by
      ext n; simp only [mem_filter,mem_insert]; grind
    rw [d,card_insert_of_notMem (by simp), ←add_assoc,card_filter_add_card_filter_not]
  have e : (∑ p ∈ B, (B.filter (· ≤ p)).card) = ∑ p ∈ B, (B.filter (p ≤ ·)).card := by
    simp_rw [← show ∀ p : ℕ, (∑ n ∈ B, if n ≤ p then 1 else 0 : ℕ) = (B.filter (· ≤ p)).card by
      intro; rw [sum_boole,Nat.cast_id]]
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  have he := sum_congr (rfl : B = B) h
  rw [sum_add_distrib,←e,sum_const,smul_eq_mul] at he
  omega

private theorem row (x y z p : ℕ) (_hy : y ≤ x) (hc : x < (y+1)^3)
    (hz : z*z ≤ x) (hp : p ∈ band y z) :
    phi y (x/p) = ((Nat.primesLE (x/p)).filter (p ≤ ·)).card +
      ((band y z).filter (· ≤ p)).card := by
  obtain ⟨⟨pz,pr⟩,yp⟩ := mem_band.mp hp
  have pt : p ≤ x/p := by
    apply (Nat.le_div_iff_mul_le pr.pos).mpr
    exact (Nat.mul_self_le_mul_self pz).trans hz
  have cap : x/p < (y+1)^2 := by
    rw [Nat.div_lt_iff_lt_mul pr.pos]
    exact hc.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ yp)
  have e := meissel (x:=x/p) (y:=y) (z:=y) (by omega) (by omega)
    (cap.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))) cap
  have nil : (Nat.primesLE y).filter (y < ·) = ∅ := by
    ext k; simp only [mem_filter,Nat.mem_primesLE,notMem_empty]; grind
  rw [nil,sum_empty] at e
  change phi y (x/p) + _ = _ at e
  have f : (Nat.primesLE (x/p)).filter (fun n => ¬p ≤ n) = Nat.primesLE (p-1) := by
    ext k; simp only [mem_filter,Nat.mem_primesLE]; grind
  have g : (Nat.primesLE p).filter (· ≤ y) = Nat.primesLE y := by
    ext k; simp only [mem_filter,Nat.mem_primesLE]; grind
  have h : (Nat.primesLE p).filter (fun n => ¬n ≤ y) = (band y z).filter (· ≤ p) := by
    ext k; simp only [mem_filter,mem_band,Nat.mem_primesLE]; grind
  have a := card_filter_add_card_filter_not (s:=Nat.primesLE (x/p)) (p ≤ ·)
  have b := card_filter_add_card_filter_not (s:=Nat.primesLE p) (· ≤ y)
  rw [f] at a
  rw [g,h] at b
  have add : (Nat.primesLE p).card = (Nat.primesLE (p-1)).card + 1 := by
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,
      Nat.primeCounting_sub_one,show Nat.primeCounting p = Nat.count Nat.Prime (p+1) from rfl,
      Nat.count_succ,if_pos pr]
    rfl
  omega

private theorem report {x y z a u v r : ℕ} (hy : y ≤ x) (hx : 1 ≤ x) (hc : x < (y+1)^3)
    (hz : z*z ≤ x) (hs : x < (z+1)^2) (hv : phi y x = v)
    (ha : (Nat.primesLE y).card = a) (hu : (band y z).card = u)
    {s : ℕ} (rows : (∑ p ∈ band y z, phi y (x/p)) = s)
    (eq : v+a+u*(u+1)/2=1+r+s) : Nat.primeCounting x = r := by
  have h := meissel (x:=x) (y:=y) (z:=z) hx hy hc hs
  change phi y x + _ = _ + ∑ p ∈ band y z, _ at h
  rw [hv,ha,Nat.primesLE_card_eq_primeCounting] at h
  rw [sum_congr rfl (fun p hp => row x y z p hy hc hz hp),sum_add_distrib,triangular,hu] at rows
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega

theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]

/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

def pop (b n : ℕ) : ℕ :=
  let x := b % 2^n
  let L := n/16+1
  let mask := ((2^16)^L - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega),Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi,show i < 16*(n/16+1) by omega]
  · simp [hi]

private def theta (y n : ℕ) :=
  ((Icc 1 n).filter (fun k => ∀ d ∈ Nat.primesLE y, ¬ d ∣ 2*k-1)).card

private theorem theta_eq {y : ℕ} (h : 2≤y) (n : ℕ) : phi y n = theta y ((n+1)/2) := by
  unfold phi theta
  apply card_bij (fun k _ => (k+1)/2)
  · intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    rw [mem_Icc] at hk
    have h2 := hp 2 (Nat.mem_primesLE.mpr ⟨h,Nat.prime_two⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by
      rwa [show 2*((k+1)/2)-1=k by omega]⟩
  · intro a ha b hb he
    have h2 : 2 ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨h,Nat.prime_two⟩
    have := (mem_filter.mp ha).2 _ h2
    have := (mem_filter.mp hb).2 _ h2
    change (a+1)/2=(b+1)/2 at he
    omega
  · intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    rw [mem_Icc] at hk
    exact ⟨2*k-1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩,by omega⟩

private lemma odd_hit {d k : ℕ} (hd : d.Prime) (hk : 0<k) :
    2<d ∧ d ∣ k+d/2 ↔ d ∣ 2*k-1 := by
  rcases hd.eq_two_or_odd with e|e
  · subst d;omega
  have htwo := hd.two_le
  have h2 : 2<d := by omega
  have ne : ¬ d ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h;omega
  have eh : 2*(k+d/2)=d+(2*k-1) := by omega
  rw [and_iff_right h2,← Nat.dvd_add_right (c:=2*k-1) (dvd_refl d),← eh,hd.dvd_mul,or_iff_right ne]

def roughMask (ds : List ℕ) (l w : ℕ) :=
  let x := ds.foldl (fun b d => b ||| (if 2<d then stripeFor w d >>> ((l+d/2)%d) else 0)) 0
  let mask := 2^w-1
  mask ^^^ (mask &&& x)

def scan (ds : List ℕ) (w : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, l, prev, xs =>
    let b := roughMask ds l w
    let head := xs.takeWhile (fun k => decide (k < l+w))
    let rest := xs.dropWhile (fun k => decide (k < l+w))
    let cur := (head.map fun k => prev + pop b (k+1-l)).sum
    if rest.isEmpty then cur else cur+scan ds w n (l+w) (prev+pop b w) rest

private lemma rough_bit {ds : List ℕ} {u l w i : ℕ}
    (h : ds.toFinset = Nat.primesLE u) (hl : 1≤l) (hi : i<w) :
    (roughMask ds l w).testBit i = true ↔ ∀ p ∈ Nat.primesLE u, ¬ p ∣ 2*(l+i)-1 := by
  have good : ∀ d ∈ ds, d.Prime := by
    intro d hd
    have hb : d ∈ Nat.primesLE u := h ▸ List.mem_toFinset.mpr hd
    exact (Nat.mem_primesLE.mp hb).2
  have aux (xs : List ℕ) (pos : ∀ p ∈ xs, p.Prime) (B : ℕ) :
      (xs.foldl (fun b d => b ||| (if 2<d then stripeFor w d >>> ((l+d/2)%d) else 0)) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ d ∈ xs, ¬ d ∣ 2*(l+i)-1 := by
    induction xs generalizing B with
    | nil => simp
    | cons d xs ih =>
      have hd := pos d List.mem_cons_self
      have hit : (if 2<d then stripeFor w d >>> ((l+d/2)%d) else 0).testBit i = true ↔ d ∣ 2*(l+i)-1 := by
        rw [← odd_hit hd (by omega)]
        split_ifs with he
        · rw [and_iff_right he,Nat.testBit_shiftRight,stripeFor_bit hd.pos
            (by have := Nat.mod_lt (l+d/2) hd.pos;omega)]
          have e : l+i+d/2 = (l+d/2)%d+i+d*((l+d/2)/d) := by have := Nat.mod_add_div (l+d/2) d; omega
          rw [e,Nat.dvd_add_left (dvd_mul_right d _)]
        · simp [he]
      rw [List.foldl_cons,ih (fun e he => pos e (List.mem_cons_of_mem d he)),
        Nat.testBit_or,Bool.or_eq_false_iff,List.forall_mem_cons,← hit]
      simp [and_assoc]
  unfold roughMask
  rw [Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  simp only [Bool.true_and,Bool.true_xor,←h,List.mem_toFinset]
  rw [Bool.not_eq_true',aux ds good]; simp

private lemma page {ds : List ℕ} {u l w n : ℕ} (h : ds.toFinset = Nat.primesLE u)
    (hw : w ≤ 1000000) (hn : n ≤ w) (hl : 1 ≤ l) :
    theta u (l+n-1) = theta u (l-1) + pop (roughMask ds l w) n := by
  let p := fun k => ∀ d ∈ Nat.primesLE u, ¬ d ∣ 2*k-1
  have eq (m : ℕ) (hm : 1 ≤ m) : theta u (m-1) + (if p 0 then 1 else 0) = Nat.count p m := by
    have h0 : (range m).filter p = (insert 0 (Icc 1 (m-1))).filter p := by
      congr 1; ext k; simp; omega
    rw [Nat.count_eq_card_filter_range,h0,filter_insert]
    unfold theta
    split_ifs with hb
    · rw [card_insert_of_notMem (by simp)]
    · exact (add_zero _).symm
  rw [pop_spec (p:=fun i => p (l+i)) hw hn (fun _ hi => rough_bit h hl hi)]
  have h1 := eq (l+n) (by omega)
  rw [Nat.count_add] at h1
  have h2 := eq l hl
  omega

private lemma later (xs : List ℕ) (c : ℕ) (inc : xs.Pairwise (· ≤ ·)) :
    ∀ k ∈ xs.dropWhile (fun x => decide (x<c)), c ≤ k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at inc
    by_cases h : a<c
    · simpa [h] using ih inc.2
    · simp only [List.dropWhile_cons,decide_eq_true_eq,if_neg h,List.forall_mem_cons]
      exact ⟨le_of_not_gt h,fun x hx => le_trans (le_of_not_gt h) (inc.1 x hx)⟩

set_option maxHeartbeats 600000 in
private theorem scan_ok (ds : List ℕ) (w u : ℕ) (h : ds.toFinset = Nat.primesLE u)
    (hw : w ≤ 1000000) (n l prev : ℕ) (xs : List ℕ) (hprev : theta u (l-1) = prev)
    (hl : 1 ≤ l) (low : ∀ k ∈ xs, l ≤ k) (high : ∀ k ∈ xs, k < l+n*w)
    (inc : xs.Pairwise (· ≤ ·)) : scan ds w n l prev xs = (xs.map (theta u)).sum := by
  induction n generalizing l prev xs with
  | zero =>
    have e : xs=[] := by
      cases xs with
      | nil => rfl
      | cons k xs => have := low k List.mem_cons_self; have := high k List.mem_cons_self; simp at this;omega
    simp [e,scan]
  | succ n ih =>
    let test := fun k => decide (k < l+w)
    let hd := xs.takeWhile test
    let tl := xs.dropWhile test
    have subhd : List.Sublist hd xs := List.takeWhile_sublist _
    have subtl : List.Sublist tl xs := List.dropWhile_sublist _
    have ltl : ∀ k ∈ tl, l+w ≤ k := later xs (l+w) inc
    have hhd : (hd.map (fun k => prev + pop (roughMask ds l w) (k+1-l))).sum =
        (hd.map (theta u)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      have hk1 := low k (subhd.subset hk)
      have hk2 : k < l+w := of_decide_eq_true (List.mem_takeWhile_imp (p:=test) hk)
      rw [←hprev,←page h hw (by omega : k+1-l ≤ w) hl,show l+(k+1-l)-1=k by omega]
    have e : hd ++ tl = xs := List.takeWhile_append_dropWhile
    have lower : theta u (l+w-1) = prev + pop (roughMask ds l w) w := by
      rw [page h hw le_rfl hl,hprev]
    have recE := ih (l+w) _ tl lower (by omega) ltl (by
      intro k hk
      have ub := high k (subtl.subset hk)
      rw [Nat.succ_mul] at ub
      omega) (inc.sublist subtl)
    rw [scan]
    change (if tl.isEmpty then (hd.map _).sum else (hd.map _).sum + scan _ _ n _ _ tl) = _
    have mapE : (xs.map (theta u)).sum = (hd.map (theta u)).sum + (tl.map (theta u)).sum := by
      rw [←List.sum_append,←List.map_append,e]
    rw [mapE,hhd,recE]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he]
      simp
    · rfl


/-- Descending prime list in (lo,hi]. -/
private structure Primes (lo hi : ℕ) (xs : List ℕ) : Prop where
  exactSet : xs.toFinset = band lo hi
  desc : xs.Pairwise (· > ·)

private theorem prime_mem {lo hi p : ℕ} {xs : List ℕ} (h : Primes lo hi xs) :
    p ∈ xs ↔ (p ≤ hi ∧ p.Prime) ∧ lo < p := by
  rw [←List.mem_toFinset,h.exactSet,mem_band]

private theorem pr_all {hi : ℕ} {ps : List ℕ} (h : Primes 0 hi ps) : ps.toFinset = Nat.primesLE hi := by
  ext p
  rw [List.mem_toFinset,prime_mem h,Nat.mem_primesLE,and_iff_left_iff_imp]
  exact fun hp => hp.2.pos

private theorem pr_len {lo hi : ℕ} {xs : List ℕ} (h : Primes lo hi xs) :
    (band lo hi).card = xs.length := by
  rw [← h.exactSet,List.toFinset_card_of_nodup h.desc.nodup]

private theorem pr_join {lo mid hi : ℕ} {as bs : List ℕ} (l : Primes lo mid bs)
    (r : Primes mid hi as) (hl : lo ≤ mid) (hr : mid ≤ hi) : Primes lo hi (as++bs) := by
  constructor
  · ext k
    simp only [List.mem_toFinset,List.mem_append,prime_mem l,prime_mem r,mem_band]
    grind
  · rw [List.pairwise_append]
    refine ⟨r.desc,l.desc,?_⟩
    intro a ha b hb
    exact (prime_mem l |>.mp hb).1.1.trans_lt (prime_mem r |>.mp ha).2

private theorem pr_slice {y : ℕ} {ps : List ℕ} (h : Primes 0 y ps)
    (lo hi : ℕ) (hy : hi ≤ y) :
    Primes lo hi (ps.filter (fun p => decide (lo < p ∧ p ≤ hi))) := by
  constructor
  · ext p
    simp only [List.mem_toFinset,List.mem_filter,prime_mem h,mem_band,decide_eq_true_eq]
    grind
  · exact h.desc.filter _

def summary (x a w : ℕ) (ds ps : List ℕ) :=
  scan ds w (x/a/w+1) 1 0 (ps.map fun p => (x/p/a+1)/2)

private theorem summary_ok {ds ps : List ℕ} {u l y a x w : ℕ}
    (supply : Primes 0 u ds) (group : Primes l y ps) (hw : 0<w ∧ w≤1000000)
    (hu : 2≤u) (ha : 0<a) (hx : y*a ≤ x) :
    (∑ p ∈ band l y, phi u (x/p/a)) = summary x a w ds ps := by
  have ap : ∀ p ∈ ps, 0 < p := fun _ hp => (prime_mem group |>.mp hp).1.2.pos
  have pos : ∀ k ∈ ps.map (fun p => (x/p/a+1)/2), 1 ≤ k := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    suffices 1 ≤ x/p/a by omega
    rw [Nat.le_div_iff_mul_le ha,one_mul,Nat.le_div_iff_mul_le (ap p hp),mul_comm]
    exact (Nat.mul_le_mul_right a ((prime_mem group).mp hp).1.1).trans hx
  have endpt : ∀ k ∈ ps.map (fun p => (x/p/a+1)/2), k < 1+(x/a/w+1)*w := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    have h0 := Nat.div_le_div_right (Nat.div_le_self x p) (c:=a)
    have h1 := Nat.lt_mul_div_succ (x/a) hw.1
    rw [mul_comm w] at h1
    omega
  have ord : (ps.map fun p => (x/p/a+1)/2).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact group.desc.imp_of_mem (fun _ hb h => Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_left h.le (ap _ hb))) 1))
  have h0 : theta u (1-1) = 0 := by simp [theta]
  rw [←group.exactSet,List.sum_toFinset _ group.desc.nodup,summary,
    scan_ok ds w u (pr_all supply) hw.2 _ _ _ _ h0 le_rfl pos endpt ord,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p _ => theta_eq hu _

private def marks (lo : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun m x => m ||| (1 <<< (x-lo))) 0

private lemma mark_iff (lo j : ℕ) (xs : List ℕ) (l : ∀ x ∈ xs, lo≤x) :
    (marks lo xs).testBit j=true ↔ lo+j ∈ xs := by
  have aux (ys : List ℕ) (h : ∀ x ∈ ys, lo≤x) (B : ℕ) :
      (ys.foldl (fun m x => m ||| (1 <<< (x-lo))) B).testBit j=true ↔
        B.testBit j=true ∨ lo+j ∈ ys := by
    induction ys generalizing B with
    | nil => simp
    | cons x ys ih =>
      have hx := h x List.mem_cons_self
      rw [List.foldl_cons,ih (fun e he => h e (List.mem_cons_of_mem x he)),
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,
        Nat.testBit_one_eq_true_iff_self_eq_zero,List.mem_cons]
      rw [show (x-lo ≤ j ∧ j-(x-lo)=0) ↔ lo+j=x by omega,or_assoc]
  simp [marks,aux xs l]

private def segmentMask (n : ℕ) : ℕ :=
  (List.range' 2 548).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(n/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^n-1) ^^^ 3)

private lemma fill {lo hi D : ℕ} {xs : List ℕ} (hD : D ≤ 300000) (hb : hi < D)
    (h : xs.all (fun p => decide (lo<p ∧ p≤hi)) = true) (d : xs.IsChain (· > ·))
    (bits : marks (lo+1) xs = (segmentMask D >>> (lo+1)) % (2^(hi-lo))) : Primes lo hi xs := by
  refine ⟨?_, List.isChain_iff_pairwise.mp d⟩
  have bounds (p) (hm : p ∈ xs) : lo < p ∧ p ≤ hi := of_decide_eq_true (List.all_eq_true.mp h p hm)
  ext k
  rw [List.mem_toFinset,mem_band]
  by_cases hk : lo < k ∧ k ≤ hi
  · have seen := mark_iff (lo+1) (k-(lo+1)) xs (fun p hp => (bounds p hp).1)
    rw [bits,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true (by omega : k-(lo+1)<hi-lo),
      eq_self,true_and,Nat.testBit_shiftRight,Nat.add_sub_of_le hk.1] at seen
    have prime : (segmentMask D).testBit k = true ↔ Nat.Prime k := by
      apply bit_sieve D (List.range' 2 548) _ _ (by omega)
      · intro p hp p2
        have := hp.two_le
        have pbound : p < 550 := by nlinarith
        exact List.mem_range'.mpr ⟨p-2,by omega,by omega⟩
      · intro p hp
        obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hp
        omega
    rw [←seen,prime]
    simp [hk.1,hk.2]
  · grind


/-- Exchange the prime indices before scanning the second differences. -/
private def below (xs : List ℕ) (lo hi : ℕ) :=
  xs.filter (fun p => decide (lo < p ∧ p ≤ hi))

private def parts (x y w : ℕ) (ps js : List ℕ) :=
  (js.map fun j => summary x j w (below ps 0 (j-1)) (below ps j y)).sum

private theorem parts_ok {x y D lo hi w : ℕ} {ps js : List ℕ}
    (supply : Primes 0 D ps) (group : Primes lo hi js) (hy : y≤D) (hl : hi ≤ y) (ll : 2≤lo)
    (hw : 0 < w ∧ w ≤ 1000000) (hs : y*y ≤ x) :
    ∑ j ∈ band lo hi, second x y j = parts x y w ps js := by
  rw [←group.exactSet,List.sum_toFinset _ group.desc.nodup,parts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  obtain ⟨⟨hj,hp⟩,hh⟩ := (prime_mem group).mp hj
  exact summary_ok (pr_slice supply 0 (j-1) (by omega)) (pr_slice supply j y hy) hw (by omega) hp.pos
    ((Nat.mul_le_mul_left y (hj.trans hl)).trans hs)

private theorem combine (f : ℕ → ℕ) {a b c r s : ℕ}
    (hl : a ≤ b) (hr : b ≤ c)
    (h : ∑ j ∈ band a b, f j = r) (k : ∑ j ∈ band b c, f j = s) :
    ∑ j ∈ band a c, f j = r+s := by
  have d : Disjoint (band a b) (band b c) := by
    rw [disjoint_left]; intro j hj hk
    exact not_lt.mpr (mem_band.mp hj).1.1 (mem_band.mp hk).2
  have e : band a c = band a b ∪ band b c := by
    ext p; simp only [mem_union,mem_band]; grind
  rw [e,sum_union d,h,k]

namespace ShortPeriod30030

open Finset

def cop (n : ℕ) : Bool := decide (n%2≠0 ∧ n%3≠0 ∧ n%5≠0 ∧ n%7≠0 ∧ n%11≠0 ∧ n%13≠0)

private def pop (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56)%256

private def packet (i : ℕ) : ℕ := (if i < 7 then (if i < 3 then (if i < 1 then 0x17c808228220808a208017108200220a080288201648228200a00a288200159228800a08a080200014c2882020882882820013f0a20a00a2802802801328202082208282282012520808a08808220a201190808228028228a00010c800a28808228800a010108800820228a202000f58020828008a20a0800e7a28008028220a08a00dc208202282008088200d08808020a2020822800c4820220a00a00a28000b628228820a082088200ab0208a20200808828009f208a20008a280280009228a20a00a0080822008702208088288082200079a20808220828208a006d00a00a208282280200620a08208820028a000056208828808008a202004a08a28028020220a0003e88208282280208080031228800220a20a082002608028228800800a2001a8028208820a00a08000d800228a202088288000028208a20a08a0002 else (if i < 2 then 0x30728808200a20a000202fa8828228a00200a2002ec828208820a08a08802e0202202202088288202d40208a00808a2802802c7028a00208a20828202bc202208082288080202af0820a0822880822802a2a00a00a088282280029620808808020228a2028c0200828800208a20027ea08828028028820a027208a208282082208002660a288082202202080258228820228a00a00a024d08828020820208a002418820220a200088280236828208800a082200022928028a20a0820082021d8028220808a280080210220a20a002288082020328200a008288282201f78820a08a0082020801eba20208828028208001df20a08a28020008a001d30a00a2082802822001c5008a28808220a20a01ba08208828220800a001ad022882822882080801a1a08820228a000088019520028208a20a002201898008028a20a08820 else 0x48f8228028228a00a000482a20808228820a080047608820028a202088204680808208a20a08a28045c028028220a088208045020228200808a288004450020a202082280280438220800a00a288282042d08820a002088202204208a202088088282080413a20808a08028020a040620a00a208082282203fb0808828808220a0003eda08220828208a00a03e200228828028020a003d68a08800228a0020803ca828828008220208803bc28028020a20a08a203b1082022802080822803a6008220820a082088039a28208a00800a2802038f8228820200a088000381228a202088088282037600a20a08a200280003678a20808a20828228035c200808a20800220a034f00a08228828028a003440200a288082208200337a08a088202280202032a08028828208a20a0031e8a08020028a208080312a20028228020800a)) else (if i < 5 then (if i < 4 then 0x616a008088282288208060a08a08020228a202005ff0828008208820a0805f2828028008a20a00a05e620828208220008a205da8808220220a0820805cd820220a00a00a28805c128028820008a088205b60220a0020882082805aa208820a082280280059c28a20a08a008082205908220808a280082200583220a00028808228a057700a0082882022882056d0a08a00020208820055f208828828208220a055500a28020028a002005498a20828028220008053ba08808220a20a082052f288282288008002205228828228800a08a000517820228a200080280050b28008a20a00a280004fd8028a20a0882082804f1228220808820808204e400a20a082288202204d88200a00a2802022804cc800a08a08820008a04c020200828828200a204b40208a2802802882004a8a082008282202208049c08a08808220a2080 else 0x79f20208208820228a207940208808828200a200786808a28028028a208077c00a2080822820080076f8820808220a20a080763220828008a00a00a075628808228020a08a0074a8820228200208828073d828008a20208a280073120020a20a08a2002072582280208082288080719200a20a002088282070d28a00000a280282207028820a00a0880022006f3a20208828828208a06e820808a20028008a006da0a08a2082822822006cf808228800020a00a06c408228808028a002006b70a28828220020a0806ac8088202288202080069e28820208a20a08a006928028028820808a200686028208220800a288067a08220a2020802882066d8228a00a00a008280661200820a08a0882020656282200088288202006498a00a08a20028028063da202082208280202063020808a288082208206230a08228828228200) else (if i < 6 then 0x92a0a20208028828008091d820a08228008028a090f20a08a008282282209040808828008220a2008f7a00228800228a00a08eb00828028228820a008e08a00820208a2020008d2828828208220208a08c628020028a00a08a008bb0828020220008a2808ae808220a20808228808a228228800a002208208958228820a08208820088a028a200088280082087e08a20a00a280080208708220a088208282280865220808a20800200a085920a0822802822800084e0a00a288202088000841a00a08820028a202083408828828200a20a008288a08028020820a08081a220828228220808a080f08808220a008082208030028228a00a0022807f7808028820a08808807eb00228a202088208207de8208220a0882802807d1028220a08a20820207c628200808a280080207bb082020822882820007aca00a00a288282288 else 0xab0008a20208a2802800aa320820a08a20828200a9980208002288082200a8aa20208208828228a0a8000800a08028220820a740a00a08800228a200a67008828828208a00a0a5b08a20028008a20a00a4f82208280282208080a42a28800220a00a0820a3728828028200200820a298828220820a08a080a1e82022882020802800a1128208820a08a08020a068008a20800a2002809fa228220000a28808209ed20a20a080088282209e10a00a00a2082820809d4820808a08820228209ca00208820820208a009bd0a08228028028a2009b1208a20808220220809a508a28808220020a009988028828228a00a00098aa08820228820808a0980080202288202008209738808208a20a008280966028028a20208a208095a28208220808a0880094d8220220a082288200940228a00800a288280093528800208a0082022))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xc3b20020a00a08a20820c2f8028220008a288080c22220a00a0822082820c1628800a00228828020c098820a08a088002280bfda2000882802820820bf120a00828008028a20be50a088208202282200bda808a20008200820a0bce08228828208200a00bc20a288202288002080bb5a08820028a2020880ba708828200a20a08a20b9c80280288208082200b90828228200808a0080b8408220a20808228020b778028a00a00a288080b6a228820a0880882020b5e28220208820828200b508a20a08a280200280b44220a08a2002022800b3900808a28808000a20b2e0200228828220a000b1f200a28828228820a0b1408208820220a20200b078808828208a208080af9a28028028a00a00a0aee20808228220808020ae28808020a20a082200ad5808208a00a00a2880ac828228020a08808820abc0228a00208828820 else 0xdc10808228220808a280db7800220200a0802880daa28028a00200a28820d9f0220820a08a080200d9222882020802882820d8608a20a00a08028020d798a20008a200282280d6d220800a08808220a0d5f20a08028828228a00d550800a208282088000d48a08a0082022822020d3e08028820008a00a00d318a28008028a202080d24a2082822022080880d1728808220820a08220d0a8820228a00a00a080cfe028228820808a0800cf320208a20200828800ce68208a202088280280cd8028a20a08a0082820ccc00220808a28808220cc002208082288202280cb3a00a00a2082802880ca820208208820020a20c9d02088288082088200c8fa08228028028220a0c8408800828228220800c788a28000220a20a000c6d228008228800a0080c6028828208820a00a00c540820208a202088280c47828208220a08a080) else (if i < 10 then 0xf4da20808200a20a0020f4028828228200200a20f338820228800a08a080f27820020a2020882880f1a28200a20808a28020f0e8028800a082208280f0322822080820880800ef720a20808228008220ee98a00a00a288082280edc020a08808820228a0ed020208820820208a20ec40a08a280280280200eb8a08a2082020820080ead00a28808020a20200ea08228828220a00a000e92a08828220820a0820e8708820228a20008800e7a8828208a00808a200e6e028028a20a0022080e6308028220808828800e558220a20a082208280e49208200a0082882820e3c28020a08a08820220e318a002088280280080e25820208a28028000a0e1820a00a20828228020e0d0008228808220a200e00a08208828220a0080df400a28028228820800de90a08800228a002080ddb820828208a20a0820dce20028008a20a08a2 else 0x10d408028828228a00a010c70a20828208820a0810bc208820028220208810af28800208a00a08a210a480280282202088201096828220220808a288108b00220820a0822802107e8228800a00a088281074208820800a080202106828a2020082880820105c8a20a08808028020104da20a08a208282082104120808a288082202010350a08220820228a001028a002288280288202101d08a08800220a202010108828828208020a081002028028028a20a08a0ff600820228220808a20feb8008220820a002280fdf808208a00a0082880fd228228820208a00820fc60208a202088088280fbb200220a08a2802000fae28a00808a20828020fa48200008a208082200f95a20a0822882802880f8900a00228808228820f7c0a08a088202282200f6f008828028208a20a0f6400a28000028a20a00f598820028228020808)) else (if i < 13 then (if i < 12 then 0x125e0a008288082288201250a08808820228a202124508820028208820a012398a28028008220a00122da20820228200008a122228808020a202082012148828220a00a00a281207828228820808208811fc20228a002088008211ef8208a2080822802811e2028a20a00a20808211d5282208088288082211ca0220a0802082820811bda00a00a28820228011b120a08a080202288011a50208828828008a201199200a28028020a202118d08a208282280208011808208808220a20a081173208828228a00800a116728028228800a00a0115c0800228a20208028114f828008a20a08a200114208008a20a08a208211368228220808828800112a220a00a082288200111d28a00200a280282211110820a08a088202081105820200028828208a10f820208a08028028a210ee0808a0002822022010e1800a28808220a208 else 0x13e5820008a08020228a13db20200808808200a213ce0a08828028028a2013c2808a20828208200813b608a20808220220a013aa8228820028a00a00139ca28808028820208a1391088202202202088213838828208820a082281378020028a20a08a000136c28228020808a280013608200a20a002288081353228a002008288282134728820a08a0082020133a0a20208828828208132d220808a28020028a132000a08a208280282213160008228808020a201308a08228808228800a12fc00228828228020a012f08808820228a2000812e3828020208a20a00a12d728008028820a088212cc0828208220800a2012c0808200a20208228812b328228200a00a088212a80220800a08a08820129b028a200088288282129000a00a08a200280212838820a082208280281276220808a08808220a126a2080822802822820) else (if i < 14 then 0x157228a202080088280015658a20808a280080281557a20a00a208082282154a20808828808220a2153f0a08220820208a001531a00a28028228020a152608a08820208a0020151a0828828008a20208150ba28028020a20a08a1501008282200208082214f58808220a2080820814e9828228a00800a20014dd28228820a002088014d10028a2020882880814c4208a20a08a20028014b708220a088208282214ab8220808a28800220149ea00a082280280288149300200a288282008214870a00a088202288201479208028828208a20a146e08a08028020a208014628a200282282208001455a28808220a00a080144820828228a00a0022143c0828008820a08a0814308002282202088288142520208200a088280214188028a20208a20820140c220220808a28008213ff20820a082288282013f18a00a00a08828228 else 0x167f0000000000002000167028828228820a08a016638820228a200088281657028208820a00a280164c08008a20a008208216408228220008a208081633200a20a082088282162720200a00a2882022161c8800808a088200281610a00208820828200a160320a082280280288215f70a0822080822822015eb808a08808220220815df08028028228a00a015d20a28800228820a0815c7808020228820208815b920828208a20a00a215ad8028028220208a2015a1820228200808a088159508020a202082288215888220a00800a28828157d228800a082008202))))
private def withinPeriod (n : ℕ) : ℕ :=
  let word := (packet (n/2048) >>> (80*((n%2048)/64)))%(2^80)
  (word >>> 64)+pop (word%(2^(n%64+1)))

def wheel (n : ℕ) : ℕ := (n/30030)*5760+withinPeriod (n%30030)
private def check (r : ℕ) : Bool :=
  wheel (r+1) == wheel r + (if cop (r+1) then 1 else 0)

private def valid (lo len : ℕ) : Prop := (List.range' lo len).all check=true
private theorem glue {lo a b : ℕ} (u : valid lo a) (v : valid (lo+a) b) : valid lo (a+b) := by
  unfold valid at *
  rw [← List.range'_append_1,List.all_append,u,v]
  rfl

private theorem halve (lo n : ℕ) (h : valid lo (n/2))
    (k : valid (lo+n/2) (n-n/2)) : valid lo n := by
  simpa only [show n/2+(n-n/2)=n by omega] using glue h k
private def covered (lo hi : ℕ) : Prop := ∀ j, lo≤j → j < hi → check j=true
private theorem checked {lo hi : ℕ} (h : valid lo (hi-lo)) : covered lo hi := by
  intro j lower upper
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨lower,by omega⟩)
private theorem joinCoverage {lo mid hi : ℕ} (l : covered lo mid) (r : covered mid hi) :
    covered lo hi := by
  intro j lower upper
  by_cases h : j < mid
  · exact l j lower h
  · exact r j (by omega) upper

private theorem c0 : covered 0 938 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c938 : covered 938 1876 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c1876 : covered 1876 2814 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c2814 : covered 2814 3753 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c3753 : covered 3753 4691 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c4691 : covered 4691 5630 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c5630 : covered 5630 6568 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c6568 : covered 6568 7507 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c7507 : covered 7507 8445 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c8445 : covered 8445 9384 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c9384 : covered 9384 10322 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c10322 : covered 10322 11261 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c11261 : covered 11261 12199 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c12199 : covered 12199 13138 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c13138 : covered 13138 14076 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c14076 : covered 14076 15015 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15015 : covered 15015 15953 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15953 : covered 15953 16891 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c16891 : covered 16891 17829 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c17829 : covered 17829 18768 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c18768 : covered 18768 19706 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c19706 : covered 19706 20645 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c20645 : covered 20645 21583 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c21583 : covered 21583 22522 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c22522 : covered 22522 23460 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c23460 : covered 23460 24399 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c24399 : covered 24399 25337 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c25337 : covered 25337 26276 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c26276 : covered 26276 27214 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c27214 : covered 27214 28153 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c28153 : covered 28153 29091 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c29091 : covered 29091 30030 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

set_option maxRecDepth 16000 in
private theorem allrows : covered 0 30030 := (joinCoverage (joinCoverage (joinCoverage (joinCoverage (joinCoverage c0 c938) (joinCoverage c1876 c2814)) (joinCoverage (joinCoverage c3753 c4691) (joinCoverage c5630 c6568))) (joinCoverage (joinCoverage (joinCoverage c7507 c8445) (joinCoverage c9384 c10322)) (joinCoverage (joinCoverage c11261 c12199) (joinCoverage c13138 c14076)))) (joinCoverage (joinCoverage (joinCoverage (joinCoverage c15015 c15953) (joinCoverage c16891 c17829)) (joinCoverage (joinCoverage c18768 c19706) (joinCoverage c20645 c21583))) (joinCoverage (joinCoverage (joinCoverage c22522 c23460) (joinCoverage c24399 c25337)) (joinCoverage (joinCoverage c26276 c27214) (joinCoverage c28153 c29091)))))

private theorem wheel_shift (q r : ℕ) : wheel (30030*q+r)=q*5760+wheel r := by
  simp [wheel,Nat.mul_add_div (by decide : 0<30030),Nat.add_mul,Nat.add_assoc]

private theorem cop_shift (q r : ℕ) : cop (30030*q+r)=cop r := by
  have m2 : (30030*q+r)%2 = r%2 := by rw [show 30030*q=2*(15015*q) by ring,Nat.mul_add_mod]
  have m3 : (30030*q+r)%3 = r%3 := by rw [show 30030*q=3*(10010*q) by ring,Nat.mul_add_mod]
  have m5 : (30030*q+r)%5 = r%5 := by rw [show 30030*q=5*(6006*q) by ring,Nat.mul_add_mod]
  have m7 : (30030*q+r)%7 = r%7 := by rw [show 30030*q=7*(4290*q) by ring,Nat.mul_add_mod]
  have m11 : (30030*q+r)%11 = r%11 := by rw [show 30030*q=11*(2730*q) by ring,Nat.mul_add_mod]
  have m13 : (30030*q+r)%13 = r%13 := by rw [show 30030*q=13*(2310*q) by ring,Nat.mul_add_mod]
  simp only [cop,m2,m3,m5,m7,m11,m13]

theorem wheel_succ (t : ℕ) :
    wheel (t+1)=wheel t+(if cop (t+1) then 1 else 0) := by
  let r := t%30030
  let q := t/30030
  have split : t=30030*q+r := (Nat.div_add_mod t 30030).symm
  have item := allrows r (Nat.zero_le _) (Nat.mod_lt t (by decide))
  have step : wheel (r+1)=wheel r+(if cop (r+1) then 1 else 0) := beq_iff_eq.mp item
  rw [split,Nat.add_assoc,wheel_shift,wheel_shift,cop_shift,step,Nat.add_assoc]

private theorem cop_iff (n : ℕ) : cop n=true ↔ ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n := by
  have ps : Nat.primesLE 13 = ({2,3,5,7,11,13} : Finset ℕ) := by decide +kernel
  rw [ps]
  simp [cop,Nat.dvd_iff_mod_eq_zero]

theorem count_rough (t : ℕ) :
    ((Icc 1 t).filter (fun n => ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n)).card = wheel t := by
  induction t with
  | zero => decide +kernel
  | succ n ih =>
    have interval : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have fresh : n+1 ∉ Icc 1 n := by simp
    rw [interval,Finset.filter_insert,wheel_succ,←ih]
    by_cases hp : ∀ p ∈ Nat.primesLE 13, ¬p ∣ n+1
    · rw [if_pos hp,(cop_iff _).mpr hp]
      exact Finset.card_insert_of_notMem (fun mem => fresh (Finset.mem_filter.mp mem).1)
    · have no : cop (n+1)=false := Bool.eq_false_iff.mpr (mt (cop_iff _).mp hp)
      rw [if_neg hp,no]
      simp

end ShortPeriod30030

private abbrev short13 := ShortPeriod30030.wheel
private lemma short13_ok (n : ℕ) : phi 13 n = short13 n := ShortPeriod30030.count_rough n

private def short17 (n : ℕ) := short13 n - short13 (n/17)
private lemma short17_ok (n : ℕ) : phi 17 n = short17 n := by
  have h := split_phi (by decide : Nat.Prime 17) n
  have eq (k : ℕ) : phi (17-1) k = phi 13 k := by
    have same : Nat.primesLE (17-1) = Nat.primesLE 13 := by decide +kernel
    simp only [phi,same]
  rw [eq,eq,short13_ok,short13_ok] at h
  unfold short17
  omega

private def short19 (n : ℕ) := short17 n - short17 (n/19)
private lemma short19_ok (n : ℕ) : phi 19 n = short19 n := by
  have h := split_phi (by decide : Nat.Prime 19) n
  have eq (k : ℕ) : phi (19-1) k = phi 17 k := by
    have same : Nat.primesLE (19-1) = Nat.primesLE 17 := by decide +kernel
    simp only [phi,same]
  rw [eq,eq,short17_ok,short17_ok] at h
  unfold short19
  omega

private def short23 (n : ℕ) := short19 n - short19 (n/23)
private lemma short23_ok (n : ℕ) : phi 23 n = short23 n := by
  have h := split_phi (by decide : Nat.Prime 23) n
  have eq (k : ℕ) : phi (23-1) k = phi 19 k := by
    have same : Nat.primesLE (23-1) = Nat.primesLE 19 := by decide +kernel
    simp only [phi,same]
  rw [eq,eq,short19_ok,short19_ok] at h
  unfold short23
  omega

private def short29 (n : ℕ) := short23 n - short23 (n/29)
private lemma short29_ok (n : ℕ) : phi 29 n = short29 n := by
  have h := split_phi (by decide : Nat.Prime 29) n
  have eq (k : ℕ) : phi (29-1) k = phi 23 k := by
    have same : Nat.primesLE (29-1) = Nat.primesLE 23 := by decide +kernel
    simp only [phi,same]
  rw [eq,eq,short23_ok,short23_ok] at h
  unfold short29
  omega

private def short31 (n : ℕ) := short29 n - short29 (n/31)
private lemma short31_ok (n : ℕ) : phi 31 n = short31 n := by
  have h := split_phi (by decide : Nat.Prime 31) n
  have eq (k : ℕ) : phi (31-1) k = phi 29 k := by
    have same : Nat.primesLE (31-1) = Nat.primesLE 29 := by decide +kernel
    simp only [phi,same]
  rw [eq,eq,short29_ok,short29_ok] at h
  unfold short31
  omega

private def first (x : ℕ) (ps : List ℕ) := (ps.map fun p => short31 (x/p)).sum

private lemma first_ok {y : ℕ} {ps : List ℕ} (h : Primes 31 y ps) (x : ℕ) :
    (∑ p ∈ band 31 y, phi 31 (x/p)) = first x ps := by
  rw [←h.exactSet,List.sum_toFinset _ h.desc.nodup,first]
  simp [short31_ok]

private theorem full_phi {x y D v a c t : ℕ} {ps : List ℕ} (s : Primes 0 D ps)
    (hy : y ≤ D) (hl : 31 ≤ y) (f : first x (below ps 31 y) = a)
    (sc : short31 x = c) (g : ∑ j ∈ band 31 y, second x y j = t)
    (ok : c + t = v + a) : phi y x = v := by
  have h := twice x 31 y hl
  rw [g,short31_ok,sc,first_ok (pr_slice s 31 y hy)] at h
  change short31 x = c at sc
  unfold below at f
  omega


/-- Encode descending odd primes by half the gaps between neighbors. -/
private def gaps (f : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, rest => rest
  | n+1, p, v, rest => f p :: gaps f n (p-2*(v%64)) (v >>> 6) rest
private def raw := gaps id
private def marked := gaps (fun p => p + 300000*(if p%6 = 5 then (p+1)/6 else (5*p+1)/6))


namespace FineRank

private def tally (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56)%256

/-- One rank at the beginning of every 64-bit word. The byte-level
transition test below verifies every offset used by the lookup. -/
private def packet (i : ℕ) : ℕ := (if i < 37 then (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x22d28008200020a000002250828208a00200000021b800008800a08a08802140002022000802880020d0200a000082200080206028200000820808001fe202208002280080001f6082080822080020001eba00800a00828228001e220800808000028a201de020002000020800001d4a00028028008800a01cd088208280000008001c40a2800002022020801bd008820028800000201b7000280200002088001af082002022000880801a8028000000a08220001a10800802020820080019980002208082200080191000a20a002008002018620200a0082880822017d8820808a0080020001772202000280080000016f20a088080200008001680000220808008220015e008208008220a208015600208828200000a0014d02208202280008080146a000202088000008013e00020200a20a000201358008028a00208020012b008028020808a208012508200000a0002800011b0208200200a2882001160080008080080200010d288200008208202001050a00200a2000002800fb820000200828228200f2200088088082208000e90808008008228a0000de800828808228800200d9008000202082000000cf0000828008a20a0800c6a00008020020a08200be200202082008080200b5800002082020822800ac800020a00a00828000a22822002080820880009a02082202008088000091008a20008a200080008728a00a0020080022007e02208088208080200073200808220028208a006900800a208282080200610a08200820000a000056208808808008a202004c0882802802022020004288208082280208000036228800200a20a082002b08028228800800a2001f8028208820a00a080012800228a202088288000028208a20a08a28ac else 0x3fe800808820008000003f5082080202282002003ef0820008000020a0003ea020000000800a00203e120808008200008a203db080020020020820003d6000220000000a20003cd200088200088088203c7022000020880002003be008800a08220028003b4282202082008080203ad8220000a0800020003a9020800020000020003a100a0002802002802039c000800000020882003942008288002080200038e008080000282002003898000008020020008038080080820022080820379088280280000002003718808000800a0820003690202288000080280036328000a000002200003598020a00a0082002803542000200008008080034b00220a0802880002034602000000080202200342000a00000820000003382020082082820082033002082080280080200327a082008000202208032108a000002008008003198028020200200a0003118208002088202000030c08800008200000020307000800880000820002fc028028220a08800802f5202082008088000002ee0020a2000020802002e3220800200a28828002de008000000080202202d7082000000882800802cea00008a08000020a02c420800a208082082002c0000000880020080002b9208200028200200002b2002288000200202002ad080880020800000002a48208280082200008029b08008000a00a088202910800228020808228028b008020800200208002862000000080022002027f82288000008080000277220a000080080082026f00820a08a000200002670820808000820028025f000008a20800200a025800008208820000a002520200208000200820024c200a008000000202024208028028200a00a0023d0a080200000200000234a200082280008008) else (if i < 3 then 0x5b4022020802802800805af000808200000000a05a6202080000082282205a00000028000020a20059a000008800008200a05920082002820880020058d82008000088000000581828820208200208a057d00000000800800a00577002802022000020005710002002200002208056d08000000a000008005658000820a08008800055e00882000800800820559008002000280000205520220800800808200054c220808800000200005452000022802802000053e0800a200002088000538a00a00800008000005310802080820002020052a0a00000020800a0805230008282080208000051e000080202008000205170008220800a00008050f80000882080080880509002082202000008005038000000a0002002804fc008020008a20000204f7280000008080000204f0002000822802020004e6a00200028808208804e1000080080002002204da020880802820000004d1808828008028200004cd00a000000280000004c60020800020200a0804bf000820008800800a04b8080082200208080004af882002800020882004a9028000020200a00004a020020800a0882002049c000800000000880804952002008002080082048b08a00000a280282004850820800208000020047ca20008808000200a04762000020002800820046e020880082020022004678002208000208008046100000808020a002004590028828000000a0804540080202208000000044c20800008a00200a004458028008800008800043c020208220800820804330822022020800082042c0028800200a000200424200800008a0082020421002000000008200004198800a0880000002804140202080200000200040b208002288002208004040008228028020000 else 0x76520020a002008200007618000200000020800075a220000a08200000207552880000000002800074c80008082088002280746a200000200000082074100800028008000020738000882082002822007340008000000008202072c082088002082002007260a28800000000008071c808820028a002008071600820000a002008007108020008000800220070900020820080880080702002002008082200206fa8020000a0082080806f1028020a08800020206eb080200008208002006e40200200a0802000806dd200808220020200006d9008002200000008006d2020020880802080006cb000208808028000806c5080088202000200006ba880880820822080806b4220008000800200206ad200082282000000206a48000000a20a0822006a000800080020080000696200280208088088206910028000200000820068b008a000080200200068700000a080000200006808020000220008220067b800000000800008a0676008002080002200006700a00a000000088000669000028020208a000066108a20008000200a0065c00008080202000080653a08000020a00a002064b288280200002000206450808200020800200064080020002000802000638080080202082080206320000220800a00020062c008000000a0880020626200208000008080206210200200a000000080618820808808800008206130020882000000080060b0208220000028a000604008820808200200005fc08a088082200000005f60020020020a0020005ef808020000820008805ea000202008202000005e1800820822000082805da020020820200020805d1280080208082088005ca820002080022002005c3220200800a20000005bd0880020800002002)) else (if i < 6 then (if i < 5 then 0x903a00000000a00800008fa08808220000200a208f4082020880000020008ee800020200200028008e8080002000082200208df002880020822082008da020000808008800008d120a008002280082008ca0a0020020080820008c3000a00000820200a08be000008200202000208b7000882800800802008b1200a00820000200008ae000000000208200008a68208008200a00800089d000820020820a082089400820228a2000800088e88282000000000200888008020200200020808800802002080082880087a0000a0000820002808750002000000008282086f2000080020800022086a02000008200080080865000000a28008000008620020080000800000085c00082208002000200855208008008200200808510080802000002000084d02000002088000000846020028000a200080083e20020000220808820838080020022000080808318002002002000288082a200280002002280008220220820800808020081a020000208028828008140002020020002802080e8a000000200000280805220800a00008020a07ff00a080080200008007fa0800a0080000800007f2a08000020028020207ed00020800000a002007e80a0000000880020007e0a00028220000800807d900008020020a082007d28800020800800a0007ca020228820000808007c2202082200008280007bf000002000080800007b7028800a08000808007b1000200082008082007aa002000002082022807a32008000208280008079c00008208820000a0079702088080000008000792a080080000080000078d088008200200000007848828000200220a00077f02800800880000000778208202080002008007720000208220000028076c8002082208000000 else 0xa9f08000088002080200a9a20080002022000000a9308800028208000800a8d08280080000202000a8b20000000020000000a8408808020800008200a7e00280200008002200a7402022882080820800a6c20020800208800820a6702002208002000000a5e020020a0082080820a5720020000028808200a5002002000208202080a4ba0000080000002800a4320a08000000228800a3a0208820020008a200a34200a0800002002000a3000020008008000800a2c0200008000000a000a2520000820820080020a2028008020000800000a190800020a202000200a1480800080080020000a0b08008200808a20020a03802822080802000009fd200a00008200020009f6082000002080282009f2000000020880000809ea820200008028008209e320200a080080200009dc0808a0002820000009d5000028800020a00809d000008020000a002009cb002082020000020009c4208020028000208009bd00000008800808a209b9800800800020000009b2000220000800a20809ab00220800a000280009a28208800800a08800099c2008208002000200099700820200008000200990020080880802800009892200088008002080098220800a0080020020097d000802002002800009740002280280280202096d08a00000020a200009668828820008000000095d020008008220808a095700000008200008a209540000000820200000094d800008200800028809450802082020880002093f00082002000008280938000000808a280200093100a0000880080802092a0200008a0080820009260202000000000280091e002000280082288009180800a0080020020009130080000280080008090e00820000000800a009088020020028000008) else (if i < 7 then 0xc2a20a20208008828000c2088208008280080280c1a22000022000820000c1420008000808220000c0f0a080208000000000c08a0000000802802020c0408a00000000000200bfe0808020000a000080bf8008000000800a00a0bf300820020020800000bed88080002200080000be5820208a00000a0000be020200800000008800bd700088202088280080bce208800a08a2000000bc800220a00020000200bc480008002080000000bbda0000000802802800bb800200000828000020bb102002088000280200bad00000082000002020ba800000008000a20800ba308200280000008000b9f20800800000000800b9800800028800800220b9108280008008002080b8a00020820000082880b8400008200008028020b7d8000a002008200200b7820020000820000800b6e00020a08228028200b668a002000008202080b6200000020800020020b5d20000800000200220b5802008000080200200b5080820080820800080b4a00200808000220200b430220000008a00a000b3c20080002080020820b3608020200200000820b3188080008000000200b2a020020220008a0000b2320020000808828000b1d82008002000208000b1602820000080002820b1000000808800820200b0a00200080200082080b02020008820020020a0afb00208a00020000220afa00080000000000000af0a08220808000800a0aeb00008000208020200ae48800020028a000000add00002020882020080ad700000020800a08020ad108000082208002000acb80020002000022800ac500200000200a08800abf0200800008a008000ab902002000080882000ab400200200820020000aaf88002000200000200aa902080820800800000aa50080800800020000 else (if i < 8 then 0xdb3000020000000a2080daf00208000000020800da80200200a080008080da1220a0000022800000d9b08820800800800000d940a002080280200000d89220a08820020008a0d8300208a00000000220d7e08002200002008000d77a08020008000a0000d7000a00008020820200d688a080000280002080d6300802020082000000d5f00000008000808020d5b00080280000002000d56008200000a0000800d4f20028a00000800800d4900088202080008000d4400820000802080000d3c08a00800228000020d3902202000000000000d3400000022880800000d2d20000220828008000d2500002088082280200d1d808800000220a2000d1600828808000a00000d1000080280208008000d0a82000820000000820d0508000020220800000cfd8000200200a008280cf702802002020800000cf220200820000000800cea02088202002080200ce502082080000000020cdf00020000a20008020cd800202002280000280cd400020000880000080ccf00a00000800008200cca00088208002000000cc3a0082002000080080cbd08200820020200000cb30a20008220820a000caf00800800800020000caa28000020800000800ca608000082200000000c9e02820880080022000c9a08000800200000020c9582002000082000000c8f000800a0800002020c8820000800800820220c8480000002088000000c7f20000802000020080c7620208008028028800c7100080008082080000c6b80820080002000080c6408008020028200800c5b0820800208020a080c5700002000002000880c5100000208a20200000c4d00080002002000200c4682002020000080880c4008000820000220800c3a02200008008280000c340208008082008000 else 0xf3f02008002002002000f3602882800820020080f2f00020220020808200f2a80002008202000000f2280800880080880800f1c20028800000220000f1582280208000200000f1100000020802000020f0a00a00000820808200f0400202080080200200eff02020000880000020ef900800208000028020ef400080208200000200eeb00022880820082020ee608008000200800800ee00a000080208008000ed9a08000020a2000000ed308008208000a00000ed100000000208000000ecc00000002000822800ec400220000008228820ec000280008000000200eb802802000880082020eb400200008020008000eac88208000080280080ea702080000082000020ea200000008008220200e9a0200208808020a000e9420082800000880000e9000000020000a00200e8b08000082000200080e84208000028a0000080e7f00800000200008a00e7908080202000080200e72808208000a0000800e6c00208800a08000000e6400208200008280280e5e008800a0020000800e5920200008000020020e5282008002008082000e49a2000802082820000e4400800228000000800e3c0800a008200288000e3a00000000000022000e3500828008000020000e2f00008200002208080e2900800022000080820e2308000028000a00200e1b8000228020a008000e1702020080000080000e0e00008220208a20020e0680282202080008000dff22020000802080800df920220000000800220df208008002000082280dea800a0020802002800de800000000800000800de108088080280002000ddba0000000820800080dd408028000220020200dcc8020008208800a000dc5200028200020a0000dc000800020000008820db88000000a20208808)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x10ba002008208000008210b3000880080022820010ac208820020008000810a7088080080000002010a40a20000000000000109ca008000200208082109700008000800a008010900808208800800800108b00022880000000081087000002208080000010840000000208200000107e20022080002000021077200202080280000210718800800820800000106b800000a08000220010650020880800020002106002000000200088201057208200828028200010510080800802020020104c00208080208000001045808808000000808810410080000020020800103a8020000200a0880010360000002008088000102f080200200080288010288000a0000822002010232000000000080282101c280202008080200010140a20000820008208100d820200800000008a1009000088000002000210020800820000200a200ffc00800800020820080ff700820020000800800ff080008000280202080fe8028808200020a0000fe028008020000a08020fdb00000282200080000fda00000020000000000fd428228000800000000fd002000208000080000fc622822000880082020fc100200000a08008000fb902202082008002200fb600000082000000080fb200200020808000000faa08002288000088200fa680000000000802020fa000808020208000800f9b0028008000a000000f9800080000002000080f9128000000820208020f8a0008008000a008280f8182002802020020880f7a20220800008000820f7600008002002000080f6e020a20000a0002020f6928000000220000200f6308000082000280200f5e20080080000800080f5920000200800000220f5202008000282008200f4c000820000008800a0f440882002800802080 else 0x12432000000000208000123c088008088200080012358020200020808008123000080880000802001229202002280002002012230200008028008800121b000208820200a20012170000080800080020120d8228008008220808120a0000002200000002120500000020a00800201203800000000000002011fb028228820200000011f420008a002008080011ed8000000a0880802011e7028000800820020011de282200002088002211d80a0080802000020011d4000a00000800200011cd00000000020228a211c9000082000000022011c3800008000020200a11bc000208002280208011b70a20000000a0000011b2200008008200000211ab08020008000808a011a9800000000000000811a30282000008080080119e2000002000800082119a002002000080800011962000200080200000118f08800a00200008201189080020080082020011838202080000280000117c000088200280202011770000220800208000116d808200808020a202116708200800020a000011620008000020020a00115e2000002000002008115308800208a2080822114c000002882080082011460080200208080008114108200a000002000011378008a0020022082811330200200008080000112d002002080280200011270800008a20008000111ea00200a2082000801117008082208080008011110a08000000220200110b00020802800002021107008000000082002010fd0808820008220a0810f7220008000000208810f1000282080008008010ec080020080000002810e6008028200000208010e2202000000008000210da002082000802882010d2200a00208a00020010cc20a008002200000010c6022000020880800010c08208000200002002) else (if i < 12 then 0x13b50008000a2020800013ae020020020008228013a808020800a000200013a50208000000000800139e020800a00a008000139600a202008008280013908220800028000000138a000000a20020028013850000880800022000137e08080000282088001376000208828200800213710020000022802000136c80080002002200001366028008000200800813610080800020000022135c08080008200000081356028020000800820013520002000020820000134b00002202080088081346200020808000020013402002000820000802133b8020800a000000001332a200002280280002132c00000a200080208013260200808020020800131d0080208202082208131a000000080002008013130a00800028200008130c0280080000202082130620808020000800201303002000800020000012fa020028820208808012f400208000000a080212f1000002000022000012ee000020000020008012e8002002002008202012e20000a00a0880000012db000a00208800008812d5000080088280008012cf020882000800020012c9a00020808020000012c2080088080200208012bc020882800000080012b7800020000000a00212b1008000282000008212ac802000002020080012a5008008a008000208129f202000000088280012990200200a000008201294000000200808008212912080000000000020128a80002080200202081284a200000000080088127f20800200000008021279080022080800020012738000200080280002126e0022002020080000126a820802000000000012638208002008002002125c00020000a20200a01256080022020000880012528002000000002080124a28000200000a088212468000000008200020 else 0x15320082800000022020152c002802002800020015242200202280202000151f0880000002000880151800202088208002001512008000a002088000150c2800002000022080150800008002002008001500208200a00208000214fb080000008088000214f5000000880882020014eea00200208020020014eb000002200002000014e50000008808020a0014e0000000020200200a14db000008082200200014d48000020020a2000814cf020800008200008014ca000200280208000014c3082002000080022814be000020200200020814b808200000a008200014b1802802000820080014ab028000200000028214a60000080882000800149f8020800020808200149922000800800800021491208080008282002014880200a088282080001481008000020028a002147e0000080000880000147782000280200200081470a200000200208002146d2800002000000000146780280088008000001460020220000a002080145b000208002000280014540208020200820020144f0000002002208002144c00200008000800001447080080000880000814420000008288200000143a00a08800800200821437000000002800020014310082080000088200142a088000202202008014250008800200a0000014200088200080000002141900008208000a088014118020208020200028140a800200a000008280140400000020008a00821400800000080020800013f9200800808008820013f2288000002008280013ec800080020002002813e6800000820800200813e1200000000080280213db0a0800000800022013d3008808000220020a13ce000280000288000013c9082800000802000013c4a00020200000008013bb08828200020a0020)) else (if i < 15 then (if i < 14 then 0x16b1000a00000020008816aa00a00808020000a016a40008028008200800169c208808008008020216960022000800822000169100000082208000081688208020020a00a00216832800020002000800167b082022800000882016758000080208000280166f200082008088000016690220000800a0800016630200000080288080165a20a00200a208002016540820800200020200164f8202008000002000164a008008000000288016440200a00000028020163f00080880002000081638080200282082000016330020028000000208162f2008000080002000162728820000a2020000161e8000020820208a20161980820800000800001612002002208002080216090208a00000828028160502080020080000001600082002000080200015fb800020020002800015f7000800800020200015f000808a280002000015ec080000000802080015e5200a20820000000815e0080008000080202015d98000008200220a0015d4000020020200008815ce20008020200000a015c9080000022020000815c5000220000000800815bf082080008000008215ba022000000082080015b4008000a08200020015ac00a200088008280015a50220008a20000020159c000208200028220a1597000002088200080015900808808000208020158d20000800000002001588000200200088008015820820020000200808157f00000802002000001579280202080000008015718008008820000a08156b82000022020000801565082000008082200015608000000800a00008155a2002000002200082155120820a0022800002154d0000a000008000081549800000800000200215422000080882000022153e000082000000880015382008000280280000 else 0x181e0000020208000028181800082000882800001813000208080000202018100000808008000000180a0002000280200202180700000808000000021801080800880000820017fd000000020200820017f408a200280280002017f1080000000020080017ea020008200a20000217e4208080008002008017db002802802080820817d8820020000000000017d2080082002002200017ce000002020800080017c9200020008020000217c3008208002000002217bf0000800a0800000017b9820200000000028217b200200820800008a017ac0a0820000000022017a6200220008000200817a20020800002020000179f0000808000800000179a020000020020800817940800020880020800178c0808200000a088081787000028220800000017822000822000080000177c02200200000288001773208a00000a008082176b08020200a08020201769000000000002020017618000088200280280175b200080008080202017540008820800200820174b208028000020a00a17460020800800880000173d8200020228220200173c00000000000080001737000000280008082017310020208000800820172c8080002200000080172600200a000008208017220020820000008000171c000220000028028017140802080802800802170e8800000200020220170c0000000080000008170320a002088082200016fd0a0002880002000016f5a00800000208220216f0080088002000008016eb022000000880000816e6200028000200000816df208080200002080216d8882020000080020816d0808220020200800816cb002202200000000216c60208000800a0000016c1028000008020800016bd080200000008002016b60020208020800028) else (if i < 16 then 0x198a000280000200008019840000028020008820197e80020020080022001979000088002000208019750028020000800000196e200800008828800019650820020880802802195f0000808020000228195b000808200000020019550080020082800020194f0800a08000220000194a000208000200a0001946080008000000202019410020008008a000001938020820220200800a1935008002000000000219300008020800000028192c00820000000880001928202000000000208019228000a00008808000191e00002080820000001918280008002280000019130800200008020008190d8000002200082080190a20000200000020001906020002082000000018ff008220028000800218f9088200202002000018f08200808020820a0018e9008808028000200218e1088280280200008018db002020820000082018d5800208800008800018cc28020020a002008218c4020802080022800818c0000220000000820018bc00000800a000080018b8000020000880020018b2820000820808000018ac00a00000000028a018a60a0000000802820018a00082000002202008189c00000808000200801896002002020080080818920000200088000008188b200082080200082018858020000800200820187e0000082200082208187a0800000000820002187700008000000088001870008800808a000002186d000000000200082018688200a000080000001860a20a008000080002185a008002208080000218520808008828008200184e20002080002000001849008080200008200018460820000000200000184020800002082000801838008202080208082018328800220800008000182a0282088000008088182300208800a0800002 else (if i < 17 then 0x1af800800000020000001af600200008000000001aed0a280202088200001ae5808800000a0020881ae008000000220000221add0000000000008a001ad580820020000822801ad000000800a08000801acb80200000000208201ac5000000a0080802021ac300000008000800001aba8020208a080280001ab680000000002820001aaf00800208800020821aa902000280080088001aa420080000820000081aa100200020008000001a988808020008200a081a9222000002882000001a8f00008020000800001a8c80000200008000001a8702800020000080081a8108228000000008021a7c00082000000280081a7700800080082002001a7300800000020808001a6b82200088288000001a6520080800080020081a5e00200800820020821a570008a080202008001a5320080000800000081a4e00008008008200201a460a008080080208081a4000800822022000001a3720800228200a00801a3280000200002088001a2e00000800020002801a2720008000800a28001a1f00282002002200281a1a02020000800000821a1400220208020020001a0e08000002200080281a0880080880000002081a02200080280200002019fe020020800000080019f6a00820020200220019f2080000002008002019ec0200020208000a0019e5020020220800200819e0080000088202000019da800020080000822019d5028008820000000019d2202000008000000019ce800020000000800819ca220200000200000019c3288002080088000019be822020000000020019b6a00008208000028219b3000008000200080019ac0808a0880002000019a7200200020000000a199f00a208280080200019980208800220020200198e800828000820808a else 0x1c6982002008200282001c6300080820000022801c5c20208008020208001c5702082000000008201c5180082000020022001c4b00000808020a00801c4600088000208008001c4220000800082000001c4000000020200000001c3b00202082000000081c35008000a00008a0001c2f08220020000220001c2682200208080088201c20220800a0080000001c1d00820000200000001c1688000008208080081c0d20020082802002881c0900008220000000021c0500008088002000001bfe00822002002820001bfc00008020000000001bf688008002002200001bf0020800008020a0001be928000028a00800001be400002282000008001bdd000020a00a0022001bd800208800800800001bd082088008080008201bc920002020080082801bc208200208200020021bbe80002002000200001bb720000082880820001bb300808000800200001baf00002200000208001baaa0020080000080001ba208828000200820201b9b08280080280000081b9282082822802000001b8a20800000a20200221b8700000200008000081b8082020880020080001b7c00020200200800001b748000800800a080281b6c020020a0020002821b6500200800a00800221b610a000080000002001b5d80020002000002001b5720200000800008821b5200008008280080001b4b20802800002002021b4600000820028200001b400a080080208000001b3b02002820000080001b3500820220020200001b2f80000202202080001b27828000a2000820001b2028000a20800800001b1a80082008008000081b14020a2080000000801b0f00200a00008008001b080020000a008002281b02200200000008008a1afe00000a00000020021afa0800200020200000))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0x1ddb00200220008020021dd300088008088280081dcd02820000080082001dc600220800008800221dbd0820a080008202201db7000a00a0800000801db200800a00000000821dab02008088080008201da4000008008028a0021d9e08a00000200200801d9900088002002200001d9500002020020020001d8f00820020820008001d8a8000000a002080001d8400820800000802801d7e00008020a00800021d7900002208002200001d7420002000020000821d7008000a00008000001d6b88200008000200001d62a2000080880020821d5d00808000020000a01d5800080008080280001d5400802000000080021d4d08000028220800801d4a00208000000000081d43a0080002080000881d3f08028000000000801d378000000a20a088001d3280000022080002001d2f00000800200020001d2902002000002208201d2420800000800802001d1c28800208800008201d170200200a080000001d0d82080022002820821d0a00808000008000001d050000208000008a001cfda0020080020802021cf808000800020020201cf10020008008820a001ceb02002002820020001ce720000020000008801ce100000002202002281ce000000000000080001cd820220800008208801cd002202200080088201ccb00002000080802801cc308000a00a20808001cc180000000200000001cb9800a0020080020821cb300800008820028001cae02000080002202001ca8000828000000a2001ca208220000000820801c9d02208080000200001c95008008020a2020021c8f00828020800800001c8900282000208000081c8480000822000080001c7f00200200808800001c7900080200082008081c7502800000880000001c710080080020800000 else 0x1f4480002800080020001f3f20808000020000801f3a00002202002002001f32800008a0020020881f2c00028020200808001f2600000002088288001f2220802020000000001f1d00820000800020021f1702000000280082201f10800800000808200a1f0d00000000008200801f060008a000202008201f0200000800800022001efa08208000028a00801ef38a200200200000081eeb020000220820a0021ee800000000800200021ee08008020800208a001edb02002802000002001ed220008a20a00208001ecc00282008088000001ec700802000020080021ec200000a00028000021ebe80002000008000081eb900020800082002001eb320200000808200801eac08008280200280001ea480022080022820001ea000008800000020801e9d00080080002000001e95a0080820800000881e9000000008a00200021e860820008a002082281e8202000002020020001e7d00000000000a28801e7700200200000288201e7022020020080002801e6c20020800000000201e6802000000080002081e61800800a2000800801e5a20200220008020201e5500088200080002001e4fa0000002020820001e4800828808200000801e4480008000008000081e3f808000000000200a1e3c00000000200200801e3500202280200002201e2e00800080020820881e2a28000000000200021e2602080208000000001e2022080000800080021e1900820a00020028001e120020a002008080081e0e000000a0080000021e0b00000000800008201e0500002088200008201e0100080002022000001df908028008208820001df50a000200002000001def80000802020080021dea00808000820200001de580002200000008201de10000088002008000) else (if i < 21 then 0x20a8080080800000000020a30000280000208002209d00000000208820a020990a0000020020000020940080002000208080208e08000028200008802086082800822000020820810000200008082200207c0000800020002880207780280008000000202071020a000000280002206e00820000000008002065882020802002820020610000008008002002205a002080288200002020550200200820020000204f800a008200080000204b00820000000000a020460a00000008000a0020410208000002008002203a080082002208000220350008220000a0000020320000200000008080202b00200a002088000220230008820208208020201e008200a002000000201728000000a208080020130000008000808020200ba00800808028000820060000820882000000200002000008282080001ffb00020800000880021ff700000008200200801ff180080002200200081fed02000020000080021fe820020000020000a01fe400200200000080201fdd02800022020020801fd808000a20000200001fd400000200002080081fcb02082080820082801fc620800000200028001fc100008008000002281fb802000802882800881fb600000200000000021fb100002000202200201fab80880080000080021fa708200020000800001fa10800000200800a081f9f00000000802000001f9628008208200008a01f910000028a000008001f8e00000002080002001f8608220200800008821f808020000a000008081f79208800a0820000001f7500200000020800201f700200a008000000081f6b20000080082000021f6220808a00800220801f5c08080200280200001f5900000000020800081f5100a08020228800001f490028800200820a00 else 0x2210080002000288082022080000808a088200202202820008800008000821fc20200a080000080021f5020082002802002021f0008800808200000021ec00000000020200a021e50a2000020800080821dfa08000008a00000021d7208282002008002021d1000802080080022021cb008208200808000021c7000200200080200021c1022020000020880021bc220800200000000221b6000200088208200021af8800a0020802000021a8220208220000020021a30080020000800082219d00080208202008002193000a288282200008218f000008200202000021880000020008a208082184000000028000a00021810000000800000802217c0008200000a0800021780000088008002000217308000000000a0082216f0000200200000028216b00022000800800002168000202000000000221640020000020008020215f000000200008008a2159008002200280008021530800208000008220214f2000200002000008214a082200000080008021428800028000220808213a808000020a00a080213320000028800000a2212b0828000820a000082126020200000008020821222000880000800000211c800002000822000821162002200002280000211000a0080000082800210a0000a00020028008210580000800800002022100200000280002002020f9020080800802880020f5000000000020220820f2082000002000000020ec800880020080020020e7808000220020000020e4000000280000008020dd080820020000082820d8000020200800200820d3202002000080200020ca8020200a0022802020c4000800800228800020bd208202088000000220b7022000880802000020b0820800228000000820ab2020000000002802)) else (if i < 24 then (if i < 23 then 0x237a8200000002000280237500000220a0080000237080008202000200002369028020008808800023602022000802802022235c80008000080000082357000a00000800000a235300000800008000a023510008000000000020234d2000008200002000234708a2000002080000233f8228828000800000233a000808008000008223350800000002020880232d0800008a000082282328028020000000800823220802000080082800231b020082020820000823172080000000000202231208000000a0802000230d82000008200000082305a20200008020020222fe00a008008202000222f70008200808200a0022efa00200828008800022e9000200200280208022e6000000000880020022e0800828000000800822d520028008a202082222d0080020002080020022ca000020000808220822c328000800200a200022be020080000080880022b9000820000008020222b5000002082000000222ad822080880002002022aa000000020800000222a32000802882000020229f0800220000200000229b80800800020000002297008080200000008022918228000000200200228b020008200000008a22852000020080080022227f0820228000000008227a000020820808000022750022082020000000226c82008000088280282265028200000a00028022620000000002000802225d002020020800000822570008002088200080225100008000820200a0224e000802080000000022492000080000208200224300a0000800820080223f0a0000800080000022380008002288008008223300020220000000a0222c0000008a200008282229008200000000020022240002020080800080221c8008020008a0880022172008002000008200 else 0x24da0a0000002002080024d5000820208000000824d2000000008002080024cf002000020000020024c9820000020a00000824c3002082000080088024bd800000000880802824b7028a00200020000024b2280208000000000224af000080000080020024aa000a00000000228024a200008a0802022800249e00080080280000002498008820020020800024910020082822800000248d0000800000a00008248a0000080002008000248320000008020a00a0247f8000008020008000247c0202000000008000247420008a2020082000246f8200000800008800246b2000000002088000246308a00000a0080802245d0820200a080000002457820000008820000824530000000002002820244f00002200000080202447000220808020220824430800800800020000243d0200000200020a0824370000002202002088243200000200a0080080242c0028008020200200242a000000020000800024240820080000022002241e0028000800a008002417020820800008020224132002000000000820240c0a00a08020000008240502080822082000002400000000080002202223fb000820002002020023f6200808800008000023ee08808820000a002023e8082002020080020023e4000008008020800023dc008082082200008223d58008200800a0020023d0000200800800008823c9202288008080000023c3000820020882000023bf000200a00020000023ba088002000200000223b2822000880800022023ac220800000800008823a9002000208000000023a30a00000020200820239a008020028008a00a2397000200000008200023908000828208200000238aa00008000000a08023830882002800080002237f0020200000200800) else (if i < 25 then 0x2649200000008080000226440200200028200000263d0008280202200200263608a080200002002026310800020008a000002628a08028000800808826212002800802000820261c00080202200000082615008220800000a20026110000802020000800260a00282200088000202605200200008020020025ff080008088000202025f9020000022880020025f2a00208200800020025ec002008080080008225e6000880082020080025e0000020828208000025db000000200288200025d5802002802020000025cda28800020200008025c8080000082002008025c2082000002000820825bf800208000000000025b9002080002080080225b4800800020000082025af200000008820000225aa200002000000202225a60000800000008028259e020008a080202008259a002008008000000225920808028008000a20258d00802000020002082589008088000000200025830020800220800200257e0280000200002080257a000000200202080025750008000800a0000825710200000002080008256c200002208008000025648220820200020800255e00820000002002822558280002008008200025540800008008800000254b22080880800002882548000002008000200025430000808000020220253d8002088000280000253a002000000200200025340a08020200800000252e008020200000200a2526280080208002088025210000200200008220251b0082002000080208251208028000a00a2080250d022800020020000025080282000008200000250100020a002280000224fc000020800002800824f7200000200000200a24f3000080200080080024ec080082080820080024e4200808800028020224df00000800008a2000 else (if i < 26 then 0x27a20080000000280202279c080208002080002027948820200008028008278c820800a200200008278500000a208000282027810008000000020a00277e20800080000000002779000280082000200027728208800200800200276c0208080008008080276a000000200200000027650000028200800020275f80000020080802082759002200000008208227560000000008200020274e2280202088080000274b080002002000000027428220200820828000273d22080880000000002735202080280080280027310800800000208000272d0082000000080200272a000080000000208027258800008008000800271f8208002000208000271a08008020000a000027138800000a00200820270b0280008002082088270420200a200008080026ff800080000022000826f8000200a08200800226f3000008008280080026f0000000020000820026eaa00200000800008826e500a002008200000026e0000882800000800026da008820020028000026d4088208000280000026cd082080020020020826c4228028028800800026c0000082008002000026ba0800000a2000002826b7020008000200000026b2000008000088008226ad002002080800000826a5200000808220820226a22000020000800000269e08008002080000002697a00200828800000026922020002000800800268f0a00000000000020268a800200000000820826880000002000080000267f0828808028000208267c0000000082000080267700800200000a000226728000000220800800266d0200200008002200266a00020a000000000026650000200000a20800265f20880000000880022658080000088088082026530800008a00020000264d2008002200000280 else 0x28fa082022882000802028f4800000a00800a00028ef080002208008000028ed000000000080000828e7000a00800008020228e1202008002200200028df000000800002000028dc000200800000000828d5002088080080008228d3000000080000020028cc008200008200820828c308020008028a00a028bf080080022000000028bb008020000220000028b700000200a000008028b0002802002020880028a9800008220000a00828a300000200a0002802289d02008000002088082897008820000008020228920082000080080020288e00002000080280002886000a00800828200228810080820000020080287d020020000020020028748000088280288002286b08200800208a20202867800000000820000828608280000202008008285c00800028000000202858000002082080000028540000080008002200284d20220020008a000028480000a200008000202843200200000a000080283e08800000000020222839800080800080020028308208080288080002282b000008088000280028260200800020000220281f0080288080002008281b000080200088000028148200020208020008280fa008000000008002280820020008200000a22804000820800080000027fe820000200208800027fc200008000000000027f8002800000002080027f5220200000000000027f0000200002088080027eb080020000000822027e6000808000800020227e2200080080000000227dc000880002802002027d6a00220000200200027d000020008000a202027cc020002000880000027c5208828200000008027bf00020008a000008227b7880800820000882027af020020a20200200827ac280000008000000027a70000a20800000020)))) else (if i < 32 then (if i < 29 then (if i < 28 then 0x2a5700808028020a00002a5002200282000208002a4e02080000000000002a4820808208000800002a4400080080000002082a4000000080020080802a3b08000220200800002a340020220008a200002a2f00822000800000022a2a00000208220800002a240a008000200200202a1d80020820080020022a1900208808000000002a1400082000080200202a0d008a0002802000082a0908a00000000800002a050200800000a000002a00008000008020000a29fc000002002202000029f8080020002000020029f2000000a00808a00029ee200280000000008029eb800000000002080029e1220000200228828229d8288008082080002229d10a0000800802800829caa20800200008008029c2008008008282202029bf000020000800080029ba800000808008000829b700a000200000000029b2000880000082000829ac000020000a00208229a8280080008000000029a4082000020000080029a10000200000082000299a00000a00200a088029940000820a00800020298b228220008020808029860020000802000802297f0200808200800028297c20000000800800002976200002200082200029730000820000200000296aa08200800228200029630080802820800080295f00280200000200002959000808200220008029540800820022000000294d00082002002002282947800008000008808829450002000000002000293f0008220008200020293b000000a08020000029352802080000880000292f0000208000828020292a8008000000002208292600a0000000002002291d0200008808208a202917200800028000800229130000002820800000290d0208000220000a00290b008000000200000029030882002080020820 else 0x2bb800000020880800002bb020200008820220202bac00000200280008002ba620800800002080022ba400000000200000802b9d8220000020800a002b9780080022020000802b9400000000020000222b8d00082280000008282b88000020000a0800082b8500008000000020022b7f00002208082200002b79000000a00a2000802b7400020000208008022b6d0a200000080282002b66000a0020080820082b5e20800008820020a02b5900008280080008002b55000a0000000002082b4f08000028020020802b4b8a000000000000082b4620880020000020002b3f28020200000a00802b3a08000002002008082b3302800080020802802b2f00008800000020802b2b80202000000080002b24200a2000820000022b1d20200200820000222b1788008080000200082b1200020002080800082b0d20a00000000008202b0708008008000282002b0400820000800000002b0100020008000000202afa0a280000080008082af400802000882000802aef08000008200800802aeb80200200000000202ae500822002000880002ae000000200a00200802ad980002008000208282ad602000000000082002ad108000200000828002ace08000000280000002ac3a00808a2002822002aba20808008800200a22ab20a082080202080002aae00002000800082002aa700208000200a20202aa200080202080000082a9d020008000000a0082a9a00000020200000802a950000000a000082082a8e828020a0000080002a8808020020008008022a8400008000080280002a7e20882000080000802a7808220000000028202a7402200000208000002a6f20000002002002082a6b00000800800208002a630200a000202202202a5e208000000200000a) else (if i < 30 then 0x2d1a00282002008208082d1600000020020002022d1100a00000800020202d0e00000080280000002d08000a00a0000800022d0120000020800020a22cfb02002080002208002cf600000002822800002cf108000800008a00002ceb08000082088008002ce5008008028a0000002cdf20800028000800202cda00080002002000282cd102822820080022002cca00008800a00208022cc600200002080008002cc420080000000000002cc128000008000000002cbc82008002008000002cb520000022802002802cae00800a08008208002ca808080008202080002ca220002082800020002c9b08000008028020a02c9380208202200008082c8f00880800000020002c8a00000020200a00202c8780080008000000002c82020008a0000080002c7b28208220000200002c720008a20200a008082c6b02002080800880022c6620820800000008002c5e8800200a000202202c57000a0020802000822c5200008800800008022c4d02082080080000002c4a80800000020000002c4400008800200220802c4080080000200008002c3b80000820082000002c3500800200800200822c3100200088200000002c2a020000820800a0082c2500028200000208002c1f0200a008080200002c1a020a0000000802002c1220000a00808800222c0c00200080280080082c0602000800002802802bfe20800a20000208022bf908000080000208202bf3a0002000020080022bf100000000008000202bed0a000000200000082be8800000000200800a2be228000008000008222bdd08000000008088202bd9008000000a0000082bd128028800200200802bce82080000000000002bc920800000000880022bc208a20800020020002bbc0800800800028008 else (if i < 31 then 0x2e7600820020800008022e730000000000000a082e7000800880000000002e6920000220808820002e6482008008080000002e5e20020080002802002e5a00800000008820002e5300200008288202002e4e22000802002000002e4920000000008020222e4500082088000000002e3d80020002022880082e3a00800000200000802e3580088000080200002e2d80080000822080882e2828020000000008802e210020228200000a002e1f80000080000000002e1920200800a00200002e1202008208002088002e0a20880020080802802e0508220000208000002e0000008008008000282dfc02000000800020022df600208000808008802df208000200080200002dec80880080002020002de508008028008220002de180000000202008002ddaa2082020000000802dd620000020020008002dd188280000008000002dcd00802802000000002dc900208000008800002dbf8200a20a008200082db800022000882000822db520000008020000002db102000002008200002daba0020002000022002da420800800800228002da200000000000088002d98a08a00000020a2082d9400200000028000802d8e0020008200a008002d87020808200a0000022d8500800008000000002d7e00200002202088202d7900020020080800802d7600008000008020002d6f02202200080088002d6900002000022880802d6308200000200820202d5e00208008000202002d58a0000002880000802d5120008828008000022d4902008208080082202d45000a2000000020002d4008008800020000202d3a08000080200202082d3700800002000000802d3100820200000808202d2d00080200008002002d2782000000080822002d220802020000000880 else 0x2fd4808800020000800a2fcf00000820220020002fce00008000000000002fc8020008000a0020022fc308800008800200002fc000000200000008202fb7820000020a0882802fb328000000200800002fad02080008082200002fa602082020020080802fa000800a00800008022f9a88002082000000082f9380000080082820022f8e00008008028000802f8a08000008000082002f8300080080822002082f7f08000820000800002f7a00088082000200002f75a0002020800000002f7120020000000008022f6b00000208202002202f6800800800000000802f6300000a00a00000802f5d02282000000200082f55228020200a0800002f4e20220208800008002f490a000008000200082f4320000002000022822f3e20008000000020a02f3902002208000200002f3300000082820002022f2f08000020020020002f268008020208a00a002f2080802800080000802f1a00008200220000222f1780082000000000002f1282002800000020002f0b00200820208a00002f0600202000088080002f01000800a0000002802ef920000208220820022ef200208000280082202eeb02000000882800822ee600800008800200022ee00000a00020200a002edb20002000820800002ed700828008000000002ed300208002002000002ecf20000820000080002eca08020200000000222ec30808020820000a002ebf80000020000800082eb608208020a08008022eaf80208202082000002ea802822080880000002ea320200200000800202e9f82000000208000002e9a80000880000020082e9500008008020000222e8d0a002080200282002e89000a0080002000002e8408200008200800002e8080000280000008002e7c2280000000002000))) else (if i < 34 then (if i < 33 then 0x312a000080000800800031242002002000080208311e00200a008080200031190000008800000a2031132000008002080208310f00a0000000800020310b02000002002008003105000808000a2020003101000080000002002230fe882000000000000030f9000208800200008030f5000008200002000230ed8000000a0882002830e8208000000028800030e1208200080008082030db800080020802020030d6000200000000228230d0200008208082000030ca000082002800880030c8200000008000000030c3002200002008008030be002802000020020030b8000000200820a00230b2080002200202000230ae800000002000800830aa008000a00000800030a50820020000000880309f80000200080088083099000000a002008280309200800008a0802020308e02000000200200083089800200220000000230822020820080022000307e08008200002000003076200008820228000230730000800020800000306d8a080002000200003067000000000a20a008306000020028220200803058082000802080880830558000200000000008304d202288008008080030490020000000a0002030430208000080088200303e08000a00020008003036880000820082022030330000008000002200302d20800200000220803029000000800802800030260008000200000002301f0080082820800020301a08280000002002003014a00000000020008a300e08008020800800023009882000800080000030030280080208000080300020000200008000002ff98008220200a000002ff302822080002000002fef00200808200000002fe802208082200000082fe2000a0000802020082fdf00000008000020802fdb0200028020000000 else 0x328b0000020000000002328780080202000000003281200a002000080080327e0800000002002000327b000000020080800032740200082000082208326f0020800002002020326b0000a20000000800326800080880000000003261088000200082202032590200008008220a0832548008000000208002324e20000020200a000232470800008a0020002832420000200200088080323d00020800000008823237800000020020802832320008200088000002322b08200000a08008203227020000000080820032218000002008202080321c00a00000000228003218020000880000080032138002080000008200320f0802080800000000320a08200082008000003204220800208000000231ff000080080008082031fa000020882000002031f2008208800208820031ee280002000080000031e9820000080080000831e2020220808200000231dc08800800a000000231d9802000000000002031d2000000828808200831ce00a080000000000231c7020880002802020031c3000028000000020231bc00028008208000a031b70028000000020a0031b3000020008a00000031ab200080082208088031a48020000a00808020319c800020220008a20031940820020080822080318e80208000002200203188008020008200800231832002000800000820317e000080082000002831790200080208002000317600000a000000000231700200028008208000316c00080802002000003168008008200000200031618008828000220000315a008020028020008231512082822020080080314e00002000008002003145008028a002000288314000020800a0000080313a02280002008000203134000a208002000200312d00200a0022002020) else (if i < 35 then 0x33e6200000220000000033dd08820000a202088033db000000002000020033d5008000220000028833d2002000000080200033cf000000000002002833ca220800200800000033c4088200000288000033be022000000800802833ba000800a00000200033b500800a000002000233b1000000000802820033a7a00020808208820233a5000000200000002033a00020000208200008339c00802002002000003399008080000200000033938000000020808208338c000220800200a080338800000800800a000033810008220200808008337c00800080000802803377002208002008000033710000808028000220336a000808020000228233650000000800802802335d0200a0880022002033572088200200080000335200008008020000a0334d0a000200002000083349800000200820000033450800820000000080333d88200008202082003337020200a00200800033312800022000000802332b00082000008208203329000200008000000033242082000000000802331e00002002280000283318800000a08800200033122000082002800020330b0a00200000020a203304008800008028020832fe08020800000020a032fb002082000000000032f3220000220800008a32ee088200002000080032e8800820022000020032e2020020800200200832db200080208002088032d7800080000800800032d3000000a00220000032cd000002008088200232c8800000880002000832c3200808008020000032be208000200200080032b8000082080802020032b2208200020000a00032ac00000808020020a032a9000800000802000032a2008020208800000a329c000080208002002232950800028200008820328d000220a208000208 else (if i < 36 then 0x35390a0000000802022035338002000002082008352d008080082208000035268020000028200a003520200008000800800a351b000000080202080235170000008000a0000835120000288200000200350c2020022000002800350600000202082200083502008200000200800034fe208000008000200034f80a2020000080800034f3020208000020000834ed000088008282000034ea000020000002002034e3008200800020a00234de008008000008202034d90a0800020000020034d3800020200820800034cf200200002000002034c80008200020008a0834c1000200a00a00008834bb000288002000280034b7000082000080002034b2000000208800808034ad00020800a200000034a60a0020800082800034a0200008220000000a349b002002000000288034940800228020008020348c80880802020082003487008080200002002034830000000008800208347f0008082000000008347b20800200020000003476000820020020000834710000208000082080346a20028000008020823466000020080020000834610288000000008080345c20020000008008203455082080020800802034512000000088080000344b00200008000220823447020800002800000034418002000280002008343c00800800228000003437880000002020000834310088080200008008342c208200008000080034260000228a0000080034230000008000000280341f2000002080002000341980002208000208003415000000200000028234100000000002882020340c8020800800000000340680020080800800803400202000280000200233fb020002000022800033f2800200808220a00233ed082008200008000033e90820020008000000 else 0x3697200208082008080036910820800008000220368c8000002080280000368720008a0000000080367f0200820000208a20367a000020020020000a3675082200200002000036710008000000020a00366a000800228000a00836650082800000020080365e0820220a00200000365980020800000020803654080280000080000236510008020000000008364d02000000020880003646288008008080002036410820008200000200363b0000008088002082363600008a200000008036310208000028008000362a000000808000a20a36250822000002000080361f0008000008020a08361a2008202002000000361408020200000a0002360e0008000200a008203608000208200000a0083604000008008000088035fd8020000a0022800035fc020000000000000035f7288000080000080035ef0a0080802802800035e9820a00000008000235e100008a080082002235dc080000802020080035d5200200800020020a35d2008000002000200035cc802002820080000035c2828028008020200a35bc200002082008002035b6800000022020002835b0820200000800020835ab282000002002000035a60200a0000800080035a0008a008000280000359928800000820800023596000000082000002035900208002200200008358b00a0020000802000358408088008200082003580000808000000a000357c00800000020800203577000082820000080035712288080008000000356c08008200a0000000356800202000200002003565000020020000800035610000020000882000355b000800080082080835552202000088008000354f2080020002802000354a800020022080000035448008002088200000353f2000800082000002)))))) else (if i < 55 then (if i < 46 then (if i < 41 then (if i < 39 then (if i < 38 then 0x37f2000008200200820037eb28020020000a000237e7002020000002002037e2200800008020008037dc08a208000000002037d6802000880800002037d0000800008008020a37ca008000088202000237c60000800000008a0037c1200000800008020237be080080200000000037b8822080000002000837b2228000020200008037ac008080280002000237a6080020880000080837a20200280000080000379a28200000a00828003797000080000800002037932080000008000080378d0082020000080022378800008008200202003781800800a008000088377c00200028000000a037780000a20000008000376f8002008282082200376a080008000002208037650000000228200200375f0280000280208000375d00020000020000003757000000082020882037540080002002000000374f0002020000800880374c00200000082000003744220a00a008008000373c20020208200820023737800000080800820037318200008200000082372c20a0080080000000372b00000080000000003725800220000208000237200022880800000000371c00000202202000003714820828000000200a370d00008000020808a2370700280200008082003702800200000208200036fe000002008002000236f88020820000a0000036f2008800000828008036ef002000000000280036e60a00208a0080022036e3220008000000000036de008002208000080036d7020080800820082036d4208000000008000036ce08008000200a200036c7800002802802000836c3000000028000000a36be00000020a200080036b8800002820000022036b3008008800a00000036ac002200200080208236a60208000808208000369e0288200008200202 else 0x393f0a000200082200083938028800000000a082393300000020000a0802392d00280002000088083927000220820000208039222000880020000002391d0028020000808000391a208000000000000239120880020082800802390d822000000000820039090200008200080000390400008220000200203900000080002000880038fb200000020008800238f8080000000008008038f1020802802800080038ee000008000000008238e8008002002208002038e1802020880080020038dd808008000200000038d8000208002008008038d10200000808a0802038ce020000008020000038c7202000080288000238c4020020000002000038c0a00200020000000038bb208000008000200238b7020880800000000038b0800028000008220238ab002008000002208038a58020008200000a0038a10008082002000000389b00008028000200a03898080000000000080838920280008000088200388e0002082000020000388902280008000200003884000800a000008200387b08800800a280082038728800a00a08800020386c22000800002020803867002080000200002238610a00200008208000385c000808800000a00038580002002800800000385400000202008200003850a000200000002000384720808008800808a038418008000200808800383d0202200200000000383708000200800028803833000800000020002838300000000000080202382c080002008008000038250000200a2002002838240200000000000000381d2080080880802000381802000080280002003815000808800000000038140000000000020000380d0028800000a00a003806020020020220008237ff20000008200808a037f70808220000808220) else (if i < 40 then 0x3a9300000808000020203a8e08000200202200003a8a00020000820020003a8308220820200200003a7f00208200008000003a79200000008a2020003a7300000200020a08023a6f00000088008002003a6b82002800000000003a6608020800008008003a5f8200200a000088003a5b02802020000000003a5600a00000000828003a5008202000280000083a4a02000020082002023a4300000820808020a03a4000000088080000003a37a0080880022080083a3108208000020200203a2b80080202000200083a2422000002882000083a1f20000200020800803a1b0008200000a000003a1900800080000000003a1100228020208208003a0e00202002000000003a0c00000000800000803a0720000800800008203a03000000020880800039fb820a00200800000a39f6008000000282200039f3000080800000800039e9008828020200a00a39e7002000000008000039e2080002800800080039db808000220a00008039d6088200088000000039d1802820000000000839cd800008020008000039c6282008002080000239c1000880000022002039be000200000000808039b9202200080000002039b2800080082080820039ac020200200020028039a9000000200000088039a40008a00020000200399e2002208000202000399700228008000800a039900200820020800a003987a0082800080080883985000002002000000039800808000a00000020397a02000080020820083976002080200080000039738220000000000000396d20080080020082003968008002088000200039610020000028828200395b0002000280080202395800000a000000000239550800008008000000394ea00220008200000839460082880822080000 else 0x3bdf00002080080880823bdc00a00000000000023bd60200000a080080083bd300020000800000083bcc20008000020208a03bc908002200000000003bc500820002000000083bbe08008000020a20203bb980208002002000003bb3000028020020a0003baf00000028200200003ba900202000208002203ba3008020000000a2083b9c08008220800008803b948200a202000008083b8f20800020000800803b8920000000008820223b838a000080008080003b7ea0000000002800083b7800008020008028023b6f0008008808220a203b6b00000882000020003b6900000000008000803b6402000000200202083b5e820000000820a0003b5800008000a20200023b5400080080200008003b4d80002080020020883b4b00000000000800023b4600008000080088203b4320000000800002003b3f08200800000020003b3988200002000002203b3502080080000800003b2d00200000028228a03b2a00000208002000003b2400020802002800023b1c00828020208800803b1600000080208202083b1120000000002080883b0b00800020800800223b0880002080000000003b0380022000080800003aff20200200000020003afa00008002088000083af402822000000002803af108000008020000003aee00008000200200003ae9000000a0802002003ae500200008800000803ae002000008200008203ada008020000008a2003ad600800820020000003ad300080002008000003acb208000028800a0083ac520000008020808203ac000200002002008083ab9008008000a0082803ab400020200808020003ab000280000002200003aaa22000080020800803aa100800800228828203a9f00000000008000203a972000080080282082)) else (if i < 43 then (if i < 42 then 0x3d3188200202000000003d2c00000802020820003d2600020220208008003d2000088008088200003d1a000a2000002000823d1308020000828008203d0f02202002000000003d0880080082002802003d0220000008020228003cfd0200800800000a003cfa00800000000020023cf600200008200000803cf180280002000000083cec000008028a0000003ce708000000800800a03ce100002288002080003cdd80000000080022003cd800008200000800823cd202000208082008003cca22020000022082803cc420200000008820023cbf00002000008202083cbc00020800000800003cb520800a00000020823cb100080200000082003cab000020000220800a3ca508028820008000003c9e08200080088002083c9680880020802020083c9300800000200008003c8d80280002000082003c8780002020000800883c8200000020808220003c7c8220000a000000083c7700082080820000003c7020820200028000203c6b00002000280200083c6422020082080000803c6000808000800200003c5a08080000202208003c5680020000000800023c5200800000220200003c4a88008282080000083c44000008020a00000a3c4000008000220000803c3b80000200008002203c3600802880020000003c3008028800800200003c2b00008200000200283c2620800020800800003c2300000008000020023c1d02000082080082003c1902000022000000083c1400a00200028000003c0f00008000202088003c08000808020000820a3c0500020000020000803c0100000002080008083bfc00000020022020803bf620800008000800223bf400000000008080003bee80002000020800883be900000820208020003be60008000800020000 else 0x3e7f08000000028200003e778028820000a200003e6f028008000a00200a3e6a00008020020800023e6400082008202000083e5f000000a00000a2003e5900008800200808803e5302008002000280203e5100020000002000003e4c00800008800008203e4702000080208002003e4200080802800000023e3d00200020800020803e3908002008200000003e3720000800000000003e3500000020020000003e2f80000280282000003e2a800000200800a0003e2500008000800a00203e1f08202000200008083e1c00002020000080003e1500208a00200200023e1100008000008200083e0a22002080022000803e0600800a00000000203e0080000000088200283dfb02000800800020803df700200000800008023df10a000080080202003dec008a0002000020003de800200000020020203de382000200002008003ddaa08820028000000a3dd500800200220200003dcf00002008202002083dca00000820080080083dc408008000008a20003dbe0000a002000208083db7008800a0080880003db320020000800000203dae02002088080000003da922080802000000003da700a00000000000003da40000a008000000003d9c20022800020880023d9700000008028000a03d9282000000202200003d8e00000800820000083d8820008000a00000823d8308202200000000203d7f00000000000820883d7908220000200000823d7500080000008080203d6f00022020000082023d6900820208020008003d6188202080200202003d5c200000a0080002003d5600000000028208a03d5208008000002000203d4b80800802020802003d4708800008000800003d3f8a20008000200a003d3a22080000800000023d362000802000020000) else (if i < 44 then 0x3fe020080000002800023fde00000200000000023fd900002280002008003fd200800082802020023fca00228808000820203fc68a000000000002003fbe02082820820000083fb900000020820000a03fb20000228000800a083fad00020080000802803fa628200800200020803fa080000200088080203f9920022020000880023f9400a00200208000003f8e82200000008200203f8820000802000022083f8400000020820000803f7e00008088080208003f7800020802022020003f7500000800200000803f6c08280200288202003f65220008200000800a3f5e20808200200000223f5b00000000000002283f5702000000000880083f4e20220a20000008823f4980000208000200203f4202820020000082803f3e00020008220000003f380200a000208000083f3220020000002802803f2d00808000800008803f2802000080200080203f2300802800002800003f1f00a00020000200003f1908008002208002003f1222080022880000003f0d00028000800800203f078800000a000088003f04000000000800a0003f0100008000008000023efe00200000000200083ef820000080002082023ef208000000028820023eef00000088000000083eea02000880002000083ee500200200008000823ee10a000000002080003edb00000880022020083eda00000000000800003ed308288000208200003ecc008000208a0000883ec900800000020200003ec10008028020a00a003ebc00020820000002803eb808000020000008023eb20020000a00a080003eab200020a0020802003ea328820200000828003e9d0000800a200200203e9480020022080022823e9020008800000000203e8900082008202082003e838008000282000002 else (if i < 45 then 0x412c00200008008280084128000200800008008041222820000022000020411d00208000008202004116020008808000208841100000082800802080410b0000a0080000022041078000000000208002410400200000000a000040fe000000022802080840fc000020000020000040f508000208220a000040ee0000008800a08a0040e7808200200800a00040e1000000202082200240d90020800200a0082840d4020800008800800040d2000000080080000040cf800080000000800040c9000a00000808008240c5200080000080002040be020022000022820040b8000820800008020840b3008000202008002040b0082000000800000040a9028020008200000a40a12002800802000882409c08080002002002004095008020800200028840900020080080820000408b00280000000200284087200000200200008040820020000882000002407d0200000a008080004074200a080088280200406e00000a008200280040680a002000200080204060008008808200800a405d0002800000002000405800200000280200084050a080080202208000404c20000028000000804048000802880000000040430002200200080200403f28000000000a000040398000200200a0080040380002000000000000403100a2000822000020402a080000082802820040268000002000200008402200000000820000a0401d0000808008000a00401b00000000802000004018000008000008008040160000800000000800400fa20008200000a000400c080000002000008040070800008000208200400400000000020800083ffd28200000808208003ff902008000002000083ff420000080080802003fed08020800208800023fe58200008800828200 else 0x42830082002000020080427b80002008208088084277020200200200000042730000002020080800426e8008820000000800426e00000000000000004268202208000008002042610800800008820028425b02000820802000084258000080000002080042550008008000000200424f8008008000202008424a00a2800000002000424600200080080008004240020800000020a080423a000202008202000242320808208200200a00422f0000008000002200422a00000020008a080042220220220808000028421a22880080000802024214280002080008000242110800000000008008420e0000002000000208420920a008000200000042030000820000200a2041fc008020800028200241f6008080002280002041f00800020008a0020041ef008000000000000041ea000280200008002041e50008000020800a0041e2000000800000208041db280008008008208041d5802800080000880041cf000a20200000008241ca088200000080000241c2022000882080020841bc000800a08800000841b6200082200002200041af020002802820002041a9200000800228020041a108008808200a2000419e000802000020000041968200000280208088418f2880800000080820418c08000002002000004187020000000a08800041810000880020880800417d00080000080200204177000000208200820241712002080800000802416a0020a082080000084164200000a200000280415f20200000000200a0415b00008000080008204157a08000000000020041520002000020820080414c8020800020000a004146028800028000000241400880820000000820413b80000280200080004137820000020200000041320002000080022002)))) else (if i < 50 then (if i < 48 then (if i < 47 then 0x43d5000a00000000a00043d2000080000080008043cb8220000008a0000843c5a00800000000808843c0080082200000000243ba880020020020002043b5020200820800000043ae002088202000208043aa800002020002000043a6020000808800000043a10020000022880000439a0a0080802000002843950000002008082200438f20a0020000000820438b0000800008000a0043828002280080280208437a0002082822820000437900200000000000004374020028000000000a437000020000000a0020436c88000000002000204366020000a20008800043610802000080020080435b820820000020000843590000000000000202435420200a0000800000434c082020800880020843478002088200000000434020a0080000002802433b02008200002080004333808a20000000820243300800080000000080432e00000000000002084328008800028020000843220802020022000800431e8020020800000000431a80000020000080084316000202000002200043120000800800008800430c0000202082008200430728000200020020004301822000082800000042fc820000a00000008042f6200080200002002242f1080000802020080042eb000a20008200800042e5008008000208202042df002800820880000042d6a20020008200a00242d1000202280200000042cb880000000080022842c6008020800000800842c100020000a008008042bf000000000000082042b9000a00000a08008042b3008000002200282042af800080000800002042a7a20008028800000242a30080080080020000429a02008088202082204296000020000200200242930800000800080000428e002080800000080842880200080008208002 else 0x45230020008800020020451da000088000280000451820000820008020004516000000080800000045110002080000088008450d00a080000080000045060000020208220a004502800008000020800044fb008202000008088244f5000000082080022844ef800000000a00820844ea002088002080000044e5000002020000882044de000200808a28000044d9200208002000080044d7000000000000820044d3200000000028008044cd008002200080200244c8000800080020820044c2200000008200a00244bd008080000002208044b8082002002000000844b2220000000a20000244ac088200008002002044a5800022880020800044a10000202200080000449c002000208008080044950028a0000080080844912200000000088000448b200002082208000044848a0080082080000044800002000080200200447c0000800082000800447800088080000008004474800020000000020844710002000000080020446e0000000028800000446a800000000820000844650080002020000082445e0020208800a00200445a0000080200080200445408000020808a0000444d00000008082280284447008200000028008244412000080820802000443d88000080000080004437800200000008008a44312000022000802020442e00000208002000004427208008820200800044200002082820802000441c020080000020000844190000200088000000441300020020a0000802440f0808200000000020440a0002000208080080440200220800800a080243fe002000080820000043f6028820000820800243f1000208008080200043ec802020820000000043e9020000200800000043df20a00228020008a043d90800220808020000) else (if i < 49 then 0x46720802000080020000466c80000002002088084669220000000000000246660000000800082000466208200000008200004659a0080820802002084655000002200002000246510000208800000200464a80820800820000084648002000000080000046408000020220820208463d80000000820000004636280200200002002246310000200000800828462b808000820000028046252802020000020080461f8220020000200020461a000a0000800080804616000000080000280246108800000220800020460a0208088000082000460520008200020200004601020000082000800045fd000008800200200045fa000280000000002045f7800002000000020045f1a20020000020000245e908808200a202000045e5002800000000080845dd028228820800000045da000202000000200045d5800020020002000845ce008220008020008245c9200008000200002245c5000000800800802045bea00000a00800220045b8208002000000280245b3000802002000022045ad000a08020000a00045a9002200082000000045a30800800020020808459e0200000088008002459820000000000a08a045910800208200200028458e80000000000020804589000088000008208045838200200000028008457d0208200000088200457700200200a000002245728000800800020008456f0000008000002002456a00008800000020a045640a00800828000000455b800a2000822022004556080200200088000045510000028008020008454a20002002082000884545000002008002080245438000000200000000453c80800820000082804538002000208002000045338000000a00008008452d0080202008008200452800a2000800000020 else 0x47b9228020000000a00047b5200080080000008047b1080000020000802047ab028008800008200047a500000220a0000082479f0000200008a0880047980000200002088282479200000a008080280047900000000008000200478d000000000000200a4787008082200000082047840000000808008000477b008820808020020a477600020800000200a047710200000220020008476d00002002800020004768288200000000000247630000000000208a20475f0200080200000080475a0802080020000800475800000000000000284752020000a00a000002474a08a000080280280047430a20a00020008000473c0002000208202280473900008020000000204738000020000000000047320002080080008208472c0080082020800020472700280200080002004721a000080002000082471d0000800002000022471788002200200000204711008008200000a008470c202000008002008047090020000200800000470520020080000002004700000002080208200046fa022000880080002046f6000a00200000000846f1008008000200088046ee000000000002820046e7200800800008a00246e3000080200002200046dc082002020802000846d6808800220200000046ce00800228a002002046c6882002802000800846c1000020200008020846bc202000002080080046b6802022000020080046af000020800a28000246ab00000a002000002046a70a0020000000800046a20202000008000082469f000000088002000046990a0802000000880046938008000280082000468f00020000020020804689000880002880080046840000000280002088467e08020028200008004679000000802020080846760000000008080200)) else (if i < 52 then (if i < 51 then 0x49110a00200000000820490e0000008080080000490a008000080202000049040a0080020802000048fe008800020000a00248fa000002000002008248f18028220000208a0048eb020200000200028848e7080080000002200048e08020000808a0002048da200000808220800048d5200000000008280248d0020080080000020848ca020200200000020a48c3200000288002082048c0080800000000002048bb200000800200200848b700a000000208000048b3800002802000000048ab828020200800200848a70000022000020800489d8820000a20a002084896028020820008020048910002020000020880488b0000a00a0000082048852080002002000280487f08000000a0880002487b00000008008202004877000000820020000248722020022000020000486c00000280082008204867a00200808000000048610000082820880000485e8800000020000000485d00000800000000004855080280088000082248530000000000808000484c80800020020820084846200080000008288048408000800200008820483a0000000088080282483300800a0022002002482c0820808a000002004829000008000000000a48212020000880820820481a02000280200088204816a00200000200000048120880000000802000480e8200000000800008480b8000000002000080480600000000a20800024801080800880020000047fa008220020200800847f3002088200080200247eb0208a20000a0800047e7000020000800808047e3080200000008002047dd002000802802000847d7000800208020220047d1008082000200208047cd000802800800000047c8008820000008000847c3082200000080008047bf0a00000000200008 else 0x4a6208200200000000004a5908202082000202284a5400080820080000024a5200800200000000004a4f00000000200008204a4aa0000800020800004a4400020808200220004a4200000000082000004a3a80082020802000884a3608000000800200024a3400000000000002204a3002000000000880084a2a00028800008000824a2500002008082000084a2200020000020000804a1e20000000200008024a1900002080288000004a12000a00a2080800004a0c00000208020020224a0800000008200088004a01800028020000a20049fd088000080000200049f8802800800080000049f2000828200000200249ee000202080000080049e9000022000020082049e3008200020808008049dc00008200a00a200049d6820802000002800049d2020000000220000249cc08a00a008000000049c9800000000082000049c2800208028820000049bc002002200080088049b70a0800000020020049b2000808008220000049ae000080080008008049ab080002800000000049a6200000208800000849a00882000820000020499b0020008a008000004995028008000008a000498e08000820008200824988022000020002880049802200200088088002497b202200000080002049760020800808000008496e8208008200080280496a200000008000002249630800200028220200495f2000088000008000495900a008200080002049540800808000a00000494c20002802880020804948200080000200002049438008020200800000493b020200200800a20849360020802080080000492e00288202000208204927200a0020082000804924080000080000000249200000808000008020491a200000228000000a49160000002880000800) else (if i < 53 then 0x4ba502002002000002084ba000000a00800020804b9a0008000000a080284b9600002000080802004b9020000008008828004b8a02208080080080004b8380000080002022824b8000000200800000024b7b0a000280000008004b7720002002000000084b7300008020000220004b6e08280000080002004b69a0000002000000884b6600000200020800004b6100082000202000204b5a80820880080000804b5720000020008000004b520000a000008200084b4d00820020082000004b4700820808020800004b4202200000088002004b3c02000800000022824b3900000820000000024b3600000008002008004b3100000802000882004b2b08008028008800004b2602000082202000004b1f82800002002020024b1a00008200200200804b1600000000208088004b11020200a0000800004b0d00008020008008004b0b00000000000208004b0700800000880000024b0200000808000800224afc00008002088000284af480080880002022084aef00000008000208824aea08008080000088004ae520000002800020084ade00a00808000a00204ad982080082000000004ad380802020080080004ad000000020020008004aca00080008200008284ac600002002000800084ac120220000000008804aba00208008080280204ab302880020022000024aad28800200800020004aa782000008008002084aa420000080800000004a9f00800200820200004a9b00000000080202204a9600802800802000004a9100220008200800004a8c00080200082002004a8800000000802080804a8200028020020200804a7c08000282000080204a7580002082020802004a6f20200000200828004a6a80000208008008004a650008002088000080 else (if i < 54 then 0x4cfa00280080000000004cf2000020208820a0084cf000800000200000004cec00002000000008284ce3008008a20200a2004cde28000200000008804cd802208008002008004cd200020020080082024ccf08800000000000204cca00002008200082004cc582020002800000004cc100a00000800000204cb908088080002202204cb380002080000820084cb100800000000800004cac02000000200202084ca800882000080000004ca600000000820000004c9e0028220000008a084c96008200a2080020804c9100020200800008804c8a8020800200a008004c82008a2020000882004c7c08000208a00000024c7580002008208080084c7002000000080022084c6b20008008000008804c6608002200000280004c6120020802020000004c5b00028020200220004c5800080000008200004c5500080002000000804c4f20008000820808004c488008200200800a004c40020228000a0800084c3d20000800000000804c3602000202088200084c3202002000800002004c2c20020008a08000004c2502200002080200284c2080080080800800004c1900a00008820220004c1300008000282080204c0c008a0002002020084c0a08200000000000004c0700008080000002004c0302080020000080004bfd08000020820800204bf68800008a202000004bf380000020000800004bee28020000000220004bea00282000000000084be602000020800000024be100200800000808204bda80200002088200084bd720000800000800004bd200000a20028000004bce0000a000080200004bc7008200008020200a4bc000200800028a00804bb90a200082280000004bb300800020020020884bad00828000000208204baa0000000220800000 else 0x4e4400008200020008a24e400000000000008a204e3a20802000802000024e3500a00820000020004e3180000002000202004e2a008800020200a0024e2608020020800000004e2280002000200000084e1c00800082020020804e1808000820200000004e1102200208080080084e0d02080000000080024e0700200800020820024e0308002080000200004dff00000880800000804df820208808000008204df108008200200202204deb000208000220000a4de700020020000000a04de102008202080008004ddd80000002080000084dda00028000800000004dd30000020a20a080004dce000000200000a2084dcb00000000800200024dc680080000002200204dc400000020020000004dbe28800200000800204db802002080000280204db380000800002000824dad00000a08008200804da40808220008208a004d9f200a0880000000004d9c00008000220000004d958800800000a00a004d8e200008028000800a4d8700800208200800824d8300000008200082004d7c02800080000082884d7908200000000008004d7502080000008000084d7000880000082002004d6c08000000220000204d6880008008200000004d6420000020000800084d5d00200800820028024d5702082080002200004d5520000080000000004d4e00a20000000a00a04d4902008002280000004d42020808000a0020804d3b08808028000000224d3780200000002000084d3300020000020000884d2f00208020000020004d270008020208a208004d22000020800a2000004d1d00a00008000820004d188000200a000000204d1102020020802020804d0c00000028028200004d0a00000000000080204d0580800002000020084cfd00820808020a2000))))) else (if i < 64 then (if i < 59 then (if i < 57 then (if i < 56 then 0x4f9720000080800002004f9120000008000820224f8a80200082200080204f8220080022000820884f8000000020020000004f7d00002008000008004f7720800002820000024f6f08028020008a00204f6a08208200200000004f63a2000020002080024f5e28000208000000204f590000008020000a084f5302020822000080004f4d08000a20a00000004f4480202208080008284f4002000000800000824f3900220800008828004f3502000002080002004f2f800808a0002000004f2900000808800200824f2600002000200200004f2100802000022002004f1f00008800000000004f1b00200002200002004f1800080000002020004f1500000000800200804f0e08082000008080284f07000028000a0822004f0020028200000228004ef880002202000288084ef220000080080080824eee08020808000000004eea00000088000200084ee402080002800800804edd00a00200808208004ed708000280002202004ed400002000000800084ed300008000000000004ecd8200000208a000004ec8008000000800008a4ec120008020820200024ebe00200000000002084eb700002082020820804eb320020200000008004eae02280008000080004ea800880000802800024ea308000200200028004e9e80200002000002084e9b00000800080000024e9500800200028020804e9002000000202208004e8c00880080000080004e8700000800208200204e808200020020a008004e7c80000002000080084e7800008020200200004e710028028000a000204e6c02000002020800804e6600000020200828024e630000a002000000004e5b02880020882000804e5700220000008800004e5100000080280002284e4ba000000008080280 else 0x50e10000000020008a0050dc800000000800220850d6200288000002200050d0800800080080802050cb000200008020028050c700a000002200000050c40800a0000000000050c0200000000800000a50bc000002000080082050b6080020802020800050b1008808020000020050ac00028020000000a050a7080002002080000850a20200200080208000509d088000200000080250980008008000000a085092008200020a000080508d2000882000002000508a00088000000000085088000000000200800050832800080002000002507c00202080080282005077000a00000000208850730000000082000880506e00088000202000205066800800028008a0025064008000080000000050610000008020200000505d200020000800800050552880802000080880504f88002200000080205048028000a00008028050440802000000080080503d80280008082000085037220020a0000002005034008000002000000250310000000008000028502d0000008008002002502700800a000280000250210200800028220000501c000008000200a0025018000208080080000050110828820000800200500d80000020080000805009208000000008002050040000008a008008004fff00000820000080884ffc00220000800000004ff302288002002200284fec008000a0800802024fe600020000820820204fe308002000000000204fdb82000820082002024fd620008800800000024fd10008000028000a004fcc200a0000000082004fc800000000028220004fc00820008000220a084fb782800800802080884fb320020000000000a04fac8800200200a080004fa502022800020080084fa108008000200800004f9b0200800208820000) else (if i < 58 then 0x521b0800080000000020521900008000080000005216000000020200000852102002000080080082520a00200088208002005207000200020008000051ff08200a208082000051fa0000000a0002880051f5200800000808000251f200a000000008000051e9002020022802802851e7000000000000208051e1000088280000200251da020802082800020051d5000820020008000251d2000000002008002051ce000080800880000051c8a08020020000200051c3008080082200000051bd000822080000022051ba800000200000008051b6080280000000008051b1020080020000880051ac008020208020000051a8002200002000080051a48000800000808000519e200a00208000020051980000002800022880519500000088000008005190000800008200a000518c00000020008200805186020000820022000851818200002208000000517d0082800000000020517a000002000020020051760000280002000200517200000a0080000800516d80002208008000005169000020800808000051632002080800000022515a8800200a008280085156000800200800200051510020800880020000514a0a0880802002000051442080208202000000513f0802000820000020513a002000802800080051330008280280008008512e00000208a2000000512c80000000000080005125020000a00808a000512000208200800800005117800002080822882051110082002008080200510d0080020800080000510908002000008002005103800200000028000a50fe208000000280002050fc080020000000000050f8000200008008800050f2000200002288002050ed800002000022020050e8808000000020a00050e50000002000020020 else 0x5369800808800000000a53622020000082800082535e000022800002000053582080200200202000535400028000000a0000534c82208202008008005346008028220000200053420080000082020000533e00200080200000205336008028200a00200853330020002000000080532e82008000000200085327200a00200820020053232000080020000002531c08000088208080085318200000200008000253120080800080802800530f0800008000000020530a2080080082000000530700220020000000005301080800022820000052fa800000008800808a52f7000000000002082052f2000022000080080852ed000220200200020052e508028a000002088052e0800002000820080052db220000000020008252d600020a080080000052d1880000880000020052cb020800028008020052c7008000000202008052c1080020080800802052ba008808820020000252b600000020000200a052b1820000002880000052ac200800220000000252a5008002008008082252a18000000200000808529d80000802000080005299000082002000200052950008820000008000528f0080002088000280528900020008a000082052840220200000020020527e200000800800028852780020800802020002527502008008000000005270800020000008000a526b0080000800022080526680080080008200005260200000220a000008525b080202080008000052540820008020208020524c820000200808a0805246200000002088200252418000000000a08008523902022000022880805236000002000080200052310820000a08000000522c20000000802000885227002002200000082052230a08020000000000521e8008008000002008)) else (if i < 61 then (if i < 60 then 0x54b8820820000880800054b3000a00800020008054ad282000000288000054a60a0000002082820054a22000002280000000549b20000a088000208054980000000008000220549100080800802022085490000000000200000054898228000020000a005485000800008800800054800000822080000020547d000000002000880054780000002202002200547228000a2000002000546d000820000082080054672002008080088000546128000000a20008005459082020800082020854550002000008002002544f008082080000208054470808820028008020543f800820000200a208543b000000202088000054370a000080000200005430a008200202002000542c08800000000008025427002002080020002054230002000008002080541e00020000808208005418802000020080082054170200000000000000541128a0000002800000540a88008080200000285403820000020008208253fd200000008082202053f70000228020000a0053f4800000800000800053f2000080200000000053eb880000820800020853e5200000008220200253de000280202008002253dc000000000080000853d9008020000800000053d5000088008000008053d1020880000000000853cb208020200820000053c608000a000200000253bf022000080080822053bb220008008000000053b6008000200280200053ae080880080022820053a8000820008200020853a5002000000200002053a00000008200220008539d00080000022000005397280200080002008053910020200800200a00538f000000000200020053872820080080080802537f800880000822082053790080000082088002537500a0080000000800536f8000800008808008 else 0x560a2000020800080020560600080008002002005601820000800000208055fe080080000000008055f8022080000800002855f2200220008a00000055ea00800200a208280055e6002000820080000055e1200200208000008055dc000002200002200255d8080080082000000055d0008028800008820255cd008000080000200055c9020000000820080055c7000000000000208055be288080282008008055b7082020002020880055b1000220020008800855ad200008000002000255a5800820020022080855a10200000082200000559c20000008220020005596820080000082002055920008002080000008558b202008280000080255870008008000000a005580200a008200002200557a00a000080200208055748208020200200000556da2800000002000885568000002002002008255630000208000200028555e008000200a0080005557080200208002280055540000000a00020000554c228a008008000002554708000a008000200055430000008008008200553c2002000280200208553700008a000000202055330000800008020200552e2080000202008000552d00000020000000005528080080022800000055240080000082000008551b08000008220a0882551808080200000000005510008200020a080208550b20220000000808005505022800020800002054fe000a20000028808054fa000202002000080054f38800a0020000022054f1000000800000000854ec008000080200208054e70200a0000002002054e0800008820000820254da080208002080008054d5002802800002000054d2020000020000000254cc08000020a200080054c70020000000a00a0054c3020000800a00000054bf2000000020800800) else (if i < 62 then 0x574fa002000080282000574b008088002000000057428808020028020208573d0080202000200080573600028000200800a257310000228200000020572b800200820800000857262020020020000080571f82088200000008205719028200208000020057170800000002000000571488002000000000005710000000a200002000570c0020800002000080570902000000002008005704008808000020020056fb008280082082202056f7000000002882000056f3000008008200000256ee088002200008000056ea080000020000020856e6800020800000800056e2202000002000000256dc000082020800800856d7020200808000008056d1002000088200002256cd082000002000020056c6800200020020220856c1208088000000002056bf000080000000002056b8200220020000800a56b4000008280000200056ac822080800022000856a7028000020000a00056a5000200000200000056a00820000020008020569b008000a00a00000056950000820000882080568d82002008082208005687000820a00200000256830800000082080000567f08000002088000005676a20000028028000a566e20800a0800802080566a00002000080082005664808a080002000000565c08020008028800a0565a000000800000020056540088002002202000564d20808208020000025645802800820020802056418202000000080000563f0800000000800000563c0000800000000028563802000000000802025635008002080000000056320200008000000008562d2000008008082000562c0000000000800000562802000208000008005622200008000200020a561b082088002080002056150028800008800008560f008000000200808a else (if i < 63 then 0x58900000808800000228588c2000000208000002588400008020008028a258820000200000000020587f8080000000000008587800228800028000805874020000800800080058710080000002000008586b00008000a202000258670008008820000000586082800020080002805859080002008002208258530200800200800028584f0000002002080200584a00200008000808205847002020002000000058430200080000200080583e20000808000000a0583b020022000000000058368000200280000008583300200000000a0000582e08008000002008085828800000020800200a58240082000020000020581e0008220800a00000581a02000080000002805816000208002002000058120208200000800000580f0000000008080080580728200208000800225803022000002000800057fd020200028028000057f7002002280200080057f10008a0080000802057eb200808828000000057e7080000000088200057e3802000022000000057db800808220220000257d7200000280008000057d1800000082080880057cb800228020008000057c6082000000080080257c3002000020002000057be000000000828808057b6000202002280282057b0000020022082000857a9020008208000220857a30000880080020802579d0808800020028000579680080080822002005791000288000008008057898220000208200a005785020008000000008857810080000880000002577f0000000020000200577c008000000a0000005777200080200000208057730020820200000000576e0200000008080280576a00020200000000225765802000080002000857622000008000000008575b008000208280082057560008820800020000 else 0x59d108208200a080000059cc8020000a0000080059c6008000008228008059c5000000002000000059c2820000000080000059bc800000808800200259b6200008000202080259b20000020000000a2059ab800800020208220059a6082000000208002059a30000000008800800599c8288000080002008599700000208020208005993002000020080000859900200208000000000598d00028000000000805987000020020020802859810008008002280080597b0880020080802000597702000000200082005971a202000000000280596c00800020020208005968000822000000002059638000088000200002595d00000820220000a0595888008000000002085952000820200200000a594d2800800800000800594a000802002000000059470000208000000080593f00228200a0080800593d0000020000008000593a0202000000008000593300820a0802800000592d8000208220000008592b0000000008000002592420208020020000a0591f0800008000200820591a000208020008020059130880882800080000590e8200000008020800590a2008080000000008590428000020200800205900082800000000080058fc020020000000208058f7000000002008280258f00000820208a0800058ed000a00000800000058ea000000000200080258e2020080820880802058df000000a00000008058dc008000008000080058d7020800080800080058cf008220020008820858ca002200080000208058c2822880000020020858bd008008008200000858b7088000200002082058b1002020880020002058ab000200020a00a00058a6080008200000200258a30200000800200000589b200220008008808258962820000000082000)))) else (if i < 69 then (if i < 66 then (if i < 65 then 0x5b2080002000000000825b1b00008200020200205b128008220a000008285b0b80002880020800085b0800000220000000025b0300000008080280205afd00820080082080005af708200000200808025af30020a080000000005aef00000000002820805ae800000808820008a05ae400000280002008005ade80080800000882005adb08800020000000005ad70a200002000000005acf22802002820080005aca00800200000208205ac380200208200000285ac100800000000020005aba20008820800200025ab580200008008000085ab022020080000000805aa828000800028808025aa208202088080000005a9f02000000000800085a9820800800028000225a9400008200000280005a9200000080000080005a8e08200000000800805a8700080082208008085a8200002002080020805a8000000000200800005a7a0008028000000a205a7480020020080800805a6e08200000a00020805a6900008000002280205a63208000a0080002005a5b28800208000828005a5808000000000280005a5502020800000000005a5020000208800000205a490a002080002082005a41000220028200800a5a3e00000000000820205a3780080280088002005a3500000000080000805a2e20800228020000805a2708002202008080085a2380000000020080805a1c20020820808000805a1900008002000000205a1600002020020000005a1020220008200000205a0e00000008008000005a07a0000000082820085a02002002200200000259fc0a0800082000002059f7008000800200a00059f1008280200200002059ee080000020000080059e7808800020000a00259e3080202008000000059dd802020002080020059d80002080000000288 else 0x5c7202080088080080005c6aa0000002802082025c6600008000008820005c6180280200000200005c5b028008000020a0005c5700020008200000025c5208080008000002085c4f80800000080000005c4b00000000808800025c4500202000088200205c4100080000800802005c3c00820000200008205c3602000088008082005c3300000002002000025c2a00a00820000228825c2500000080202080205c2200000002000002085c1b00208028020200205c158a008000002008005c1020000002000020825c0900028020800000a25c0500082200000002005bff82022002000800005bf720000a00008a28005bef0020a20800a008005beb22020000002000005be700200008200000205be480000000200000085bdb020a00a0082020805bd900000800008000005bd800080000000000005bd500800000000002085bd008008800200020005bcb00088080200008005bc802000020080000005bc308000020800208005bc100002008000000005bbb02800020020002085bb428208020008200005bad02200008082080205ba5000800200a0082825b9f00000000a08820025b9688202000280202085b8f200200208020000a5b8820800220028020005b800800828008200a005b7ba0002000020020005b7500200828000020805b6f08000002280200085b6982080000800000885b6628000000020000005b6300000200200002005b5b00820082080022085b5400208200200a08005b4f0008800000a000205b4b00022000000080805b4700000000808020025b3e8a208080008202005b3b00000880080000005b3900200000020000005b330a00a000000280005b2e00020802000020025b2a00828000200000005b240228020020200000) else (if i < 67 then 0x5db600800008000000005db202202000200000005dac20000820800800085da520008020028008025d9e0808000808000a205d9900802002002020005d9500020008008020005d8f0808800000a002005d8982002800020000025d8500000008200008205d8208002000000008005d7e80802002000000005d7700200a00200220025d7500000002000080005d7000822000800000025d6e00020000020000005d6b00000000008080205d65000008028000020a5d6100a00020000200005d5d00000208200000205d5820000880020800005d5008020828008800205d4a0000028020a008005d4480000020802080805d4100808000800000005d3c00002280000002085d37028000020000a0005d3300200800000808005d3000002000080000205d2a008800200a2000005d2608000000200000225d2100000082088080005d17a0020082882022005d1020000800800028825d0b0200008800000a005d04a0880800000020085d0300000000200000005cfc0820008020000a085cf800002002800000085cf300808000820000805cec08202202002000085ce7800008000a0002005ce300020800008020005cde0000020800a000085cd900082000002800025cd420000000200028025ccf08008080080000205ccb00020002000000885cc820800020000000005cc10200a200202002005cbb80020800000022025cb708000000028000205cb202000080080200085cae00082020080000005ca620820200020808025ca400080000000008005c9e020200200000a0805c9a00000a00200200005c9380202002008008085c8e20000080080002025c8608820008028808005c8380002000200000005c7ca0080820002000805c780000080800000082 else (if i < 68 then 0x5ef8000000a20a0080005ef508000020000020005ef002080000080208005eed02020000000000805ee620200000220808025ee180008002000000285edc80000880800000805ed600808008020020025ed300008200000002005ece000000008000820a5eca08000008008000205ec600200002280000005ec120882000000000805eba08800000820008a05eb50000000a20000a005eb080002800080002005ead08200800000000005ea900282008000000005ea620080000000800005e9f20220000820028005e9a80008082200000005e9582020820000000005e9000000a00800200805e8c08000000200088005e8700020002022000025e8100a00820000800205e7a0000808208a200005e7500002800880000085e7200020008000000025e6e80000000202080005e6700822820000022005e6200008020008800805e5d00082002088000005e5800020020002800805e5208820008800000205e4c00200002088080205e4700020000882020005e4400800200000200005e3c0808800000028a205e3500080880800820025e2d08000028020a20805e2b02000200000000005e2720080020000000805e2220800000200200805e1c80080000202002085e1702000080000082805e1028200000208008025e0b0000800a000000285e0422800000880000825e0020000800200008005dfb0a002008000000205df680080000080000825df000008000828208005dec0a000000000088005de700082080800800005de108020000200220805ddd80080000200002005dd3008820208820a0025dcf08000008820000005dc88008000800a002205dc400800820000000085dc000020000808800005dbe00000002002000005db80200008002280200 else 0x6045020000802002080860448000000000000000603f208200002000008060370800228000a0820060330000200000000288602e0800820000002002602b802020000000000060270080200080008000601f00a20a0000800820601a00000008080202206013000800800800208a600f000000208000080260080200a20000008820600180820082000802005ffd00a00000000800205ff48028820008a002005fed000028000820a0085fea08800020000000005fe60000000000a088005fe200000020000822005fdc08008220000208005fd58200000a080208005fcf008000a0000080825fcd00000800200000005fc802002080200002005fc380000020000800885fba20200820820220025fb400088080080008205fb0000208000000000a5fab00808000020020805fa68a000202000000005f9d800800208820a0805f9700020028220000025f9208080080000080085f90000000000a0000005f8a00200000800a00825f8700008200002000005f7f22080020880080805f7b08800000000008025f760200008a000000205f7020000020800022025f6b00800200800020205f6800008200000008005f6300820080000082005f5f00000008008200805f5b00080000280002005f5580000802022000085f4d20800200820800225f4980200008008000005f4402800000080800805f4020208020000000005f3b02000202002080005f3a00000020000000005f3400200808000808205f2d00000082088280205f2b00000002000000805f2600208000820000205f2400000008000000205f1ca0800802800800025f1508000808228200005f110000800200a000005f0c20002002800080005f0508008008820a00005efe8020000a20208000))) else (if i < 71 then (if i < 70 then 0x6188008082008002000061830800020008220000617da00000000208a00061750082000820882020616f0a20000008200800616a220020028000000061672000000020020000616500000208000000006162008000000808000061600002000000800000615a0200a002080000086153020220008a00000261512002000000000000614d00008000000280086148800000000020208861412020000802002802613c0000020820000a006136a000280080000002612f00a2000820022000612902000002208208006126020020000000000261240000000080000020611e0020028a00000008611a000008200000808061150800020080080002610f8200200800808000610b02000080800080006108200002002000000061038020000a0002000060fb020000828008208860f300008200008028a260ec0a0800082002020060e7000a08000200800060e1000288002002008060da080082002800020860d5200800008000208060cf208000080202002060cc002000000080002060c4000028200008228860c0000002008000200260b98220000a0020800060b3200800000a08020060b0008000080000080060ab022020020000002060a8000000020028000060a12080022080820000609c0a0800002000020060990002008000200000609300a0800002820000608d8828000200200000608780802002800000806083008000000008082060820000020000000000607e0000008002002008607c000000000000088060760200a00008800008606e200220800a200080606b000008000008000260658200800220008000605f0000002288000202605a00200008800208006055020020000022800060500000000002088208604b08a0802000000000 else 0x62c9000800800000820062c5000200000088200062be0020a08a0000000862b8a20800220000000062b1200008288000200262ab0200028000008a0062a5200800008200800262a00080880000802000629e00000000000002086298020008020200208062930002000022000082629008000008000002006286828208a00800800862810020802080020000627d00000202000080086278208a20000000000062722000080880002020626e8220000000000020626902000820000000886264002002200080008062610000008000020020625b20802000800082006256002000200202002062508000008020020808624b020000220a000000624520000220200a0000623c8028028000a0880062360000088002008280622e28000220a008200062290008000a000208006224000020000028008262200082000800000020621c80008000280000006214020208800020228062120000000000000082620c0800808008028000620700082002000820006202000208002008002061fe800002802000000061f8220800200800000261f2008200080002088061ee802800000000020061eb000020000200200061e6202200000080008061e4000002000000000861e0200200000000800261d908820a000000202061d5020020800000000861d1000800000020020261ce00a000000000200061ca080020000800002061c5200200000000a00861c3000000000200200061c0000000020880000061ba000820208200000261b108028020020800a261ad000800000080082061a6808020220000200861a008208000000a0080619c0000000008800820619a20000000000080006198000000000200080061940000800020020020618d0208080280002002) else (if i < 72 then 0x6402800020800020080063fb000020200208820863f5202002208000080063f2000080000002000863ee028200200000000063eb000000080080000263e6080020080000800863e2200000808000000863db208080000002082263d40000a2800022002063cd200008820008800863c6008000280280202063c3000880000080000063bd000808200800208063b7200280208000002063b4002000000000082063b0000000a00000008863ac000008008000208063a7002000020820002063a10002200008080082639d0022000880000000639b00000080000000086395000008020808200263920080002000800000638e00002080080200006389800000000020a20063850000002020820000637e0a20000028000208637800080820820080006376000000002000000263720008220000000020636e02002000000080086368000202200008008263640200020000820000635c008020a0802000826358082000000088000063530200000220020020634d2008002000002208634720a008000200080063430000020020008800633e80800000802020006339080008000202008063368000000000a0000063322008202000000000632b28028020020000206325082000002000880863240000000000080000631d28008020200220006318022002000000800863140000008080008200630e00200a0020002002630c8000000800000000630600020880080800026301002080080200000262fd0008a0000800000062f5000228808020020862f1000000082080008062ed022000000002020062e7808000228000008062e100000208a002002062dd0000000a2000002062d6808208000808800062d4000008000002000062cd8020200000a00820 else (if i < 73 then 0x653d0082000000000000653a82000000000200006534000020208200000a652f00028000020000a0652a000020080020002865248280080008000080651e2000820020880000651c800000000002000065190008200000080000651308000a0080000022650e0000208800800008650a80000800002000806504200080280200080064ff0a00a2000000000064fa000820800000800264f408008020200000a064f0000880020000080064eb008800220200000064e420020200000a002264e2000800002000000064dd808008000808000064d5080002002082208264d3002020000000000064cd200800208000820064c8280200008000200064c2082080020800800064c0000000200000020064bb000082088002000064b8000000800002020064b4800020000200020064af088008200200000064a88800000008a00a0064a3000020020200a00064a10000000000000802649a88080002200000286492800220200a008200648c0020880020800800648700080000000088286482000a208000000080647b28800200a20000006479022000000000000064740202080208000000646f000008008082200064680a082000202002006464008000008000020264600020000800080080645b00008200080208006454020000200200a082644e00000020a00000a26446802020882080080064410000080202008080643d0000800000882000643c00008000000000006437000200800008800264340020000022000000642f0000000800028220642b02080000080000086427200000200082000064200808208008008020641c00080002800800006418000200000208008064140000028200000200640ca20000008020a00864070000022800000880 else 0x6589000000800200820265850000802020000020657f8008020000220008657d00000000800000026578080000208008080065718028000a00800020656e00000082000800006569000280000008008265630200200000a28000655e008000000a000202655720000808a00000226553002080000082000065502000008000002000654a208008080000080265460000020808008000653f0088200000280208)))))))
private def word (q : ℕ) :=
  let w := (packet (q/512) >>> (80*((q/8)%64))) % 1208925819614629174706176
  let r := 8*(q%8)
  (w >>> r)%256 + 256 * ((w >>> 64) + tally (w % 2^r))

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16

private theorem tiny : ∀ w : Fin 256, ∀ n : Fin 9,
    popByte (w.val % 2^n.val) = Nat.count (fun i => w.val.testBit i) n.val := by
  decide +kernel

private def checked (q : ℕ) :=
  let a := word q
  a%256 == (segmentMask 300000 >>> (8*q))%256 &&
    (word (q+1)) / 256 == a / 256 + popByte a

private def slice (i j : ℕ) := (List.range' i j).all checked = true
private theorem glue (i a b : ℕ) (l : slice i a) (r : slice (i+a) b) : slice i (a+b) := by
  unfold slice at *
  rw [← List.range'_append_1, List.all_append,l,r]; rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem full : slice 0 37500 := by
  have h0 : slice 0 2343 := by unfold slice; decide +kernel
  have h2343 : slice 2343 2344 := by unfold slice; decide +kernel
  have h4687 : slice 4687 2344 := by unfold slice; decide +kernel
  have h7031 : slice 7031 2344 := by unfold slice; decide +kernel
  have h9375 : slice 9375 2343 := by unfold slice; decide +kernel
  have h11718 : slice 11718 2344 := by unfold slice; decide +kernel
  have h14062 : slice 14062 2344 := by unfold slice; decide +kernel
  have h16406 : slice 16406 2344 := by unfold slice; decide +kernel
  have h18750 : slice 18750 2343 := by unfold slice; decide +kernel
  have h21093 : slice 21093 2344 := by unfold slice; decide +kernel
  have h23437 : slice 23437 2344 := by unfold slice; decide +kernel
  have h25781 : slice 25781 2344 := by unfold slice; decide +kernel
  have h28125 : slice 28125 2343 := by unfold slice; decide +kernel
  have h30468 : slice 30468 2344 := by unfold slice; decide +kernel
  have h32812 : slice 32812 2344 := by unfold slice; decide +kernel
  have h35156 : slice 35156 2344 := by unfold slice; decide +kernel
  exact (glue 0 18750 18750 (glue 0 9375 9375 (glue 0 4687 4688 (glue 0 2343 2344 h0 h2343) (glue 4687 2344 2344 h4687 h7031)) (glue 9375 4687 4688 (glue 9375 2343 2344 h9375 h11718) (glue 14062 2344 2344 h14062 h16406))) (glue 18750 9375 9375 (glue 18750 4687 4688 (glue 18750 2343 2344 h18750 h21093) (glue 23437 2344 2344 h23437 h25781)) (glue 28125 4687 4688 (glue 28125 2343 2344 h28125 h30468) (glue 32812 2344 2344 h32812 h35156))))

private theorem word_ok {q : ℕ} (h : q < 37500) :
    (word q)%256 = (segmentMask 300000 >>> (8*q))%256 ∧
    word (q+1) / 256 = word q / 256 + popByte (word q) := by
  have r := List.all_eq_true.mp (show (List.range' 0 37500).all checked = true from full)
    q (List.mem_range'.mpr ⟨q,h,by omega⟩)
  simpa only [checked,Bool.and_eq_true,beq_iff_eq] using r

private theorem digits {q : ℕ} (h : q < 37500) {n : ℕ} (hn : n ≤ 8) :
    popByte ((word q % 256) % 2^n) = Nat.count (fun i => Nat.Prime (8*q+i)) n := by
  have he := tiny ⟨word q % 256, Nat.mod_lt _ (by decide)⟩ ⟨n,by omega⟩
  refine he.trans ?_
  change Nat.count (fun i => (word q % 256).testBit i) n = _
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  refine and_congr_right fun hi => ?_
  rw [(word_ok h).1,show (256:ℕ)=2^8 by decide,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,and_iff_right (by omega)]
  apply bit_sieve 300000 (List.range' 2 548) _ _ (by omega)
  · intro p hp p2
    have := hp.two_le
    have : p < 550 := by nlinarith
    exact List.mem_range'.mpr ⟨p-2,by omega,by omega⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hp
    omega

private lemma offset {q : ℕ} (h : q ≤ 37500) :
    word q / 256 = Nat.count Nat.Prime (8*q) := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    rw [Nat.mul_succ,Nat.count_add,(word_ok h).2,ih (by omega)]
    have d := digits (q:=q) (by omega) (n:=8) le_rfl
    rw [show 2^8 = (256:ℕ) by decide,Nat.mod_mod] at d
    simp only [popByte, Nat.mod_mod] at d ⊢
    rw [d]

def pi (n : ℕ) :=
  let k := n+1
  let a := word (k/8)
  a/256 + popByte (a% (2^(k%8)))

theorem pi_ok {n : ℕ} (h : n < 299999) : pi n = (Nat.primesLE n).card := by
  let k := n+1
  have d := digits (q:=k/8) (n:=k%8) (by unfold k; omega) (by omega)
  rw [Nat.mod_mod_of_dvd _ (show 2^(k%8) ∣ 256 from pow_dvd_pow 2 (show k%8 ≤ 8 by omega))] at d
  rw [Nat.primesLE_card_eq_primeCounting]
  change word (k/8) / 256 + popByte (word (k/8) % 2^(k%8)) = Nat.count Nat.Prime k
  rw [offset (by unfold k; omega),d,← Nat.count_add, Nat.div_add_mod]

end FineRank

/-- Beyond the fourth root of x, the semiprime term disappears. -/
private theorem only_primes {j n : ℕ} (hj : 0 < j) (hl : j ≤ n) (hs : n < j^2) :
    phi (j-1) n = 1+ (Nat.primesLE n).card - (Nat.primesLE (j-1)).card := by
  have hs' : n < (j-1+1)^2 := by rwa [Nat.sub_add_cancel hj]
  have e := meissel (x:=n) (y:=j-1) (z:=j-1) (by omega) (by omega)
    (hs'.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))) hs'
  have nil : (Nat.primesLE (j-1)).filter (j-1 < ·) = ∅ := by
    ext k; simp only [mem_filter,Nat.mem_primesLE,notMem_empty]; grind
  rw [nil,sum_empty] at e
  change phi (j-1) n + _ = _ at e
  omega

private def fastPart (x : ℕ) (ps : List ℕ) (j : ℕ) :=
  let m := FineRank.pi (j-1)
  ((ps.takeWhile (fun p => decide (j<p))).map fun p => 1+FineRank.pi (x/p/j)-m).sum

private theorem on_part {ps : List ℕ} {x y j : ℕ} (hs : Primes 0 y ps) (hc : y^3 ≤ x)
    (cap : x < j^4) (bnd : x < 299999*j^2) (hj : j≤y) (h1 : 0<j) :
    second x y j = fastPart x ps j := by
  let k := ps.takeWhile (fun p => decide (j<p))
  have same : k = below ps j y := by
    have aux (xs : List ℕ) (h : xs.Pairwise (· > ·)) (hm : ∀ p ∈ xs, 0<p ∧ p≤y) :
        xs.takeWhile (fun p => decide (j<p)) = below xs j y := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have ⟨ha,hb⟩ := hm a (by simp)
        obtain ⟨lt,ht⟩ := List.pairwise_cons.mp h
        by_cases hja : j < a
        · have he := ih ht (fun p hp => hm p (List.mem_cons_of_mem a hp))
          simp [below] at he
          simp [below,hja,hb,he]
        · simp [below,hja]
          intro t ht hgt
          have := lt t ht
          omega
    exact aux ps hs.desc fun p hp =>
      ⟨((prime_mem hs).mp hp).2,((prime_mem hs).mp hp).1.1⟩
  have sk : Primes j y k := by rw [same];exact pr_slice hs j y le_rfl
  rw [second,← sk.exactSet,List.sum_toFinset _ sk.desc.nodup]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨⟨py,pp⟩,jp⟩ := (prime_mem sk).mp hp
  have lower : j ≤ x/p/j := by
    rw [Nat.le_div_iff_mul_le h1,Nat.le_div_iff_mul_le pp.pos]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hj hj) py).trans (by simpa [pow_succ] using hc)
  have upper : x/p/j < j^2 := by
    rw [Nat.div_lt_iff_lt_mul h1,Nat.div_lt_iff_lt_mul pp.pos]
    exact cap.trans_le (by rw [show j^4=j^2*j*j by ring]; exact Nat.mul_le_mul_left _ jp.le)
  have lim : x/p/j < 299999 := by
    rw [Nat.div_lt_iff_lt_mul h1,Nat.div_lt_iff_lt_mul pp.pos]
    exact bnd.trans_le (by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_left _ jp.le)
  rw [only_primes h1 lower upper,FineRank.pi_ok lim,FineRank.pi_ok (by omega)]

private def fastParts (x : ℕ) (ps js : List ℕ) := (js.map (fastPart x ps)).sum
private theorem fastParts_ok {x y lo hi : ℕ} {ps js : List ℕ}
    (supply : Primes 0 y ps) (group : Primes lo hi js) (hl : hi ≤ y)
    (hc : y^3 ≤ x) (cap : x < (lo+1)^4) (bnd : x < 299999*(lo+1)^2) :
    ∑ j ∈ band lo hi, second x y j = fastParts x ps js := by
  rw [←group.exactSet,List.sum_toFinset _ group.desc.nodup,fastParts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  obtain ⟨⟨hj,hp⟩,jl⟩ := (prime_mem group).mp hj
  exact on_part supply hc (cap.trans_le (Nat.pow_le_pow_left jl _))
    (bnd.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left jl _))) (hj.trans hl) hp.pos

private def line (S p k : ℕ) :=
  if p ≤ S then stripeFor S p >>> k
  else if k = 0 then 1 else if p-k < S then 1 <<< (p-k) else 0

private lemma line_bit {S p k i : ℕ} (hp : 0 < p) (hk : k < p) (hi : i < S) :
    (line S p k).testBit i = true ↔ p ∣ k+i := by
  unfold line
  split_ifs with e f g
  · rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega)]
  · subst k
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero,zero_add]
    exact ⟨fun h => by rw [h]; exact dvd_zero _,fun h => Nat.eq_zero_of_dvd_of_lt h (by omega)⟩
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ⟨fun h => by rw [show k+i=p by omega], fun h => by
      have h1 := Nat.le_of_dvd (by omega) h
      have h2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub h (dvd_refl p)) (by omega)
      omega⟩
  · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    intro h
    have h1 := Nat.le_of_dvd (by omega) h
    omega

/-- A word stores a prime and the inverse of six modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%300000
    let v := c/300000
    let M := line S p ((a+r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%300000) ∧
  (∀ c ∈ ps, 5 ≤ c%300000 ∧ c%300000 < D ∧ 6*(c/300000) ≡ 1 [MOD c%300000])

lemma progression {p v : ℕ} (he : 6*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 6*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 6*(a+r*v+i) ≡ 6*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (6*(a+i)) using 1 <;> ring
  have hn : (6*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 6)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r=1 ∨ r=5) (hp : Nat.Prime p)
    (hd : p ∣ 6*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r D : ℕ} (hc : correct ps D) (hD : 5 ≤ D)
    (ha : D ≤ 6*a) (hu : 6*(a+i)+r < D^2)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ Nat.Prime (6*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%300000 ∧ c%300000 < D ∧
      6*(c/300000) ≡ 1 [MOD c%300000]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%300000
        let v := c/300000
        let M := line S p ((a+r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%300000 ∣ 6*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 300000 := by omega
      have hs := Nat.mod_lt (a+r*(c/300000)) hp
      have hit : (line S (c%300000) ((a+r*(c/300000))%(c%300000))).testBit i = true ↔
          c%300000 ∣ 6*(a+i)+r := by
        rw [line_bit hp hs hi,progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    by_contra! h
    have hlow : 2 ≤ 6*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 6*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (6*(a+i)+r)

    have sq := Nat.minFac_sq_le_self (by omega : 0 < 6*(a+i)+r) h
    have sm : (6*(a+i)+r).minFac < D := by nlinarith only [sq,hu]
    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) sm
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    rcases h.eq_one_or_self_of_dvd _ hv with e|e <;> omega

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r D : ℕ} (hc : correct ps D) (hD : 5 ≤ D)
    (ha : D ≤ 6*a) (hu : 6*(a+i)+r < D^2)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ Nat.Prime (6*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc hD ha hu hr hi

/-- The length of the first class is (n+4)/6 and that of the second is n/6. -/
lemma split6 (a n : ℕ) (ha : 5 ≤ 6*a) :
    Nat.count Nat.Prime (6*a+n) = Nat.count Nat.Prime (6*a) +
    Nat.count (fun i => Nat.Prime (6*(a+i)+1)) ((n+4)/6) +
    Nat.count (fun i => Nat.Prime (6*(a+i)+5)) (n/6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ,ih]
    rcases show n%6 = 1 ∨ n%6 = 5 ∨ n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 by omega with h|h|h
    · rw [show (n+1+4)/6=(n+4)/6+1 by omega,show (n+1)/6=n/6 by omega,
        Nat.count_succ (fun i => Nat.Prime (6*(a+i)+1)), show 6*(a+(n+4)/6)+1=6*a+n by omega]
      omega
    · rw [show (n+1+4)/6=(n+4)/6 by omega, show (n+1)/6=n/6+1 by omega,
        Nat.count_succ (fun i => Nat.Prime (6*(a+i)+5)),show 6*(a+n/6)+5=6*a+n by omega]
      exact Nat.add_assoc _ _ _
    · have hn : ¬ Nat.Prime (6*a+n) := by
        intro hp
        have ht : 2 ∣ 6*a+n ∨ 3 ∣ 6*a+n := by omega

        rcases ht with h|h
        · rcases hp.eq_one_or_self_of_dvd _ h with e|e <;> omega
        · rcases hp.eq_one_or_self_of_dvd _ h with e|e <;> omega
      rw [if_neg hn,add_zero,show (n+1+4)/6=(n+4)/6 by omega,show (n+1)/6=n/6 by omega]



private def checkedCodes (xs : List ℕ) := xs.all fun v =>
    decide (6*(v/300000)% (v%300000) = 1% (v%300000))

private lemma coded {D : ℕ} {xs : List ℕ} (h : Primes 3 (D-1) (xs.map (· % 300000)))
    (valid : checkedCodes xs = true) : correct xs D := by
  constructor
  · intro p hp h5 hD
    have hm : p ∈ xs.map (· % 300000) := (prime_mem h).mpr ⟨⟨by omega,hp⟩,by omega⟩
    obtain ⟨v,hv,hpv⟩ := List.mem_map.mp hm
    exact ⟨v,hv,hpv.symm⟩
  · intro c hc
    have hd := (prime_mem h).mp (List.mem_map_of_mem hc)
    obtain ⟨⟨hD,hp⟩,h3⟩ := hd
    have h4 : c%300000 ≠ 4 := by intro e; rw [e] at hp; exact (by decide : ¬Nat.Prime 4) hp
    exact ⟨by omega,by omega,of_decide_eq_true (List.all_eq_true.mp valid c hc)⟩

private def testR (ds : List ℕ) (a S r c n : ℕ) (rows : List (ℕ × ℕ × ℕ)) :=
  let b := primeBits ds a S r
  decide (pop b S = n) && rows.all fun t =>
    let k := t.1 - 6*a
    let f := pop b ((k+(5-r))/6)
    decide (6*a ≤ t.1 ∧ t.1 < 6*(a+S) ∧ (k%6=1 ∨ k%6=5) ∧
      (if r=1 then t.2.2 = f else t.2.1=c+t.2.2+f+1) ∧
      (k%6≠r ∨ b.testBit (k/6) = true))

private def Valid (lo x : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  Nat.count Nat.Prime lo = x → ∀ r ∈ rows, r.1.Prime ∧ Nat.count Nat.Prime r.1 = r.2-1

private theorem finish {lo x : ℕ} : Valid lo x [] := by
  intro _ _ h
  simp at h

private theorem join {D a S x n m : ℕ} {ds : List ℕ} {rows : List (ℕ × ℕ × ℕ)}
    {rest : List (ℕ × ℕ)} (hc : correct ds D) (hD : 5 ≤ D)
    (limits : D ≤ 6*a ∧ 6*(a+S) ≤ D^2 ∧ S ≤ 1000000)
    (h : testR ds a S 1 x n rows = true) (k : testR ds a S 5 x m rows = true)
    (more : Valid (6*(a+S)) (x+n+m) rest) :
    Valid (6*a) x ((rows.map (fun t => (t.1,t.2.1))) ++ rest) := by
  let b := primeBits ds a S 1
  let c := primeBits ds a S 5
  have first_bit : ∀ i < S, b.testBit i = true ↔ Nat.Prime (6*(a+i)+1) :=
    fun i hi => bits_spec hc hD limits.1 (by omega) (Or.inl rfl) hi
  have last_bit : ∀ i < S, c.testBit i = true ↔ Nat.Prime (6*(a+i)+5) :=
    fun i hi => bits_spec hc hD limits.1 (by omega) (Or.inr rfl) hi
  simp only [testR,Bool.and_eq_true,decide_eq_true_eq] at h k
  intro start
  have cnt (t : ℕ) (hn : t ≤ 6*S) : Nat.count Nat.Prime (6*a+t) =
      x + pop b ((t+4)/6) + pop c (t/6) := by
    rw [split6 a t (by omega),start,
      pop_spec limits.2.2 (by omega : (t+4)/6 ≤ S) first_bit,
      pop_spec limits.2.2 (by omega : t/6 ≤ S) last_bit]
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have h1 := of_decide_eq_true (List.all_eq_true.mp h.2 t ht)
    have h5 := of_decide_eq_true (List.all_eq_true.mp k.2 t ht)
    simp only [↓reduceIte,show 5-1=4 by decide,Nat.sub_self,add_zero,
      show ¬(5:ℕ)=1 by decide] at h1 h5
    obtain ⟨ha,hb,hp,he,hb1⟩ := h1
    have r1 := cnt (t.1-6*a) (by omega)
    rw [Nat.add_sub_of_le ha] at r1
    refine ⟨?_,?_⟩
    · rcases hp with e|e
      · have p := (first_bit ((t.1-6*a)/6) (by omega)).mp (hb1.resolve_left (not_not.mpr e))
        rwa [show 6*(a+(t.1-6*a)/6)+1 = t.1 by omega] at p
      · have p := (last_bit ((t.1-6*a)/6) (by omega)).mp (h5.2.2.2.2.resolve_left (not_not.mpr e))
        rwa [show 6*(a+(t.1-6*a)/6)+5 = t.1 by omega] at p
    · change Nat.count Nat.Prime t.1 = t.2.1 - 1
      rw [r1,h5.2.2.2.1,he, Nat.add_sub_cancel]
  · apply more _ r hr
    rw [Nat.mul_add,cnt (6*S) le_rfl,show (6*S+4)/6 = S by omega,show 6*S/6=S by omega]
    exact congrArg₂ (·+·) (congrArg (x+·) h.1) k.1



private theorem exactJoin {D a S x n m u v y : ℕ} {ds : List ℕ} {rows : List (ℕ × ℕ × ℕ)}
    {rest : List (ℕ × ℕ)} (hc : correct ds D)
    (h : testR ds a S 1 x n rows = true) (k : testR ds a S 5 x m rows = true)
    (more : Valid v y rest)
    (b : 5≤D ∧ D ≤ 6*a ∧ 6*(a+S) ≤ D^2 ∧ S ≤ 1000000)
    (eq : u=6*a ∧ v=6*(a+S) ∧ y=x+n+m) :
    Valid u x ((rows.map (fun t => (t.1,t.2.1))) ++ rest) := by
  obtain ⟨u1,v1,y1⟩ := eq
  subst u; subst v; subst y
  exact join hc b.1 b.2 h k more

private def Pairs (a b : ℕ) (xs : List ℕ) :=
    Primes a b (xs.map (· % 300000)) ∧ checkedCodes xs = true

private theorem pairJoin {a b c : ℕ} {u v : List ℕ} (l : Pairs a b u) (r : Pairs b c v)
    (h : a≤b) (k : b≤c) : Pairs a c (v++u) := by
  unfold Pairs
  rw [List.map_append,checkedCodes,List.all_append]
  exact ⟨pr_join l.1 r.1 h k,Bool.and_eq_true_iff.mpr ⟨r.2,l.2⟩⟩

private theorem integral {x y z u v s r a : ℕ} {ps : List ℕ}
    (hy : y ≤ x) (hx : 1 ≤ x) (hc : x < (y+1)^3) (hz : z*z ≤ x) (hs : x < (z+1)^2)
    (_supply : Primes 0 y ps) (hv : phi y x = v)
    (lo : FineRank.pi y = a) (hi : FineRank.pi z = a+u) (lim : y≤z ∧ z<299999)
    (rows : (∑ p ∈ band y z, phi y (x/p)) = s)
    (eq : v+a+u*(u+1)/2=1+r+s) : Nat.count Nat.Prime (x+1) = r := by
  rw [FineRank.pi_ok (by omega)] at lo
  rw [FineRank.pi_ok (by omega)] at hi
  have d : (Nat.primesLE z).filter (fun p => ¬ y < p) = Nat.primesLE y := by
    ext k; simp only [mem_filter,Nat.mem_primesLE]; grind
  have e := card_filter_add_card_filter_not (s:=Nat.primesLE z) (y < ·)
  rw [d,lo,hi] at e
  have hu : (band y z).card = u := by unfold band;omega
  exact report hy hx hc hz hs hv lo hu rows eq

private theorem sumPart {x y a b w t : ℕ} {ps rs : List ℕ}
    (supply : Primes 0 y ps) (group : Primes a b rs) (hw : 0<w ∧ w≤1000000)
    (hy : 2 ≤ y) (hx : b ≤ x) (h : summary x 1 w ps rs = t) :
    (∑ p ∈ band a b, phi y (x/p)) = t := by
  simpa only [Nat.div_one,h] using summary_ok (x:=x) supply group hw hy
    (by decide : 0<1) (by simpa using hx)

private theorem sPart {x y a b w t : ℕ} {ps rs : List ℕ}
    (supply : Primes 0 y ps) (group : Primes a b rs) (hl : b≤y)
    (ha : 2 ≤ a) (hw : 0<w ∧ w≤1000000) (hs : y*y ≤ x) (h : parts x y w ps rs = t) :
    (∑ j ∈ band a b, second x y j) = t :=
  (parts_ok supply group le_rfl hl ha hw hs).trans h

private theorem qPart {x y a b t : ℕ} {ps rs : List ℕ}
    (supply : Primes 0 y ps) (group : Primes a b rs) (hl : b≤y)
    (hc : y^3 ≤ x) (cap : x < (a+1)^4) (bnd : x < 299999*(a+1)^2)
    (h : fastParts x ps rs = t) :
    (∑ j ∈ band a b, second x y j) = t :=
  (fastParts_ok supply group hl hc cap bnd).trans h

private def Ranked (rows : List (ℕ × ℕ)) := ∀ r ∈ rows,
    r.1.Prime ∧ Nat.count Nat.Prime r.1 = r.2-1
private theorem mergeRows {u v : List (ℕ × ℕ)} (l : Ranked u) (r : Ranked v) :
    Ranked (u ++ v) := by
  intro x h
  exact (List.mem_append.mp h).elim (l x) (r x)

private theorem ranked {a x : ℕ} {ps : List (ℕ × ℕ)} (h : Nat.count Nat.Prime a = x)
    (k : Valid a x ps) : Ranked ps := k h

private theorem filter_card {p : ℕ} :
    ((Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card =
      Nat.count Nat.Prime p := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext v
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨hv,hu⟩,hd⟩
    refine ⟨by omega, ?_⟩
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) hp
    rw [sq] at hsq
    exact (not_le_of_gt (hd.resolve_left hp)) (Nat.le_sqrt.mpr (hsq.trans hu))
  · exact fun ⟨hv,hp⟩ => ⟨⟨hp.two_le, by omega⟩, Or.inl hp⟩


private def checks (small large : List (ℕ × ℕ)) (q a b n s extra : ℕ) : Bool :=
  let m := b+a*(q*n-s)/1024+extra
  let p := q*(m+n)-s
  decide ((s,n) ∈ small ∧ 0 < m ∧ s ≤ q*(m+n) ∧ (p,m) ∈ large)

private theorem derive {small large : List (ℕ × ℕ)} (hs : Ranked small) (hl : Ranked large)
    (q a b n s extra : ℕ) (h : checks small large q a b n s extra = true) :
    let t := Nat.nth Nat.Prime (n-1)
    let m := b+a*(q*n-t)/1024+extra
    let p := q*(m+n)-t
    0 < m ∧ t ≤ q*(m+n) ∧ p.Prime ∧
      ((Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1 := by
  obtain ⟨h,hm,ht,hp⟩ := of_decide_eq_true h
  obtain ⟨prime,count⟩ := hs _ h
  have eq : Nat.nth Nat.Prime (n-1) = s := by
    change Nat.count Nat.Prime s = n-1 at count
    rw [←count]; exact Nat.nth_count prime
  obtain ⟨pr,ct⟩ := hl _ hp
  rw [eq]
  exact ⟨hm,ht,pr,filter_card.trans ct⟩


private def primeMask : ℕ := 0x200820200008020200000208008020000220008000000008000000208000020800808008028000a00800020000000820008000000028000000800820200200000a28000008000000a00020220000808a00000220020800000820000200000800000200020800808000008020000020808008000008820000028020800820000000000008200000000020000000020208200000a00028000020000a00000200800200028828008000800008020008200208800008000000000020000000820000008000008000a00800000220000208800800008800008000020008020008028020008000a00a20000000000000820800000800208008020200000a00008800200000800008800220200000020020200000a00220008000020000000808008000808000008000200208220820020200000000000200800208000820028020000800020000820800208008000000000200000020000008208800200000000008000020200800020000200020008800820020000008800000008a00a00000020020200a00000000000000008028808000220000028800220200a00820000208800208008000008000000008828000a20800000008028800200a20000000220000000000000020208020800000000000800808220000a08200020200200008000008000020200200008000800800000820008020800020000200200a08200000020a00000a28020208820800800000008020200808000008000008820000000800000000000000200800008800200200000220000000000000800028220020800000800000820000020008200000808208008008020000800028008000000020000020800800000028200000200a20000008020a00800000228000008808000208000200800000020200208820820200220800008000000800000020008028200200000000000000008008000020800200800008008200000808000000820808000000208220000a28000220020200008820008800800800028028020200008800000800000000808200800208020028020800000200020000000000820000000a00000008800000800800020800020000208200020000220000808008200220008800000000000008000000008000008020808200200800020008000000000208008020000800000000020a20000000020208200000a20000028000208000808208200800000000000200000020008220000000020020020000000800800020220000800820200020000820000008020a08020008208200000008800000200000220020020200800200000220820a00800020008000000020020008800808000008020200008000800020200808000000000a00000200820200000000028028020020000200820000020008808000000000008000028008020200220000220020000008008000000808000820000200a00200020028000000800000000000208800808000200208008020000020008a00008000000000228808020020800000008208000800220000000020200808000228000008000000208a00200200000000a20000020808208000808800000000800000200008020200000a00820000800800000820000020000008820000020a08a00000008a20800220000000020000828800020020200028000008a00200800008200800200808800008020000000000000000208020008020200208000020000220000820800000800000200828208a00800800800208020800200000000020200008008208a20000000000020000808800020208220000000000020020008200000008800200220008000800000008000020020208020008000820000200020020200208000008020020808020000220a00000020000220200a00008028028000a08800000008800200828028000220a00820000008000a00020800000020000028008200820008000000208000800028000000020208800020228000000000000000820800808008028000000820020008200000020800200800208000028020000000220800200800000200820008000208808028000000000200000020000200200020220000008000800000020000000008200200000000800208820a00000020200200208000000008000800000020020200a00000000020000800200008000020200200000000a00800000000020020000000000208800000000820208200000208028020020800a20008000000800820808020220000200808208000000a00800000000008800820200000000000800000000000020008000000800020020020020808028000200200808200800200000800020008220000a00000000208a00000820008208820200a20000008200800220020028000000020000000200200000000020800000000008000000808000000020000008000000200a00208000008020220008a00000220020000000000000000800000028008800000000020208820200008020028020000020820000a00a00028008000000200a20008200220000200000220820800020020000000000200000000800000200020028a00000008000008200000808008000200800800028200200800808000020000808000800020000200200000008020000a00020000020000828008208800008200008028a20a08000820020200000a08000200800000028800200200800800820028000208200800008000208020800008020200200020000000800020000028200008228800000200800020028220000a00208000200800000a08020000800008000008000220200200000020000000020028000020800220808200000a08000020000200000200800020000000a08000028200008828000200200000808020028000008000800000000808200000020000000000000000800200200800000000000008800200a00008800008200220800a20008000000800000800028200800220008000000000228800020200200008800208000200200000228000000000000208820808a08020000000000200008020020808800000000000000020820000200000800800228000a08200000020000000028808008200000020028020200000000000008020008000800000a20a00008008200000000808020220000800800800208a00000020800008020200a20000008820808200820008020000a00000000800208028820008a00200000028000820a00808800020000000000000000000a08800000000200008220008008220000208008200000a08020800008000a00000808200000800200000000200208020000200800000200008008820200820820220020008808008000820000208000000000a00808000020020808a00020200000000800800208820a08000020028220000020808008000008008000000000a00000000200000800a00820000820000200000220800208800808008800000000008020200008a00000020200000208000220200800200800020200000820000000800008200800000820000000008008200800008000028000200800008020220000820800200820800228020000800800000028000000808008020208020000000000200020200208000000000200000000000200808000808200000008208828020000000020000008000208000820000200000000800000020a08008028008000208000808228200000000800200a00000200020028000800008008008820a00008020000a20208000000000a20a00800008000020000020000208000008020800020200000000008020200000220808028000800200000028800008808000008000808008020020020000820000000200000000008000820a08000008008000200020000228000000208820000000008008800000820008a00000000a20000a00800028000800020008200800000000000028200800000000200800000008000020220000820028008000808220000000820208200000000000000a00800200800800000020008800000200020220000200a00820000800200000808208a20000000028008800000800020008000000028000000020208000008228200000220000008020008800800008200208800000000200200028008008820008800000200020000208808020000200008820200000800200000200000808800000028a20000808808008200208000028020a20800200020000000000200800200000008020800000200200808008000020200208020000800000828028200000208008020000800a00000028228000008800008220000800200008000a00200800000020800800000800008200008000828208000a00000000008800000820808008000008020000200220808008000020000200008820208820a00208000008820000008008000800a00220008008200000000800020000808800000000000200200000020000800228020000800008000000000220200020000000200008208008000820008020028008020808000808000a20008020020020200000020008008020000808800000a00200820028000200000200000008200008200800200000000800808020020000000000200a00200220020000000200008000008220008000000200020000020000000000000000808020000008028000020a00a00020000200000000020820000020200008800208000008020828008800200000028020a00800800000208020808000808000800000000000228000000208028000020000a00000200800000808000000200008000020008800200a20000008000000200000220000008208808000a00200828820220020000800800028820200008800000a00a08808000000200800000000200000000820008020000a08000020028000000800808000820000800820220200200008800008000a00020000020800008020000000020800a00008000820000028000220000000200028020800808008000020000200020000008820800020000000000200a20020200200800208000000220208000000028000200200008008020008000820200800000020820200020808020008000000000800020200200000a08000000a00200200008020200200800808200000800800020208820008028808008000200020000000a00808200020008000000808000000820208008808008000a00000028020820200008000008820008028020000020000028008000020a00000020008200000020808000800000208808000000800000000000000808800020020200008820020000800008008020000820000200008200200008800808200000000020020000200a00820000228820000008020208020000000020000020800208028020200208a00800000200800200000020000208200028020800000a20008220000000200820220020008000020000a00008a28000020a20800a00800220200000020000000200008200000208000000020000008020a00a00820208000000800008000000008000000000000008000000000020808008800200020000008808020000800020000200800000008000020800208000000200800000000028000200200020828208020008200000220000808208020000800200a00828200000000a08820028820200028020208200200208020000a20800220028020000800828008200a00a00020000200200000200828000020800800000228020008820800008000008828000000020000000000020020000200008200820800220800208200200a08000008800000a00020000220000000808000000000808020028a20808000820200000008800800000000200000020000000a00a00000028000000208020000200200828000200000000228020020200000800020000000008200008200020200208008220a00000828800028800208000800000220000000020000000808028020008200800820800008200000200808020020a08000000000000000000028208000000808820008a00000028000200800800808000008820008800020000000000a20000200000000228020028200800000800200000208208020020820000028008000000000200020008820800200028020000800800008220200800000008028000800028808020820208808000000020000000008000820800800028000220000820000028000000000800000800008200000000800800008008220800808000020020800208000000000200800000008028000000a20800200200808008008200000a00020800000800000228020208000a00800020028800208000828000800000000028000020208000000000020000208800000200a00208000208200000220028200800a00000000000820208008028008800200000000000800008020800228020000800800220200808008800000000200808020020820808000800000800200000020000020200200000020220008200000200000000800800000a00000000828200800200220020000020a08000820000020008000800200a00000828020020000200800000200000800808800020000a00208020200800000008020200020800200000208000000028808208200a08000008020000a00000800008000008228008000000000200000008200000000800000800000808800200220000800020208020000020000000a20800800020208220008200000020800200000000008800800828800008000200800000208020208000020000200800008020020800000000000028000000000800000200200208028000800800228008008800200808020000200000020008200a20200000000028000800020020208000008220000000020800008800020000200000820220000a08800800000000208000820200200000a28008008000008000008020020000000000020800000008000228200a00808000000020000008000020200000000800000820a08028000008000208220000008000000000800000220208020020000a00800008000200820000208020008020008808828000800008200000008020800200808000000000828000020200800200828000000000800020020000000208000000000200828020000820208a08000000a00000800000000000000020008020200808208808020000000a00000008000800000800008000208000808000800008220020008820800220008000020808228800000200208008008008200000808800020000208200020208800200020000200020a00a00008000820000020020200000800200000200220008008808228200000000820000000808800000228200000020800000200008020008028a20000200000000020808000000000000800228800028000800200008008000800008000000200000800008000a20200020008008820000000828000200800028008000200800220820200800200800028000000200208020000200008000808200020200020000000020008000020008020000808000000a00200220000000000800020028000000800200000000a00000800800000200808800000020800200a00820000200000200008220800a00000020000800000028000020800200200000208200000800000000000000808008028200208000800220220000020008000020200028028000000200228020008000008a00800008020200808828000000008000000008820008020000220000000800808220220000220000028000800008000000820808800800228020008000008200000008008020020000200020000000000000828808000020200228028200000200220820008020008208000220800008800800208020808800020028000800800808220020000028800000800808220000208200a00020008000000008800800008800000020000000020000200008000000a00000020008020000020800020820200000000020000000808028000020200000000228020000800020008200000800000000800800020828008200008820800020000a00200008028200000808800200000008808020028020208008020200020008000028000200800a20000228200000020800200820800000820200200200000808208820000000820028200208000020008000000020000008800200000000000000000a20000200000208000020000800200000000200800008808000020020000828008208220200000000028820000000008008200000208800220000800000800000200000208800020800000800020200000200000020000820208008008020200808000008000200008820000220820000020000200800200020020220820808800000000200000800000000020200220020000800a00000828000020008220808000220008028000020000a00000020000020000000820000020008020008000a00a00000000008200008820808200200808220800000820a00200000208000000820800000800000208800000a20000028028000a20800a08008020800000200008008200808a08000200000008020008028800a00000008000000200008800200220200020808208020000028028008200208020820200000008000008000000008000000000800000000028020000000008020200800208000000000200008000000008200000800808200000000000008000000200020800000800200008000200020a08208800208000200028800008800008008000000200808a20000208000800200008000800200200820000800000208008008000000000800220800008000028200220008a00000000800200a20828000020008200800000200200208000008000000220000220020800800820000000008028800008820200800008000020000200000008200800000000000000208028808028200800800820200020208800000220020008800820000800000200028008200200220808020000008220000020000008220020008200800000820020000800208000000820200828000008020008008000000a00200a00820000220000a00008020020808208020200200000a28000000020008800000200200200820000208000200028008000200a00800008020020800228000000000a00020000228a00800800000208000a00800020000000008008008200200200028020020800008a00000020200000800008020200208000020200800000000020000000000800800228000000008000008200000808000008220a08820808020000000000008200020a08020820220000000808000228000208000020000a20000028808000020200200008008800a00200000220000000800000000800800008020020800200a00000020020800008820000820208020800208000800028028000020000020000020000000208000020a20008000020000000a00a00020000800a00000020000000208008008208200008808000000a00800020008028200000028800000a00000020828200200000228000000020000a08800020800000000008000220000808008020220800000000020000008228000020000a00000800008800800000008220800000200000000020008800000000220200220028000a20000020000008200000820800200200808008800028000000a20008000820208000820208000200000800200200808208000020800808820028008020800820000200a20800000020208800000a00008000020000a00820020200200008800000000008020020020800200020000200000800208000020000808208008020000200800820020000000000000028a00000028000008800808020000028820000020008208220000000808220200000228020000a00800000800000800000008020000000008800008208000208200000008220200200028020200800220000000000800008008020000800000000008800800000800208800000000008208020200820000008000a00020000020220000800808220220008008000000000800020028020000808800800228200000820008200020800200000020000200000008200220008000800000220000028020008000200800020200800200a00000000000200020028200800800808028008800008220820008000008208800200a00800000008008000800008808008800808800000000a20200000828000820000228000020000208020020020200000028000000a00008220820200800800008028220000200000800000820200000020008020000020008028200a00200800200020000000808200800000020008200a00200820020020000800200000020800008820808008200000200008000200808000808028000800008000000020208008008200000000220020000000000808000228200000800000008800808a00000000000208200000220000800808000220200200020008028a00000208808000020008200800220000000020008200020a08008000008800008800000200020800028008020000800000020200800800200808008020008808820020000200000020000200a08200000028800000200800220000000200800200800808228000000200000808800008020000800000008200200020000008820000008000008000208800028000020008a00008200220200000020020200000800800028800208008020200020200800800000000800020000008000a00800008000220808008008000820000200000220a00000808020208000800000820008020208020820000200808a08020000000208820028000000000a08008020220000228808000000200008020000820000a08000000200000008020008800200220000008200a08020000000000800800800000200808000800000000200000800008000000000000020200000820020000800800820020008820800200000200020008000008200a20808200000000000a00028800200800000808000200a00000000800000020200228028028000000000000208000008828000020020208020828000200000820020008000200000000200800200000808008800000a08020020000200000808008220000000008220800000220800000200000008008028000000000800200800200008800008020208020000000220000200008008000800000808000200a00208000020000000028000228800000008800000800000800008200a00000000020008200800200008200220008820000220800000000828000000000200000020000200200000028000200020000000a00800008008000220800800000000020800808000020020808000000228800200a00828008000800200800200000208008800200000a08808020020000208020820200000008020008200000200020008028000800000828028000800800000208a20000008000000000008000020000a00808a00000208200800800008000020808228820008200200808020000800208000800000800200000800200800200000028000a20800000028000200800200000000000000200008008800000020000228800208000020000220200808000000020a00000000020000200200000000020008a00800000000800220820028800000220008008000800808020000200008020028000a00000220000000800a00000000000200000000800000a00000200008008200800208020208000008808020000020000028020000000a00800020020800008020020008020800008800020000008020008008000000a08008200020a00008020008820000020000008800000000008000000000200800028000800020000020020208008028200000a00000000208800000000820008800008800020200020800800028008a00200800008000000000000008020200000200020000800800028808020000808808800220000008020028000a00008028008020000000800808028000808200008220020a00000020000800000200000020000000008000028000000800800200200800a00028000020200800028220000000008000200a00200020808008000000828820000800200800000200800008020800000000800200000008a00800800000008200000808800220000800000000228800200220028008000a08008020200020000820820200800200000000020820008200820020220008800800000020008000028000a00200a00000000820000000000028220000820008000220a08828008008020808820020000000000a08800200200a08000020228000200800808008000200800000200800208820000200000808000020020000008000820228020008220008020200800220008208800000020020000000000200800000800208000028200000208028020008a00200820820020000000a20000200020800228000208000000200000008020000a08020208220000800008000a20a00000008020220808000828020000008000008200220800008828000200000208000200800808a00020000000000808800200820000200020020000008020000220020000008800000000000020000220000200000800000020200000000000800200800808200000808028000028000a08220020028200000228008000220200028808200000800800808208020808000000000000008800020008020800028008008000a00200808208000800028000220200000020000008000800008000000000008200000208a00000008000000800008a20008020820200020020000000000208000020820208208020020200000008000228000800008000008800008028000208000200200028008020000200000208000008000800000200800200028020800200000020220800008800800000800000000800208200208200020020a00800800000020000800800008020200200000028028000a00020020000020208008000000020200828020000a00200000000028800208820008000220000008800000000008028000228a00000000808028000008200020008a20000000000008a20208020008020000200a00820000020008000000200020200008800020200a00208020020800000008000200020000008008000820200208008000820200000000220020808008008020800000000800200200800020820020800208000020000000008808000008020208808000008200800820020020220000208000220000a00020020000000a00200820208000800800000020800000800028000800000000000020a20a08000000000200000a20800000000800200028008000000220020000000200200000028800200000800200200208000028020800008000020008200000a08008200800808220008208a00200a08800000000000008000220000008800800000a00a00200008028000800a00800208200800820000000820008200028000800000828808200000000008000208000000800008008800000820020008000000220000208000800820000000200000200008000800200800820028020208208000220000200000800000000000a20000000a00a00200800228000000020808000a00208008808028000000228020000000200008000200000200008800208020000020000008020208a20800000020800a20000000a00008000820008000200a00000020020200208020208000000028028200000000000000008020808000020000200800820808020a20000028008000000000000020208820a00800800000200000000000200000000828008008a20200a20028000200000008800220800800200800000200200800820208800000000000200000200820008200820200028000000000a00000800000200808808000220220800020800008200800800000000800000200000020020208008820000800000000000000820000000028220000008a08008200a20800208000020200800008808020800200a00800008a20200008820008000208a00000028000200820808008020000000800220820008008000008800800220000028000200208020200000000028020200220000008000000820000000800020000008020008000820808008008200200800a00020228000a08000820000800000000800200020208820008020020008000020020020008a08000000220000208020028800800808008000000a00008820220000000800028208020008a00020020200808200000000000000000808000000200020800200000800008000020820800208800008a20200000800000200008000028020000000220000028200000000008020000208000000200200800000808208020000208820008200008000008000000000a20028000000000a00008020000008200008020200a00200800028a00800a20008228000000008000200200208800828000000208200000000220800000020020020000020800000a00800020800008000000a08028000020000808020020000008008828000220808008008000800000800020228200000200800000020a00028000000800200020020000000800008020000220000828000008000200a00000020000008800000200020800000008200020200020808208800800008020000020008000000000a00000820008008200200820000000820808020800000220000008800200020008000000228200000820000000020000000800200800000008020008820008008028008800000200008220200000828000020020200200008200200200800000000020808800020200a00008000000008020008008000000000000020800008000008800000200000808000800220000800208800028800808800020220800000008000208820800808000008800200000028000200800a00808000a00208208008200000000808020200800800000000020020008000008000820000828000020020008000820220000000008800020800808028020028800200220000228800200800020008200000800800208200000808000000000800200820200000000000008020220008028008020000000220008200800000008020008200200000000008020808000028020020200800800028200008020800020820208020020200000200828008000020800800800000800208800008008200200000000000820208200020228000808200800000200800200000000000000000020000820a00008000208000000020808200220000000000008200000800820208020008808000000800200020000000000000220020000000008800800028800008000820000200808200008000200000200008020000000200008020000208028800000000a00a20808000000000208020020220000000820008800800028020000a20008800008000020008028008000800000000828200000200200020208000008000000220000200820008200020808008000008200a00a20008208020000028000020000000220000208a00a00800000008000000000820000800208028820000000200220008008800a08000000200200000808008220000000008008000800800800028000000000200000208800000808820008200000200020008a00800000028008000008a00008000820008200820220000200028800220020008808800220220000008000200020800808000008820800820008028020000000800000220800200028220200200008800000800000a00820008000200800808000a00000200028028800208020008000020000208008020200800000020200200800a20800208020800800000028820200020820200a00200820008008000008000000020000808000008020200000228000000a00000028800008000a00200000000820000000808008000000800008020200000a00800208020000008800020000a00200000200000200828028220000208a00020200000200028808008000000220008020000808a00020200000808220800020000000000828020200800800000208020200200000020a20000028800208200808000000000020200000800200200800a00000020800008000028020000000828020200800200800000220000208008820000a20a00208028020820008020000020200000208800000a00a00000820208000200200028008000000a08800020000000800820200000000820020000220200220000200000000028008200820a00200808000000000000828208800008800000020000000000008000000000008028008800008220000000000808000808000200208200820008000000828808000800200008820000000008808028200800a00220020020820808a00000200000008000000000a20200008808208200200028020008820a00200000200000008800000008020008200000000800008800000000200008000000000a20800020808008800200000008220020200800800208820008020020208a20000a08000000020000800808008020000000800200020008028020008000800208020220000808200020020800008028008000000008820000008000808220000008000800a00000000200008228020000000a00020008008000000800800000200008020028008800008200000000220a00000820000200008a08800000020000208828200000a00808028000000000008000200000000000000200a00808220000008200000000808008000008820808020020a00020800000200a00200000220020008000020028000200028820000000000020000000000208a20020008020000008008020800200008000000000000000028020000a00a00000208a00008028028000a20a00020008000000200020820228000008020000000200000200000000000000208008000820800800820208000200028020008000200a00008000200008200008000020000228800220020000020008008200000a00820200000800200800020000200800000200200800000020000000208020820000220008800800020000a00200000000800800800020008800000000000028200200800800008a00200008020000220000820020208020008808800220200000000800228a00200208820028020008008000020200008020820200000208008008020220000200800000020800a28000200000a00200000200a00200000008000020200000800008200000008800200000a08020000008800800800028008200000020000020020800008800028800800000000028000208808020028200008000000008020200808000000000808020008020000800200008000000200208808220000000000000200000008000820000820000000820000a00808208020020800000220000200020000208800000200808208008200000800200000008000008000020220820208800000008200000028020020000200220000200000800828808000820000028028020200000200808220020000200020000a00008000808000000008000028028800000220800020020808800008200020008200020200000200000820008000000008800200200000028000000000208000020000000200a20020000020000208808200a20200000028000000000808028228820800000000020200000020008000200200020008008220008020008220000800020000220000008008008020a00000a00800220020800200000028020008020020000220000a08020000a00000220008200000000800800020020808020000008800800220000000000a08a00800208200200028800000000000208000008800000820808200200000028008020820000008820000200200a00000228000800800020008000000800000200200008800000020a00a00800828000000800a20008220220008020020008800000000028008020008200020020820008800000200800208028000000200000000808008200000828000200020800200008000000a00008008008020200800820000a20008000000200020008800020020a00008800028000020000820008020000000000808000000000208000008800800a08000008000000000020208220a00800008000020800000820200000808820000000820800228800000000a00820800208800208000000000020200008820000200808a28000020020800200008000000000000008200200000000028008000800220008020020008000800208200200000008200a00200808000000220800820020020000008220000000a20000208820000800200208000228800208000000020220008000000200020800808000028a00000800808220000000008800020000208220800008a00800820800000000200008020020000008000820008000008808000000800800020000000020800020000000800200000000028800000800000000820000800800020200000820020208800a00200000008020008020008000020808a00000000000808228028008200000028008220000808208020008800008000008000800200000008008a20000220008020200000020800200000208008820200800000020828208020000200800000200008000020008800000000020020a00008020808200000000020000200020808008000220800800a08020020000808200000028820000820800200020800808020008020208200000000020000200800000020a00228020008a00800220808020000000a00000000a00000008000008000808220000008a00008a00800000000808808008220000000028800200200200020020200820800000000208820200020808000020200020000020000808800000000200000228800000a00808020000028000000200808220020a00200000008200000800008000a00800228008028020800020828228200000020000000000000020028000000000a00020000000a00208800000000200020020000a20008800008020000800200808208200000200008000000000000020220200a00008000000820208008800208800208820000000020a00800000028020200820000208000808a20000000820208000800000000800000000000000208008800028020000808020200220008008020020800000000800000200000800800020200000220000000800800008800000020208200820028000200020020008220000828000000820000a00000008020008020000200220800008020200800000a20008200800000800800020820200028008208800000a20020008200a00200020228020000008800000000800228008020800000800800020000a00800800000000000000820000a00000a08008000800000220028208000800008000020a20008028800000200800800800200000200808820208220000020000200200208000008000800000020808000000808020008000820800200820020000200808000200820808808020200200200000000000020200808008008820000000800000000000000000020220800000800200800800008820028020008208020000800008000000208000008008000000200800800800020200800a28000000020000020008008000800020800000020a08000020200820200020808208200200a00000000800000220000000020008a08000220220808000028228800800008020228000208000800020800000000008008000000200000020820a00800020000000000820000200a20008020800028200200808000228000200800020008a00200008000000000000000028020000800200008000020800a00000000800000208028000800800820808028000800008800000a20200000008208820000008000020220008820800208000800a08800000820008220000220000200028028200020200000800228020008008808200a20000008020000200000820000028020808828808000000808200800000200200000020000000a08800000008800208808000008000008020020000000208200820220020808000008020020a08208000008200000a20000028020200000000200a00000800008000820a08000000000020000020000208200808020800020000a00028800028000000208808200000008208000028020008000820000020200000000020000800220020020000800828008000200800008008028200000220000200020800000820200020008808000208800000828008020800000a00800000220800000000020800200200000000a00000000000228020808000020000020000008000208220a00000000008800a08a00808200200800a00000000020208220020020800200a00828020800008800800000000008008000008000800000008000000a00000808008220008000008000200200220000228200000820800008020800800020200800200820000008000000028020008200000a20028008020008820808000200200200008020800200028800200800808200000028000000020028200000200200008000200008820000020200000a00808000200a08008828020000000a00820028000a00200020008020008008808200800a00028000000020000020000028020008a08008020220800020000028000000800008028800000000000220020008020028000000000a00008000200200a00800000200000000000000a20008220000200800000828028200800000200020000800000000820000a00000808008000a00000000008020000000000800000800800000800000000800a20008200000a00008000000200000800800008000208200000000000208000828200000808208000200800000200008200000800808020008020800208800028200008800828200200800000028000200000200000000020000228000200800008000828020200200228808000820208a00000000000200020828208200000800000020820000a00000228000800a08000200800008028028200800200020808000020008808020200220200008800200a00200208000008220000000820020200008020000220800000020820000800000808808020800000208020220200000000800200000800828020028820200220008200000800a20808200200000220000000000000228020000000008800820220a20000008828000020800020020028200200000828000020008220000000200a00020800008200200000028028000808000800008800200008020008020008028000028000000a00020000200000800800220800200220800228800000000028000800800208800000a00008800000000000800a00000008000008000020020000000020008200000800020820208000000028820020000008800000008020008800020000800200200008000820a00000000208000000008800220200800000000000800000828800020820000008000208a00008800800000020200000008028020a00a00000208200000028008000020000008020020000a00a08000200020a00208020028820200000828000000800a20020020800200220800228220008800000000200008200820208200800800028200000208000000028200008028820000a20000028008000a00200a00008020020800020008200820200008000000a00000a20000008800200808800200800200028020000200000020000000800008800008200200008020800200000808028000000200200020800020800800200820000000200008000000000000000020020000008000028028200000800000200800a00000008000800a00200820200020000808000020200000800000208a00200200020000800000820008220020800220008000800a00000000208000000008820028020008008000208000200000800008020a00008008020200008a00020000200000200000020020208200020000200800a08820028000000a00800200220200000000200820200208000008200800800808008000008a20000000a00200020808008800a00808800020020000800000200200208808000000220808020000000000a00000000000000000a00800000000200228000208800200000008028000a08200000020220000000008008200000820008000a00000820820220000000020000000000008208808220000200000820008000000808020000220200000820200820208020008008820208020020200200000a00800020000000000028208a00800800000200020808008020208020008800008000800008a20008000200a00220800008000000220008020000200008820020200000000000008020208200000020220208008000008800808820000000a20000020008208020000828008200220200200000000800800820028020020000008020228000200800800000a00008000000000200200200008200000808028000200000008000008028a00000008000000800800a00000228800208000800000000800220000008200000800820200020808200800220200000220828020200000008820020000200000820208000208000008000020800a00000020820008020000008200000020000220800a08028820008000000820008008800208808800208020200800800000200008008028000200008200800020200008008800000020808220008220000a00000008000820808200000020820200028000200000200028020008220200820800008000808000800200000808000020220800800200000008000200800000220200008800828208000008000008020a00000a00008000220000808000020000800220008028800200000008028800800200000000820000020028208000208008000000000008000020020200008208008200020000220000000800a00200028000000000800020208800000808020000820a00020000020000800000000208000808000000200220208020800008000800220000000000808000800020000208008800000820208020000008000800020000000020800808808200a00000000000020200000a08008008000200008000000820008000020208a00800220000000000008200020000000808008000020a20208020800200200000000028020020a00000000028200200000020200020800220008020000000a20808008220800008808200a20200000808208000200008008020000000008820228a00008000808000a00000000028000800008020008028020008008808220a20000008820000200000000000008000800200000020020208820000000820a00000008000a20200020008008020000800800020800200208800000000000800020000800008008820200000008000020008200800000020008820000200000220020800800008000000200000028228a00000020800200000000208020028000200828020208800800000008020820208200000000020808800800020800800228000208000000000800220000808000020200200000020000000800208800008028220000000028008000008020000000000800020020000000000a08020020000200008800000800200000820000820008020000008a20000800820020000000008000200800000208000028800a00820000008020808200020000200200808008008000a00828000020200808020000028000000220000220000800208008000800800228828200000000000800020200008008028208200000808000020200800020020220000000200008200200008220820200200000020820000800000200000008a20200000000200020a08020000008800800200820028000000000008020800008008008200200a00008800028020200000000000a00000000828000820200028000008020000200820020200000820808020a00000008808000000a00808800220800808208000020200208008020200020008220000028820000820000200020800800008200000a00000008000800000000000228020208208000020200200000000000000008000008020000800800008200000000208808000820a00200800000a00800000028220000000808000008000008828020200a00a00200000000800000800028008000800808000220a00008008820008800000008028200000000008800008020008000028200800208000020008800000220020000200000000808020220008000000208000800820808200020200200020028000000020000008800008a00020000200200220800020200000228008000800a00200820020800a00a00828000800808800000200200000000808000a00000020020000800208200800208020008000008220000000000000200800800200820000800208800020000020000028828200000200028008020200000a00000000020800008008000000a00220008200000800828808220800000a00020008220008028800000000a08200000020000a08020028000200008808000220820000208020008800200000020028020000808000208000000000000208800200828008028220000000008200020000820008000000008220000200200000800020008800200000020008800208000000000800800208028028000800000008000000008200800200220800208020208800800200808008000200000000020800200800800200000808a08020020000008020000020200008028800020200200000020000a00200020000000020800000800020020208808000000000800028000008220200200800000220808020008200000a00000808200200000000008028000200a00800000000000808028000800008820000020820000200000228000800020000000800a00000820008800800a28008208800a00a08800020220008000020208000208000020000220a00200008208000000808800000a00000020028008000000000020200820000a00020000000200020808008800808a08008000200808800020220020000000008000200800028800008000000200028000000000008020208000200800800000000200a20020028020000000000000020800808808020000200008028000200000808800000000000000000000200000028800000a00a00020020020220008220000008200808a00808220000808220000008200200820028020020000a00020020200000020020200800008020008008a20800000000208020008808000020000800008008020a00800008820200020000800000008a00200000800008020208008020000000008220800000020008228000020200008000808028000200020800208800000808020028000008000028200000a00828000000800008000020208000000800008000820200000800220000800820020200800800a00800008800200028000000a00000a20000008000800200828208220008000800000220800000000228200200028000028020800000020000020000000000000820208820008000200200000000020200008008800020000008200000220a00a00800800020020208200820028000000808008200820000820000008220a00800800000000000008000000000800220000208000200228808000000000000020220200000820828000000200a00008000020808a20028020000808200800200000208200000000200800200028020820000a00000008800000828008000200000000028000a00208a00800220220008000000000000800220800008000200808008200820208000000008000008008000200a20008000028028020008000000028000000a00000020a20008008000028200000220008008800a00000000220020008020820208000808208000028820000820020220020808200808000820800008000220800000208028000020008a00000000800200820000208a20000020020020000a08220020000200000008000000020a00000800228000a00800828000000200800820220a00200000800208000000208008028000008000020008020000000008020000000208800028800800808000200820008200000200000000808800208200008a20000000800208000028008000000000808000a20a08220000020000800008000008020a08200820200200000008020200000a00020008000200a00820000208200000a00800000800800008808020000a00228000020000000000000028800008000008000a00808028028000820a00000008000200008a08008200220800008020200800200200800020020a00800000200020008020028200800000828028008020200a20000208200800208000000220200028820200000800020828200000200200000200a00008000800008a00800028000028800000820800020000000820000020020800220020000800a00200008020000808800820008200000808000000a00000800000020800200000828200000800228808000800000008008200a00000000020200020000200000020020000800000000200008820000008000800820808220200008800800020800200028020008000200220800000800800208820000020008000820000020a00000008020220800200000208200800808008220800008020000028200a00200008000800800a00000008020208020000008000a00008000028820000020020200220000028000000020208220008008200000200800020800000800020000a20200000808000020208000020000800008800828200000000200000020020008200800020a00200800800000820200a08000200000200800020200820800020020000200000200008200020008a08000200a00a00008800028800200028000000820000800020000000208800808000020800a20000000a00208000828000200008220000000a00200200000028800800228020008020808808020200820000808020000200200000000008800208000808200000000820800200020000000008200200200008000020800008208020028000008020820000200800200008028800000000808020020000008008200820800208008020200000008808000000200008000220820208000028000000800200028000200800800800228000008800000020200008008808020000800820820000800008000000228a00000800000000800000028020000020800020008000220800020800000000200000028200000000028820208020800800000000800200808008008020200028000020020200020000228000800200808220a00208200820000800000820020008000000200000220000000008820000a20208800000000020000200008000220000028800200000008020000000000000020028220800200800000008820000028800000220000008008028000800a00000200000800a00000200020000000008028200a00020808208820200000020000000200020000208200008008020020020000000808000020000008000000020808208000220800200a08000000800800a00000008220200808008008000800008028000220800200800000000808028000220000808020000228200000008008028020200a08800220020208820020008000000008008020000a00a00020000200008800000200820000008008200000000808820000820208200020200a00200800028000220000008020008200000820820000200008000000020820000000008020000200228000028800000a08800200020000820028000200a00200000020a20008800008028020808020800000020a00020820000000000220000220800008a08820000200008008008200220000200020020800200200820008020800208808000800008008000000000a00220000000000200808820028000008800020008200808008020000020800020020008000000820808020200208200020000a00000000808020020a00008000008020000008020208800000a00008020800200220800028200008820000220a20800020800000200000000028008020200000000200a00200008008008000000020020000000000200808000020008200008220800208000020020200000a20000000800000808800000000008800020008220200200008008220a08800800000020800220000020200a00020800008a00200028000020020008808000020800000008828000000200208028000820008800000208200000a08008200200000000808200800000200820208000a00000000228000200008800000800800208000000820008020808000000000820008200800000220800208000000200008008000808200000208820000020008208800208820028000200008000008200000800800008020220808200000208800800a00000028020000000000020000000828808200800a08000000000020208800028020200000028000000020200028008208000a00028000000020a00000020008a00000020008008220808808020000a00808020800020220008a20008200200808220808020800000220020008020008200800220020008000008200000800820000028020008020800200000000a00000000020200028008208000000808020020000000800820000020008008828000220000008020028020008220828220200800800000200000800200008028a00200028800020800a00000800228000200800020000a20800200020000200a00220020200000800008008000200200200008020800200a00808020000000008800000a20200000800208020800a00000008000200200000200200800000808000a20200000008000000200228820000000000000000208800200008000000820000200028000000a08820028208000000028800020820008000808208000800208020200000200000000228220000820808200000000820028008800200000008000000000220000200800800028020000200200000000200820a00208000220020200028000000020008008008000a00000800008200200000008808000020008008808000000a00200828000800008a08020200200000020020008800200220000000220208200800220000800820000200000200008820228000200008000208000008a08000200020000000000000a20a00800020028220200800820008020808808800020000000000820228800800808000020000000a00020020800008008820008000a00020008008800008200820220000000800000220020800200000220800000008008028000000800020000000200800828208000200828000000200200a00000000020008a08008020800800028820008000800000028008020800008020000200008000008008220200a00000028220800020000000200808200000000220808220000008000a00008020200800000008000020800200028020000000808800020000800a00000820220020000000800000000000020008000a00200208800008800200000000020000000820820000020a08828028000000200800000208000808220000020820200200808000800a00800008028800208200000008800000800828200200008008028000800800000800008200000800808220020808000820000800000008808200020000a00020208000000020020000000008020000020820200220008008000000008000000a00a00000800228200000020008228020200a08000020220208800008000a00000800020008200000020000228220008000000020a00200220800020000000000828200020208000020020020008008020208a00a00808028000800008000008200220000228008200000000000820028000000200000200820208a00000020200008808000000800a00000028020000208220820020020800028008220020000008828008200800008800200020000a00020200a00200020008208000000828008000000000020800200200000200008200000800008020200000000220808020820000a00800000200008000808208020a08008028020820208200000028220808800000020200200000800208200000020800000800008800000200800008008020000220a00208020028200000a00800020000008200008200800008000028000000800228000000000200000820020800008020000000000000a08008008800000000020000220808820008200800808000000200200800028020000800000008820000020000828820200220008020020000020000000008020220008208800000000800200020228800800800000200000808008800008020000800800008220808828020000000008800020228200000a00800000800000000020200800a00200000200820800208800208800200808028008220000208000000000800800800028020000008000200200208000808008800800020008020000808800800020200008008028008220008000000020200800a20820200000008020000020020008008828000000800000008028020000000000208000008800008200a20a00820008000220008820008220000008020000000200000200820000a00200020000220020800800800228000000000000008800a08a00000020a20800200000028000800020008200a00800020808200a00000200800008000000000020000220208820000200200808008000008000008020000220220008008800000020000228808008200000200820200020800800020200a00000028800008020008828008000020200820808008220000a20000000200008008800020000200800008020020208008000020000008000820200000808200008020000800200820000000808220008020200000008800028200200820808000000200200020200a00000800020200000008028000000000a00a00008000220000020800020a20200208000220800000000028228000008000800008a00000800008208800800008008028a00000020800028000800200008000200200028028228200800220000008800a00208020020000208000800200800000000000028000008000000008200800200800000200000228020028000800a08008208000808000820208000200020828000200008000008028020a08020820220000808008808000000200000000020200a00208008000800000000020008a00000800028208220000200000008a20200a00808020020808008800220820800000008008800200a00020220000a00208020008200008800800008020208208008000000808000000200000000008800200220808008000020000800800008200820000000800200800200820020008820000000020000820800a00800028200000208000200a00808020000020a00000008020020000a00808800220020008028008008020008000028028020800a20000208020800008000020820a00020000200800200000000008000200a00000020000008800000000200800a28000008000008220800000000808820008000000a00000828028800200200808208000000000000208000000008800208a20800020020000800800800028008000000208808000020200008820220200000020028000800208008000020800200000000200000808220000020800a00800800220200008000000000020000220008228000000828000020000a08000800008000000020020000220808220000000000a00a20008000020000208008020a20000008028200000a00200808200820800008820020a00000828008000800000a00000000020808000028020020808a00000000000008208800200000200028020200000a00800800000200200808028000800208028000008800000020808020200000008000200a20008200000220200200820000228800808000020008000200020808000820a00000000008200800800800028200008200008000000000020008000000200a28000008000808008020008820008008000008200800808020020000000020008220020008800000000200a00200808000200800020828020000000000820008000200000828000800000028000000a00808a20028220020808008800200a20a08208020208000000020008000820000208000200a20200008020208000008020008000000a00800000020200000800000000a00008208828020a00000800008020020008008020000800008028000208820000800008008220000000028200220000020800000200000020020020800000800800208000200a00020220220208000000200000a00808028020a00000220028200020800020800000000000020808208000800000008008000000208000000800200808008000220200800000020220008a20000008220008000000200000208220800000a00800020020020800208200800200200208808000000000008200008020020008a00028020000808a00000000800000200800000a00000008000008020000a00000200220200000800200020000200000000a00808a00020028000000000808000000000020800220000200228828228800808208000220a00008008028008a20800200008008000800800828220200000200008000800800000808008000800a00020000000000008800000820008000020000a00208228008000800000000820000200000800000020000008200000000a00200a08800000820a00800020228220008020808000200008020008020200808200800028200000008008000020000220008220000000820000200000a08200800228200000808028208000800028020000020000000808200220008008008200220000000008200200200228800008000008808800020000000020000008220008200020000000a08020000028020800008800000000208000828020800800000000220800a00000000020020200008808208a20200800028000800200000028208000000208000220000a00008000000200000008820020800208200820228820008020800000a00800a00008000220800800000000000000800008000a00800008020220200800220020000000008000020000000200800000000800208808008000820000000800000200008200008200820808020008028a00a00800800220000000008020000220000000000200a00000800028020020208800800008220000a00800000200a00028020200800000208808008820000008020200820000800800200000200008028000000a00800828200200808200000200800200200000200200800008828028800208200800208a20208000000008200008828000020200800800800028000000200000020820800000000008000800220020220020008a00000000a20000800020200200000a00008008800000000020228000808000800200820808028808000200000808800028000200800020000220008028808000200800008020008800008200020208020008a00800000000800220020008200000a20008208000800000820000200208800020000800000000000028000000020800220200000000000000020000208808000800200000008220000808000800020220008008000000020008800028020020a00220000200200000020008000a20200200020008800000208828200000008000020008a00000828808008200008820020020a20200200828000000800000000000a20800000020008000000028020208020800208000208820200008028008820800a20020000800000a20800028200008000000020a00208000800000000000028008200020008208800200800200020808000800808000000020020000000000028200800020800000200808020800220000000820820000000008200020228020208808000008000200200000008220200820828000220808800000000020208028008028000800800000208000008200000008020000008000000020808800008008000800820800200020800008008020000a00008800000a00200820028000800208208820200a20000808008000800000220008000200a08200800200000800828008000000000200008200a00200000800008800a00200820000000008828000008000008820020028000008820800028000000820800200200208228028028800800000008200800200000800000a20000028020008000200000000000800008800820020020808000008200000808220820220000200008000000800800208000000a00200828800000020200020008008000a00000000000020800200000000820800000020000800000828808028000208000000008200008000800200000a00028000000220800800020020000800220000020a00000000000000200000a20800208800000008800208000008808808200800008a00020000200800220000028020000000808000020200200028200000000828020220020008a08020000200200800020008a00000a08028000800808820028008020008200008020220000008008220800000a20000008020200008000028220008800020200200008020020008000808800020200200000228800200a00208200800020000200808008000820008800820200800000020828208000000000020028820008020028020200000a28800020200008008000008200200800820000020008208800208000000000000208000208008028008000200000820200000008820000220000200000020220000800000008028020008a08020200800200800800000020808028008000a20008020000200020800808800000020000020800220800200028000020000208000000020020208000008000800a00008020000000208000820000220800800008220820200020800008200000020028228000200800820000800008008800000220808808000028800000200800020000000808000020220800208800028000000200000020020000a08020200800000008020200000200a28008020800208800000200200008220008200200008020808028000a00a20800228000200200000028200000820000000020a00228000020000208000028008200000200000200a00008020008008000800820808200800200808800028020200000800008a20000a00000020020800000820208000000800000000800208000020000200000200820000020a00000800208200008008808000000008808028028a00200020000028020800000000020000800000800200000a00000000228000008a08020228000008008028000000008820020020800000200828228000000000800000a00008000008000200800020000008020a00a08000008020008000020200000000800020008a20200820008200000800008800200000000208800008a00000a00808020820200a08000000820000008820000800000000020028200000220000008020000220808020220808008008000200000200000200020a08000000220200208800000200a00800800028008020200200000000020000800008200800000220020028000800a00800020820800008020220020000000008200a00a08020000008020808220820000000000008000220220008200020020200200808800008000008808820000a00200820020200800200000008008020800000808208220000828008200800a00200000200800800008820228800808000000008200208820000000200a00020000008800200020000028220008808000220220800000800008800200020800000000a00000020200820008020028008a00a00020000000820008000828208200000a00008000000a08008820028000800020020200000200800820000000200028000000220a00800008000820200020000028020008808800020220008028020228000800008000008000a00000800000a00000800008000a00008000000000020200000820000200008a20000020800008228828000800000000808008000008208000000020208800800008a00008228028020000000800808020000800828000200820208200008208000000000020208000000a08020008200000820000008a20200008020020200a00800820200020008200808200a00a00200828008800000020020028020800000000008800200800828000000800820028008a20208220800200020800200000020000808220828000800200a20000200800000808800000820000008020200000208200000028220808800020020000000020800000220008028820000200800220000200000808008000200000000808020000000808228000000200200020008200000008a20000200800800220820228000000008000020820808000000220820200000008200800008828028028200000a00028000000000020008020020200208000008000800208820008000008000820200a00008020800000000200008000020820000a00008008200800a00008000800000000800228800800800020220000000a00000008a20000828008200000000020000020200808000808008020008a08800200800200000820008000200028808200000808a08820020820008800008000820200a08000008000200820028020020008800808200000000000000020200a00a20000208000808a08000008a00000020828200200800200008020800800220008208200808000000020020008020000220200000208800220800200000000200020008820820008800a00208020000220208220000020000800200008000820008020820200800000a28828220000800000820020200000000020008a20808000000028000a00000000008000008020008200000a08000000008800800200008000000000a00820000200200000028000220008008000000020200000000020020000020008020000000200008008a00800220028000800800208000008220200020000200000808220000008000808800028000220808808000020a00a08020000028800000a20828000820a00008020200000008020820008800008000008000020008220008200220000228000000a00800000828000000a00020028008800008008000020220000028000200200200808008028800000000000020220808200000200000008008800200800200808000220020000000000028000000800808200200000828000020200800200820200200008020008020200a00228020000800800228800020820208800000020220008808020000820800228000000820200000000028020800808000000000000028000020800200000000208820a00a00000200200000008000200020808008000028200008800828008220000208000020000808220000008000200028808028000800000020020a00000028000200820000000008008820208020028200000000800800200200208028820000200200200820020000800a00820008000000820000000000a00a00000008000a00020800000200800208008200220800020008220000a00000000020000000808000200a00208800020008820208208020008200a00200000028000000a20808000000008000808020a00800808028000800008208820000000200000828208000000208000008800200000008200200808008000220020008020000200000800220020000020000a00020020000008020028000220200208008000a20000200000000020000208008020820808200828020800000200028000000800800000228020008028828008800000200000000020000200020220020808800800000800208200020000800000800000200800a08000000008020000028008208200008a00000028a00000800000000020800020008220200800008828020000a00000808208800a08200000000200000020800200200a00800000008200000800820000220808a00800220800808020028020000000000000208000800a08020228800000028800200820a00800028000800200020808000020000800000220200200200800008a00200208800028020200808000000000208828800208020200000000000820000800020020200000028008220800800000808200a00000000008200800008a00020200820000008008000220008208000028a00808a20020020000008020000220820a00200000000800200028008020800208a00020028020000020020008a20a00208000028200808800000008020000200800200000a00028000028000200000800008000208000820020020200000808200800800828020028000800220800228200000008800000020800008008000200000a00808208000008800000008a00200020820008a00208228020000020200200000000000000a28800020020000028820220200200800028020020800000000200200000008000208800800a20008008020200220008020200008820008000200a00000020208200000828808200000808000800000800008808000000000200a00000000200200800020228020000220008000800208208828000000000200020208020800000000220800008000800200820a00020028000020a00200808008000000a00800000200000000800008200000208820000820000800020220000008028008208820000a00020000200000800008020200800200808000820200008000220000000820000008800200800000200220008020020008800808828008028200000800820000220800008800220820a08000820220000a00a08000008000800a00000000820200808808000820000008008028a00208a00000200200800008800200220000000020200200200000820020820008008000000a00208000008208000008028000008020a00800020000220800220000200020000200008208000a00008000008820000800020000a20000808800208200808000020000a00008000808028000008020000000800208000028220800800020800000000008a00800020800008808028000000000808000000a20a08800800000220800020000000800200020000200200000220820208000008008020028800208800008200200200a08000000820800220028208200808000008000000000208000008a00a00200800208020208000800020020200020008008820a00020020028200200020000020000008800000000220200228000000000000800020220800008208800220220008008820000020000808028008000a00a20808008000000020000000800a00200800208200800008820028000200008000220200000828000000a20008220000000820800220808000020000008008020a20200200828020800800000028200020800008800008220000800000200200808800000008020008200808028000008800000000800800208000008200200820028200000808200000228020208008020208000208200000000820800820000200220000000808020a00800008800020800800200008000820000000000020200000000020208200000008008000a00008a00008220020000220008220020808008820220800a00800000000820000200000008800000820808008200200828020028800008220000000020000808800200000008220020028200000008020000000008800800200220000020800008020a00028000028a00800000000228200000800000020a00a00220000208800800800008208800808000820200020200800828008200208200020028000200200020000200000828808200000808000800200000000220000020800a00200800000800008828000200820200828008028000008820828228020000020800000a20200220000020000800008820208800200800000020200200800008000800800a08028020020a00200028200200800a00800220a00008000000200800200020000020020200000800008820000800828008000208028000020020200000820028200000a08008020800000020028200000800000820220020200008000020220208000828000a20008200028000a20800800008008200800800008020a20800000008000200a00008008000020000a00800228200200000008008a00000a00000020020800200020200000008000000200000000200008000000000a28020208820000808800000a00208808000000220000220000000000008a00808200200008228000000800a08000808020000000020820000000a00808020200000008000800008020208a08028000800000000028200000800208800020820200028008008800200800008200000800200020008000008808020008200a08220000028820000000008020000800008000020000800000028000200000800808228000000008020008200000028008008000800820020000800000020808008220008828800000200808000800200800200800820020820008a08020200800200800008000000800008008008200200a00808008020808008008220220000020800228200a00808000020000208800000008000200028020008000800a28000028200200220028020200008000008200220208020020000800000220008028800808800000020820008028020000200200208000000800a00820020200220008000000200800200200020208000a00020020220800200808000008820200008000200800008220028008820000000020200000800000008000200000008008220200000200000028800208008800008220200000000200a00008208000028200000800020008000808a08800020000200200020000000a00a20828008020000208800220020200800828000820808a00028000020000800000028020008820800200200800220000008800200020800028020000800000200800008828800008200208808028020000808020000228000808200000020000800200828000200800a08000220000000208000200a00008000800000020200020008008a00000020820220200800a00800200000000020008020800000028008200000008800020200000000020808000a00008808000000020808200000028000800228000000800200008020008800000220008208020000200000020000200020820000000008220028000800208820020200200008200808020820a00008808028000200208828028020000800020208200000820800208800008800028020020a00200820208020800228008000220000000820000000800a00008000000200008800200820000820808000000a00000000028a00a00000008028200008200000220200800000808000200800020020200800808000020008800000820008208020008208020000800200820000008220008220808000000008200020000800000008800008800808a00000200000000020008208200a00008000000a20a00800008000200800220808000020808008828008200200020800020000000808020000820000820000000200000208000020820008000820208020808208800220800008000028208800000808800208800a08000020000020208000028000820008828000000020808000020200000808008000000000200028020020200000808000000020808008800008200000000020200820008a20028028000200800000000200800020008200a20000220808000800200800028028020808208820020000000000008008200200220000000020208000800200020008020000200820800200000220000800a08000000820200000000028200200820800008a00a08200000000220200220008000200800208000020200000000808000800000020000020020800808000208800208000808200000a08808000028220800000020008220000800000220020000028800208a00000a00808208020200a08020200000000000020200800008820028028020008000808020200008820800200820208028000020a00a00208008008800008200020228220200000000000000800000000028000808200020208000800820808000220000008000200a00000820800020820000008000000220000028028008020808028008028800000200020220000000008000000820a00208808220000a00028800020000a00800000208220208008800200000800220000008800008200028000200000820808020000208028820200000800208808220020200800800220220000000020208000800a00000028000008020800008020000000800200020208020800028000a00000020008800a00808020000a00008028008200800208808008008020200220008008220000000008220800008208020020a00a00228000200020008000820228000008820800008020800028020008200808800000220000800a08000020000008028808020a00200a20800200820800200020200820200800000200000800800000028800200a00000028020000808800020000808020028208200000020028000000208200800008000200028820000a20200008000020820208a20808208000008000000200220800208020208a00000828028020800200800000008200200008020008000200200028000000800800020200000808a28000200000800000008020800200a20820000000808000800008020208000008200220a00000020020200008820008020200000a00800000220200008000220000000800808208000800000820220000000820800008000a08200020000a20008800828000220008a20000020000208200028220a00000208820008000808808000208020200008000000020000020020008800800820020000200808000008020020000028020208000000808008008820000a08820000220200008008200000808220008000000800a00008200200000220008220820a00228000020000a00000800008800000800000200220000808820000220000820000008800200800028028000000828000000220200028020028000200220020228020200008800000020008800020208820800200008000a00208800028000020000220800000800200200800208200a00208000208000000808800020000008808820200a00200208020020000000220000200000000008808020a00000000020200200a00000808220020008000020020a20008020800008200008000020028020800000820020000800228000020200200020808200000a00820008028020008200800028000200000028200000808820008008020800020808200220008008008000220808000828200200200a08828208000008000020028a00200000800008800008200028020020008a20000020020800228000020000000008028008800800000020220000a00208000020800200028000208020200820020000000200220800200200008000800000800800008800008000000828820000000a08800800200820000000028000200008208000008820008800020220200800008800200a00000008820008000000200008208000a08808020208020200028800200a00000828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private theorem mask_ok : primeMask = segmentMask 300000 := by decide +kernel

private theorem fillP {lo hi : ℕ} {xs : List ℕ} (hb : hi < 300000)
    (h : xs.all (fun p => decide (lo<p ∧ p≤hi)) = true) (d : xs.IsChain (· > ·))
    (bits : marks (lo+1) xs = (primeMask >>> (lo+1)) % (2^(hi-lo))) : Primes lo hi xs := by
  rw [mask_ok] at bits
  exact fill le_rfl hb h d bits

private theorem anchor19 : Nat.count Nat.Prime 1800 = 278 := by
  have h := FineRank.pi_ok (n:=1799) (by decide)
  rw [Nat.primesLE_card_eq_primeCounting] at h
  exact h.symm.trans (show FineRank.pi 1799 = 278 by decide +kernel)

private def supply20 : List ℕ := (raw 186 1117 0x10420420420c10c20420c30430810c20c40810810870830450430c20c30450420461820420c11430c30430811470810870c50420c40c30831021050450430831020421840840831812431430c10c50c30430c20461410830c11820c41441440c30840c21021c518114108114708108708108a0841440830c70830c40c60830450431411410c90810830c4 [2])
private def ps20x0x0 : List ℕ := (raw 2 41 0x2 [])
private def ps20x0x1 : List ℕ := (raw 2 47 0x2 [])
private def ps20x0x2 : List ℕ := (raw 6 73 0x3043081 [])
private def ps20x0x3 : List ℕ := (raw 10 127 0x20c4081081087 [])
private def ps20x0x4 : List ℕ := (raw 10 179 0x30450430c20c3 [])
private def ps20x0x5 : List ℕ := (raw 3 193 0x141 [])
private def ps20x0x6 : List ℕ := (raw 90 757 0x11860810830450c30c10c20451c20421c31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c30811850420c30460831051051030c2103 [])
private def ps20x0x7 : List ℕ := (raw 53 1117 0x1021c518114108114708108708108a0841440830c70830c40c60830450431411410c90810830c4 [])
private def ps20x1x0 : List ℕ := (raw 300 19759 0xc3060c118e1020c60490c20c32880430c91430421030cc2031050c72c42030460812c42510432420c31051090c20421080461832420c30c10c614a1890830480451c23c114604c0c81050462c30482850461891460c11410c524118308304c38108114120610b0430811432861441830c30890421890460c20481861c21090861c30c210308a1851c20480463c20cc28c1441851831860c42070c20d22853c604204e1870cb1022431c90830434490480c904c0810c60c61440c81841475030430861c20420421031430c10c30c60cc1411431830c70c368a0c5045105186043 (raw 300 16759 0x204224108310504f08f0450490890c714108a4830831c22851cb0c13c61490421c32c90460c21021031411891472070830c10c204e04e0c10831c21872070831030830c31021021c81030861080451020cd0c51020c61cf0872c41820c41431c50c11461870c32450c42420c10c50451030c50491411820c41461c60841430ca0872071441460490c61460420460c21025820420451830c70830c31034890830460c30c21cb1812450cd3020420421c20c31081815420423030c12421c33891c314604318f0c20c31c204c0830cd1490c40c33c21860480430862410c23460c6 (raw 300 13859 0x50450460832820462450450422883421030860c41860c210b0481c50c61870c22821830430c810b04e10308a08630a0841412011864410831830c40c20433022850c31c20c30460c50450ca08d0810cb04c0830420cc0c40814431081811411431021062c31c23420461440841821c32031020c31031460430c81030c61410c90830c31891031442421c32451051810c61920831020c10891831030c22410813020c31cf0c20c60ca0840840c308f0451841443031821c20c138720118308a1430c31051871472071470c80c40c82850430810860450432c30422441442c1149 (raw 300 11027 0x70810870c63050c41413c20c11821c344610314108a1442011470811832031021020c40c31830830c424228218114304518108a0cf0c210518304e0430812060431443060c90c21c30861031820c60c60482820452440870810cb0c70c314304504204b0420c31831c51831024871830830460c62011442c11830832411830861031820c60c11860870c80c11442434413812c30451810c210b0c114408310218918a0830c40812060451050420c718b10e0422820421c518118804e10b1020c31c21060c308a0890460c20c72451054031430c10c80c118338114420310314c (raw 300 8269 0x102010c20420451c30841432820433c21050c31031820c10c20c11412032821873832822440c20c70c314114610504510614c0421030842450c30431460450c30c40c50c10c30c510c0cb04908414f1090811430430891062480c11831411410c51c230120114114a0810842030c11881020cf0450430830c40c218310608718530318304b1091431c20431440c20cf1c504614120124c2432090c12420c11441430c40830450460830c11821c90832821030840870c21c60813c23030c61870c20422431840c218118f2010cb1c31460c10841430cc1c3084189141141083283 (raw 300 5581 0x31820ca14120d0811830860c40842c108118e0430c30830460860450480480ca2040810812c41831410830431411850451c30831030c81810870c21051030cb0c11470832411470811470842420c108304608a2c60420c30432c10c80c60431880420c708124c1430450450450c114114310f1411440c52431860490c20c32411470c20423011832040c32480420c10c31431862410c22443020420c11821cf1431870c51810831031410870c30830450481842420c60430c33831c21051062420423060c12030c714708f0c30c40c20460c20432c304224108604308d0c3084 (raw 250 3049 0x32c11441430c41820c30431852410830430810860434430c42451c20420c40810c61410810831861060c20c40840870830420c10c52830813020451811440c30c90c20461461081c30810811460c32412012c31030810840c50451c50c60420451812010c20451093020c42010842010840c308604b0c10c20c70c20430831830c70831840c23491440830432c60481021871410840c30810831020431411440871460430812070831030891050c31051870830c1381144087084 [])))))))
private def ps20x1x1 : List ℕ := (raw 300 37607 0x11410c90c34430460832490480c310314910510504224d18b04204b0c31c80ca1460495423010c51810c51020c618408318f2833031460452830c21871491840c608714118f2011830810833422410831db0da0480c318d0810cb0c11860c524118614918310314310204228c0c31471412c31c53422441861460c42031030cb0452850d62431410831c23420461440841821842c40c52430c40c60842451831810c20481861c51c31460460c20c118234324314304914408d14a0c82861441412032852823c108420124204314918724320a0c21030831841411830810c5048 (raw 300 34487 0x2410210b0421c50422831490ca20310308a18b04204614904b0c93c11471442190c51051832412c30420c40c314904b0481c50c11852821c30920420c60421c60c20c10c22850450c604c1860c308c0423010c20c42030451870d10c70c204f2c408310204e04308d24b0432030481811820c31c50c41822411442030cf04524114408418c5011850c60460810832471830873c21051031491021c80c40830450460810831020d03051091410c50422431812012c30c424224610308a0cf2c60432427c20460c504618e0421cb0c10c31470811431051c50c118b244149181182 (raw 300 31393 0xf0520c50c12420c42072031c22820c11460431830c21810c21831020432450c41832c10c62421c308a0c810210b1060c320624f1020420cd08730b0c10c50c70c31850c11851842491431080c310828204504518310314a1493420cf04210318624210b0c11910c918304e1c81c21c60830c14820ca18c0cb0482461890430c30831c204b1060c50c41891831412c70c30890ca2c118c0892412c10861061470812484c30c31850c61030831cf0c510b0c418504504314114624a0c210b0c33c31c31860c50453c12040810c90810c23421031410831020cf1810c308a2c4081 (raw 300 28309 0x20c45010811890831050c92411881030830c168708a2010831810c61830871430c71472040c60842c30492c30490c81c50c60430842462010870841863c81020432c61050c30c70c91460450423421840891051c80c31050c40c614a1440863490862433c31032c60420c30450420c30432c90c91841831460480450452432820432c30c90c71880430c21c60812484860c738118318308120f10c0cf1412420c610b0432c90450453c13831c80ca2010c24020420c11820c31810c20c40c228240510804b0420c40c81c224408a0c618314114118e1890491441580420c4141 (raw 300 25237 0x11890922461810810841824832411850c63040c320604914a1410c90815030480421091460c114408318114910308a0834830450cc0c720324114a1440c20c11411820421050c62471881032040810c93091460421c50c30c91813891c81873062c30451020421c60c20c708108f0c10c504f2c10831030c81860c40813060831030c504318e1c30861031820c70c61430c40c30810841821c914120328314408f48610b1810c62030c12423421091441431c228b24610e1830c40c63081c21c60c518a0c210918914108a1470830453090422881c51c30832831430460cf144 (raw 247 22153 0x1c81060cb0451032c12c31051860450c60421c50432421842460c30830c708118608324918120610914d0831030c20452820c408a14144108c0461850c118f0c620604b2461c50461820420c604824150420310504224414418224124504204210e0432c60c72420c40c31440812450ca2c40cf0810890cf0421030831874470c20430870810ce0420c414114114108f0461852461c50460c50c71821c22411440841462491032481c30c51c20c11860830c60480460c21c3 []))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor20 : Nat.count Nat.Prime 1414804524 = 70688009 := by
  have kh0x0 : parts 1414804523 1122 131072 supply20 ps20x0x0 = 6720671 := by decide +kernel
  have kh0x1 : parts 1414804523 1122 131072 supply20 ps20x0x1 = 5116237 := by decide +kernel
  have kh0x2 : parts 1414804523 1122 131072 supply20 ps20x0x2 = 8905587 := by decide +kernel
  have kh0x3 : parts 1414804523 1122 131072 supply20 ps20x0x3 = 6819676 := by decide +kernel
  have kh0x4 : parts 1414804523 1122 65536 supply20 ps20x0x4 = 3325663 := by decide +kernel
  have kh0x5 : parts 1414804523 1122 32768 supply20 ps20x0x5 = 720150 := by decide +kernel
  have kh0x6 : fastParts 1414804523 supply20 ps20x0x6 = 5918316 := by decide +kernel
  have kh0x7 : fastParts 1414804523 supply20 ps20x0x7 = 143024 := by decide +kernel
  have kh1x0 : summary 1414804523 1 131072 supply20 ps20x1x0 = 40997824 := by decide +kernel
  have kh1x1 : summary 1414804523 1 65536 supply20 ps20x1x1 = 8817479 := by decide +kernel
  have base : Primes 0 1122 supply20 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g0x0 : Primes 31 41 ps20x0x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x0 : (∑ j ∈ band 31 41, (second 1414804523 1122) j) = 6720671 :=
    sPart base g0x0 (by decide) (by decide) (by decide) (by decide) kh0x0
  have g0x1 : Primes 41 47 ps20x0x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x1 : (∑ j ∈ band 41 47, (second 1414804523 1122) j) = 5116237 :=
    sPart base g0x1 (by decide) (by decide) (by decide) (by decide) kh0x1
  have mh0x1 : (∑ j ∈ band 31 47, (second 1414804523 1122) j) = 11836908 :=
    combine (second 1414804523 1122) (by decide) (by decide) h0x0 h0x1
  have g0x2 : Primes 47 73 ps20x0x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x2 : (∑ j ∈ band 47 73, (second 1414804523 1122) j) = 8905587 :=
    sPart base g0x2 (by decide) (by decide) (by decide) (by decide) kh0x2
  have mh0x2 : (∑ j ∈ band 31 73, (second 1414804523 1122) j) = 20742495 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x1 h0x2
  have g0x3 : Primes 73 127 ps20x0x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x3 : (∑ j ∈ band 73 127, (second 1414804523 1122) j) = 6819676 :=
    sPart base g0x3 (by decide) (by decide) (by decide) (by decide) kh0x3
  have mh0x3 : (∑ j ∈ band 31 127, (second 1414804523 1122) j) = 27562171 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x2 h0x3
  have g0x4 : Primes 127 179 ps20x0x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x4 : (∑ j ∈ band 127 179, (second 1414804523 1122) j) = 3325663 :=
    sPart base g0x4 (by decide) (by decide) (by decide) (by decide) kh0x4
  have mh0x4 : (∑ j ∈ band 31 179, (second 1414804523 1122) j) = 30887834 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x3 h0x4
  have g0x5 : Primes 179 193 ps20x0x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x5 : (∑ j ∈ band 179 193, (second 1414804523 1122) j) = 720150 :=
    sPart base g0x5 (by decide) (by decide) (by decide) (by decide) kh0x5
  have mh0x5 : (∑ j ∈ band 31 193, (second 1414804523 1122) j) = 31607984 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x4 h0x5
  have g0x6 : Primes 193 757 ps20x0x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x6 : (∑ j ∈ band 193 757, (second 1414804523 1122) j) = 5918316 :=
    qPart base g0x6 (by decide) (by decide) (by decide) (by decide) kh0x6
  have mh0x6 : (∑ j ∈ band 31 757, (second 1414804523 1122) j) = 37526300 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x5 h0x6
  have g0x7 : Primes 757 1122 ps20x0x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x7 : (∑ j ∈ band 757 1122, (second 1414804523 1122) j) = 143024 :=
    qPart base g0x7 (by decide) (by decide) (by decide) (by decide) kh0x7
  have mh0x7 : (∑ j ∈ band 31 1122, (second 1414804523 1122) j) = 37669324 :=
    combine (second 1414804523 1122) (by decide) (by decide) mh0x6 h0x7
  have g1x0 : Primes 1122 19759 ps20x1x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x0 : (∑ j ∈ band 1122 19759, (fun p => phi 1122 (1414804523/p)) j) = 40997824 :=
    sumPart base g1x0 (by decide) (by decide) (by decide) kh1x0
  have g1x1 : Primes 19759 37613 ps20x1x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x1 : (∑ j ∈ band 19759 37613, (fun p => phi 1122 (1414804523/p)) j) = 8817479 :=
    sumPart base g1x1 (by decide) (by decide) (by decide) kh1x1
  have mh1x1 : (∑ j ∈ band 1122 37613, (fun p => phi 1122 (1414804523/p)) j) = 49815303 :=
    combine (fun p => phi 1122 (1414804523/p)) (by decide) (by decide) h1x0 h1x1
  have term : first 1414804523 (below supply20 31 1122) = 140632619 := by decide +kernel
  have v : phi 1122 1414804523 = 113292623 :=
    full_phi base le_rfl (by decide) term (show short31 1414804523 = 216255918 by decide +kernel) mh0x7 (by decide)
  exact integral (x:=1414804523) (z:=37613) (a:=187) (u:=3797) (r:=70688009)
    (by decide) (by decide) (by decide) (by decide) (by decide) base v
    (by decide +kernel) (by decide +kernel) (by decide) mh1x1 (by decide)

private def supply21 : List ℕ := (raw 244 1553 0x10420420420c10c20420c30430810c20c40810810870830450430c20c30450420461820420c11430c30430811470810870c50420c40c30831021050450430831020421840840831812431430c10c50c30430c20461410830c11820c41441440c30840c21021c518114108114708108708108a0841440830c70830c40c60830450431411410c90810830c40c32c11441430c41820c30431852410830430810860434430c42451c20420c40810c61410810831861060c2 [2])
private def ps21x0x0 : List ℕ := (raw 2 41 0x2 [])
private def ps21x0x1 : List ℕ := (raw 2 47 0x2 [])
private def ps21x0x2 : List ℕ := (raw 6 73 0x3043081 [])
private def ps21x0x3 : List ℕ := (raw 10 127 0x20c4081081087 [])
private def ps21x0x4 : List ℕ := (raw 10 179 0x30450430c20c3 [])
private def ps21x0x5 : List ℕ := (raw 12 241 0x50420461820420c1 [])
private def ps21x0x6 : List ℕ := (raw 67 659 0xc30c10c20451c20421c31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c30811850420c3 [])
private def ps21x0x7 : List ℕ := (raw 104 1423 0x60831051051030c21030840871460450420451c20421c20422821051020c31c20c31031820c11410c50450432420420c31030cb0451050c31060830c10c61490420c10c20421810d10c3109147 [])
private def ps21x0x8 : List ℕ := (raw 21 1553 0x420c40810c61410810831861060c2 [])
private def ps21x1x0 : List ℕ := (raw 300 20327 0x90c20421080461832420c30c10c614a1890830480451c23c114604c0c81050462c30482850461891460c11410c524118308304c38108114120610b0430811432861441830c30890421890460c20481861c21090861c30c210308a1851c20480463c20cc28c1441851831860c42070c20d22853c604204e1870cb1022431c90830434490480c904c0810c60c61440c81841475030430861c20420421031430c10c30c60cc1411431830c70c368a0c50451051860430872041832c11440cb04b0c41461811431810871410c90861091830c20c31c20461820c9246048184245342 (raw 300 17351 0x91472070830c10c204e04e0c10831c21872070831030830c31021021c81030861080451020cd0c51020c61cf0872c41820c41431c50c11461870c32450c42420c10c50451030c50491411820c41461c60841430ca0872071441460490c61460420460c21025820420451830c70830c31034890830460c30c21cb1812450cd3020420421c20c31081815420423030c12421c33891c314604318f0c20c31c204c0830cd1490c40c33c21860480430862410c23460c608c3060c118e1020c60490c20c32880430c91430421030cc2031050c72c42030460812c42510432420c3105 (raw 300 14449 0xa08630a0841412011864410831830c40c20433022850c31c20c30460c50450ca08d0810cb04c0830420cc0c40814431081811411431021062c31c23420461440841821c32031020c31031460430c81030c61410c90830c31891031442421c32451051810c61920831020c10891831030c22410813020c31cf0c20c60ca0840840c308f0451841443031821c20c138720118308a1430c31051871472071470c80c40c82850430810860450432c30422441442c11491c204224108310504f08f0450490890c714108a4830831c22851cb0c13c61490421c32c90460c2102103141 (raw 300 11593 0x218114304518108a0cf0c210518304e0430812060431443060c90c21c30861031820c60c60482820452440870810cb0c70c314304504204b0420c31831c51831024871830830460c62011442c11830832411830861031820c60c11860870c80c11442434413812c30451810c210b0c114408310218918a0830c40812060451050420c718b10e0422820421c518118804e10b1020c31c21060c308a0890460c20c72451054031430c10c80c118338114420310314c2850450460832820462450450422883421030860c41860c210b0481c50c61870c22821830430c810b04e103 (raw 300 8783 0x610504510614c0421030842450c30431460450c30c40c50c10c30c510c0cb04908414f1090811430430891062480c11831411410c51c230120114114a0810842030c11881020cf0450430830c40c218310608718530318304b1091431c20431440c20cf1c504614120124c2432090c12420c11441430c40830450460830c11821c90832821030840870c21c60813c23030c61870c20422431840c218118f2010cb1c31460c10841430cc1c30841891411410832830870810870c63050c41413c20c11821c344610314108a1442011470811832031021020c40c31830830c4242 (raw 300 6091 0x31411850451c30831030c81810870c21051030cb0c11470832411470811470842420c108304608a2c60420c30432c10c80c60431880420c708124c1430450450450c114114310f1411440c52431860490c20c32411470c20423011832040c32480420c10c31431862410c22443020420c11821cf1431870c51810831031410870c30830450481842420c60430c33831c21051062420423060c12030c714708f0c30c40c20460c20432c304224108604308d0c30841502010c20420451c30841432820433c21050c31031820c10c20c11412032821873832822440c20c70c3141 (raw 250 3539 0x40840870830420c10c52830813020451811440c30c90c20461461081c30810811460c32412012c31030810840c50451c50c60420451812010c20451093020c42010842010840c308604b0c10c20c70c20430831830c70831840c23491440830432c60481021871410840c30810831020431411440871460430812070831030891050c31051870830c13811440870841831820ca14120d0811830860c40842c108118e0430c30830460860450480480ca2040810812c4183141083 [])))))))
private def ps21x1x1 : List ℕ := (raw 300 41543 0x108928321320108305454708304c1430491460480432031020450c41412481062460c61430c918708114a0c60c83422410901440c20c31c32420491441441410830455441820c90481020451c614a08415308304528518318d18210e10210c0c51032061051842c30450431430c40c21ce10824408328224304c3030c618204b0450c41822890c218c0c36c40c235208108d1860830c41850462090c40c624505b08114f1840842071830831830421c60870cc0c314618a2430c81020ca0900871410c62010831811440c20451c30c62511050cc0c114604f1471862030c1242 (raw 300 38321 0x61020c63ca0cc0c518114a0c30861c52461031821c50463c80460c20420cd0890420c76c36812030c63420432c30461831490461852460c40c50c408108a3030c51c504b0c714d0891061851831080c40c32c114a1435890c50420c708d08118510210608610b1031490c31031821091460c60430812061871470c518118308304608d0c90c50c124510234528320a1851050480ca14a08f0421080490810c52461c90c82830840c20c61050460c20431412061c50c40ce04324f4412060492031051051055830c22820421ce1032073c33c21c50c31022460c12c61031821c2 (raw 300 35117 0x12c120714304614a0870c248108318108718308304308a1411431813061830c230108c0430831080c11461c34431c30813cb1020c40813810c23492c10c80c12060460830c71431060890451080c33c11490451021063140461431811820420c91c60c21cf0841440c52440872031020c11411820420c408340c1442450431410890c604804b0c31090891840c22833cb1810c909f0811831411863810872c30430c51c20450c41471430462c91052460460860450432430d10c11820c92412030c40c52441441410893462c10812c30c720328518125508c043146043144083 (raw 300 32099 0x41830c81893c40810833421cc2c30431431c30c61430461461092450c42030c420a0811411460c40c528524d0833c10840c61890842c30464432460c13872070871820c30520832863032c12091862410c30c20c70812c41831431062460c504b1c30c224328b04630224904b0421841851c20492130c30c61431840c20c73c31442c31061411410c50451892830842c30cf0c70c618314114f04810204324204308d0840c50420c40833c60430c228b1020429040842c108714108a0c52432880c40c22862c10811852412c324f0451c51086431441460c904b0c10831030c5 (raw 300 28879 0x32071431810c21091880421c210618f2040810cb1841430c31c324518114108d0861022441472030c414310318528510218d2421890cf0c40cb1810830c11410830c10cb2432461060c51812011411490ca0810cb0c32431c62010c30871820492121831ce0460c60c20483c43033c50490831842c10cb24114114f04e0c72032880430900810830460830c604308310308a0901442012c10831032070891022831860c50450463862412451056010831050453c14831430490831081c80c708a0830451810c60c30860430860c40810c91431060cb0431890870c2283204084 (raw 300 25849 0x22820d20c11433031c80c90452851030830450460810841431891c62040c810204324c2451810871430c324604e2472061cc18b0c11440810871830831c20423c30431413cb0420c40c320618310204c1820c40c31410c63870c21840c60831c31850c31030c20421060872450480ca0c51023d21842c60431880c304908d0842451050c708a2c91843860c310318c2070871831462830842462450422851c20c114c24108a2071470c20ca0c50c11833c51030831140420462420c41432490462040c20c305a1c22880420c60431860c21c50c31c51c810318210b0c124b0c1 (raw 250 22777 0x40c308114a0831022850510423011861430463c31881812c91871411860810831812090541080c41410891051060890491410810843810cb1831c90831030c510204914328b1033c20422433c10840c20c61d11c30810c21c20433810831050450450423c11861491871411831431c60870890451021051892440c92070c31470830461820c31812011830870c20462424891860420421060920c904614318c1030c81812452850432420540c12010842451830451020c6045244 [])))))))
private def ps21x1x2 : List ℕ := (raw 300 61519 0x12420c40831810c339308420d08114604510314604504c08f3430c90c32c11493422440c31880c42031080557440830421080ca0861831811410cb0450c40c51c30c224414420714114118308a1446841430451050c310504b0420c708130608d2420c73c308304b1020c12c31080c708324418318c3c811110b0c71491c21840920c30450422830c51830541033830462423070c314a1472072031120861831991830830c40c50450491472040c22820450c72454c52411411820421c31445032821840d110b1061412151842c42c40d10430870c804b0c430b0c11820c7084 (raw 300 58153 0x91063810c218330310528810f0c30811470c540b2410810842c42463812062471491834051c31411410cb0420c41431c30863cc0c31030810831030cb2440812430812092850c33c118e0c30c11851092421091413811470813c62cd1440c51081c30c51c308114604314408114d2c30462423421050c714124314a0c308c0421032072090421811410c61430ca0c20d30831870861051861020c71431811490491441411821ce0480490c50c42073c528314c04e0462031120840871851060831020c72c40c20450ca1440c32c90480ca08d0872c70860c40830cd141249081 (raw 300 54979 0x42c304e2412450c71411470c504b0c40c81842c10872460cc0c50462c90ca0c51c204318b1c608310b0451845010c510254a0901850c61811440c21023490843832431811430c71461cc0c228b0490831812091c30c20c42421cf0891050421060862411850481023c10ce04504914708d0c908a0c210908634c08a2c124b0421810c30c20c708c18324118e1c20c42c31891022830830490c218610e0c414130614c1052860c61821c63112441432440842070c20cc0430830480c328c0810870890431821c20492030c120a0c33c21033080c31063c224910234504b1051c3 (raw 300 51679 0xd0830c12c424224408c04618205a0490c20c604318510204c1411411832540ca2011831460420c71862c31020482460432030430863c42012453010cc0812c12010c60891021c224c0c10c50454c31470c330204620720604314d0811830861061490c73810c50421d10432c11470812041431051020c12030c93c70c23c114708a1440842421c308c0c32490520c51c608304f0c204338a08a18c2091870c21901831441432412070cb0c60490843c60860454cb0421c318c0810871850480ca08a2c60420462cc0c30430830451860c10c81030891861c21831032431461c3 (raw 300 48491 0x50d21c60891021c50451020492061c51c30d51430ca1441821890451c91491030870c53c70c30864c20420c41850c90d90c20c61054032c11462410c23c40c324504218a1443050432c304914604f2463810c20c70c61440863451032011491c30831c80430862822820c605208304504b1031461891cc48228c14304e0c91020c40c20463891c81c91440c20c310b1811490c12450461494030830c40c314a0c61441470c51c204b24114108a0814411831411490c71862c40c80c40860c40920c328c0c62450453432040c230910618524604c0862461c50423061c50c10c2 (raw 300 45179 0x120708108a2450450c63c42461410c308618108624c0450c42040c61470c60c30813020c40c20420c708414c30604318b3c10c91430c40810c51050c42031c308c1050460c24812c31031440c614714324604608d1472091091860c81cc14610b0c115e0c10842071433031893013c20460c50421c32011442ca0c240324204204211a1cb04b2851050430870832820c11860c62011851020c13861051810873840c20420c119d0c71410ce4023c40c20c61810830c72043c204510308334218114918624108610614a0842061032041461c30841822835042034810c20c12c9 (raw 44 41969 0xf1c20c30430831c30841460d01442c114330408f0c11881030831081c30c2045 [])))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor21 : Nat.count Nat.Prime 3786675018 = 180302245 := by
  have kh0x0 : parts 3786675017 1558 131072 supply21 ps21x0x0 = 19261345 := by decide +kernel
  have kh0x1 : parts 3786675017 1558 131072 supply21 ps21x0x1 = 14749870 := by decide +kernel
  have kh0x2 : parts 3786675017 1558 131072 supply21 ps21x0x2 = 26019200 := by decide +kernel
  have kh0x3 : parts 3786675017 1558 131072 supply21 ps21x0x3 = 20347399 := by decide +kernel
  have kh0x4 : parts 3786675017 1558 65536 supply21 ps21x0x4 = 9777318 := by decide +kernel
  have kh0x5 : parts 3786675017 1558 32768 supply21 ps21x0x5 = 7000747 := by decide +kernel
  have kh0x6 : fastParts 3786675017 supply21 ps21x0x6 = 13441156 := by decide +kernel
  have kh0x7 : fastParts 3786675017 supply21 ps21x0x7 = 2523072 := by decide +kernel
  have kh0x8 : fastParts 3786675017 supply21 ps21x0x8 = 8181 := by decide +kernel
  have kh1x0 : summary 3786675017 1 131072 supply21 ps21x1x0 = 90532716 := by decide +kernel
  have kh1x1 : summary 3786675017 1 65536 supply21 ps21x1x1 = 24071526 := by decide +kernel
  have kh1x2 : summary 3786675017 1 65536 supply21 ps21x1x2 = 13096440 := by decide +kernel
  have base : Primes 0 1558 supply21 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g0x0 : Primes 31 41 ps21x0x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x0 : (∑ j ∈ band 31 41, (second 3786675017 1558) j) = 19261345 :=
    sPart base g0x0 (by decide) (by decide) (by decide) (by decide) kh0x0
  have g0x1 : Primes 41 47 ps21x0x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x1 : (∑ j ∈ band 41 47, (second 3786675017 1558) j) = 14749870 :=
    sPart base g0x1 (by decide) (by decide) (by decide) (by decide) kh0x1
  have mh0x1 : (∑ j ∈ band 31 47, (second 3786675017 1558) j) = 34011215 :=
    combine (second 3786675017 1558) (by decide) (by decide) h0x0 h0x1
  have g0x2 : Primes 47 73 ps21x0x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x2 : (∑ j ∈ band 47 73, (second 3786675017 1558) j) = 26019200 :=
    sPart base g0x2 (by decide) (by decide) (by decide) (by decide) kh0x2
  have mh0x2 : (∑ j ∈ band 31 73, (second 3786675017 1558) j) = 60030415 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x1 h0x2
  have g0x3 : Primes 73 127 ps21x0x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x3 : (∑ j ∈ band 73 127, (second 3786675017 1558) j) = 20347399 :=
    sPart base g0x3 (by decide) (by decide) (by decide) (by decide) kh0x3
  have mh0x3 : (∑ j ∈ band 31 127, (second 3786675017 1558) j) = 80377814 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x2 h0x3
  have g0x4 : Primes 127 179 ps21x0x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x4 : (∑ j ∈ band 127 179, (second 3786675017 1558) j) = 9777318 :=
    sPart base g0x4 (by decide) (by decide) (by decide) (by decide) kh0x4
  have mh0x4 : (∑ j ∈ band 31 179, (second 3786675017 1558) j) = 90155132 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x3 h0x4
  have g0x5 : Primes 179 248 ps21x0x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x5 : (∑ j ∈ band 179 248, (second 3786675017 1558) j) = 7000747 :=
    sPart base g0x5 (by decide) (by decide) (by decide) (by decide) kh0x5
  have mh0x5 : (∑ j ∈ band 31 248, (second 3786675017 1558) j) = 97155879 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x4 h0x5
  have g0x6 : Primes 248 659 ps21x0x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x6 : (∑ j ∈ band 248 659, (second 3786675017 1558) j) = 13441156 :=
    qPart base g0x6 (by decide) (by decide) (by decide) (by decide) kh0x6
  have mh0x6 : (∑ j ∈ band 31 659, (second 3786675017 1558) j) = 110597035 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x5 h0x6
  have g0x7 : Primes 659 1423 ps21x0x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x7 : (∑ j ∈ band 659 1423, (second 3786675017 1558) j) = 2523072 :=
    qPart base g0x7 (by decide) (by decide) (by decide) (by decide) kh0x7
  have mh0x7 : (∑ j ∈ band 31 1423, (second 3786675017 1558) j) = 113120107 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x6 h0x7
  have g0x8 : Primes 1423 1558 ps21x0x8 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x8 : (∑ j ∈ band 1423 1558, (second 3786675017 1558) j) = 8181 :=
    qPart base g0x8 (by decide) (by decide) (by decide) (by decide) kh0x8
  have mh0x8 : (∑ j ∈ band 31 1558, (second 3786675017 1558) j) = 113128288 :=
    combine (second 3786675017 1558) (by decide) (by decide) mh0x7 h0x8
  have g1x0 : Primes 1558 20327 ps21x1x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x0 : (∑ j ∈ band 1558 20327, (fun p => phi 1558 (3786675017/p)) j) = 90532716 :=
    sumPart base g1x0 (by decide) (by decide) (by decide) kh1x0
  have g1x1 : Primes 20327 41543 ps21x1x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x1 : (∑ j ∈ band 20327 41543, (fun p => phi 1558 (3786675017/p)) j) = 24071526 :=
    sumPart base g1x1 (by decide) (by decide) (by decide) kh1x1
  have mh1x1 : (∑ j ∈ band 1558 41543, (fun p => phi 1558 (3786675017/p)) j) = 114604242 :=
    combine (fun p => phi 1558 (3786675017/p)) (by decide) (by decide) h1x0 h1x1
  have g1x2 : Primes 41543 61535 ps21x1x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x2 : (∑ j ∈ band 41543 61535, (fun p => phi 1558 (3786675017/p)) j) = 13096440 :=
    sumPart base g1x2 (by decide) (by decide) (by decide) kh1x2
  have mh1x2 : (∑ j ∈ band 1558 61535, (fun p => phi 1558 (3786675017/p)) j) = 127700682 :=
    combine (fun p => phi 1558 (3786675017/p)) (by decide) (by decide) mh1x1 h1x2
  have term : first 3786675017 (below supply21 31 1558) = 401595572 := by decide +kernel
  have v : phi 1558 3786675017 = 290334143 :=
    full_phi base le_rfl (by decide) term (show short31 3786675017 = 578801427 by decide +kernel) mh0x8 (by decide)
  exact integral (x:=3786675017) (z:=61535) (a:=245) (u:=5944) (r:=180302245)
    (by decide) (by decide) (by decide) (by decide) (by decide) base v
    (by decide +kernel) (by decide +kernel) (by decide) mh1x2 (by decide)

private def supply22 : List ℕ := (raw 300 2161 0x20421c20c11410c30830c11410811860810830450c30c10c20451c20421c31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c30811850420c30460831051051030c21030840871460450420451c20421c20422821051020c31c20c31031820c11410c50450432420420c31030cb0451050c31060830c10c61490420c10c20421810d10c31091470810831020431850420420c61841830831021021c20c108304314a0c204c0811460451030c32430811851842070c20420451830c904804b0c40c2042103141147143181081146048043081144 (raw 25 101 0x410810810830430810830c10c2043083102 [2]))
private def ps22x0x0 : List ℕ := (raw 2 41 0x2 [])
private def ps22x0x1 : List ℕ := (raw 2 47 0x2 [])
private def ps22x0x2 : List ℕ := (raw 6 73 0x3043081 [])
private def ps22x0x3 : List ℕ := (raw 10 127 0x20c4081081087 [])
private def ps22x0x4 : List ℕ := (raw 10 179 0x30450430c20c3 [])
private def ps22x0x5 : List ℕ := (raw 12 241 0x50420461820420c1 [])
private def ps22x0x6 : List ℕ := (raw 12 313 0x30c3043081147081 [])
private def ps22x0x7 : List ℕ := (raw 1 317 0x0 [])
private def ps22x0x8 : List ℕ := (raw 50 641 0x31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c3081185 [])
private def ps22x0x9 : List ℕ := (raw 61 1051 0x830c11820c41441440c30840c21021c518114108114708108708108a0841440830c70830c40c6083045043141 [])
private def ps22x0x10 : List ℕ := (raw 87 1693 0x432420420c31030cb0451050c31060830c10c61490420c10c20421810d10c31091470810831020431850420420c61841830831021021c20c108304314a0c204c [])
private def ps22x0x11 : List ℕ := (raw 62 2161 0x11460451030c32430811851842070c20420451830c904804b0c40c2042103141147143181081146048043081144 [])
private def ps22x1x0 : List ℕ := (raw 300 21143 0x20450ca1851060c30c22410862411830812061870842421870c30840c228614708120118f08330a3051061460c61831081c308348a14f1810813861c32c40890c72420c10d12412032413020431831851032061051d40c10c21870810810840c50c30430c31833050450c60c31c30da2831411441461810c21c81060cb0451032c12c31051860450c60421c50432421842460c30830c708118608324918120610914d0831030c20452820c408a14144108c0461850c118f0c620604b2461c50461820420c604824150420310504224414418224124504204210e0432c60c7242 (raw 300 18121 0x31090830431411440c31412450460831051871821050c32821c81c51051812431851810811830840960810811460c31c20c30c40d22420c11830c30872c604914334c0810810870830c420605508108c0c30490870ce2470c51810c63c30830c70813020c33452431030cf0861812010c218904308d18318230c1830463840831812430830ca2010c32450c10840c33080c41431cb1080c118204b1094410c90830c41442430810842011860c90830c30431852862420c120114708f04518130320414118b0c120a1411862451830450431490460c20c130e0420450481842c1 (raw 300 15217 0x11851021060870c80c40830c40c51810c32040c31850432420c30c62440c51090870c91441460431864820c40830422460c40c308904204c0830c73c30831832821021030c23c114610510c0c608708304e1c80460c22850c30c41461c51c81c51c320310320a1410c20421811410cb0c108910510b0452470810890420c41413c23c11412422431c50422920c20c708a1472c304f1852410870cb2411830840840c50462451c81c20c30430813813830420c70861c81c20c40c20c30c40840872040c21842011440833431440831873c21cb1060831050c71430451861c30c9 (raw 300 12373 0x71460c40921c60c20c118318804510b0460c20c90460c21840c60831830461821c32030451090d104e04b0c11460430842c30451020c40862462820c31020481811441410831c62c438108a0810871460462013842c40830c70841830c22822411830831c91441500c50c30432030460ce0451080c40c530a1411411820ca08118914114108a20d0840c21831061830842c12071431861c308a0860c10c32042c13840c228218c2821050480461910420c60c31030810cc08a1430c70830c11831411432823420432c13020c10833031020510c42060450450c408418b0c708d (raw 300 9491 0x20421080c30462040833c11410c20c31030860c41821c614c0c60c12c42450c70810c51030833c71411850480493090c82430490830451050c31020c11411820c30460872420ca0840c21021c308718204f08c0c31861c30810890c61030860463c80432c70c51830421050c33070c21062450450420ca0c21c20421c318c14310504f0830460870d11840c50422851080451c20460c80c40840831030c60c20c310908a0860450c11460422833c30841460c13810c20481810c510c1832430870c21840c608318318120a0811491021c20432c31c30c50c11410812c10830c6 (raw 300 6803 0x11411411430450450c43c50451031490c61812430830c90451c308108c0460c81030c92010830430c50c618904308910c0810830460873c50c61c31460420c40c50421c30c20c11412061090831810c30ce0c708414418908108c1830480c31c51c23c30c31030811830810cb0c10890421810c23430c21054080430810811470c21050ca0810cf0841430c40c60830430830450480ca0861ce0ca0891030831c30c50451841411441853010840c21091430c10c51811430c31031430430c31443032c12421053c42420450c10c22441892030460c504504314708c048045045 (raw 250 4211 0xc0831080421080421030c21812c30430831c30810c20c60c31c20c610308d2451020c10cb1812040861c50421030c20420c40810c50451021c51810c20481c20c40c22441430c41461c20c304e0451021c21060c60832850483420460c218310210b0420463810c30c20c118218114120120328810204204b1060c50420c10c50461411470c20c40c32060421c30841440c32c30451c20c90451c20451c21090830420c118228b1810830c10cb0432031810c62010831c2049305 [])))))))
private def ps22x1x1 : List ℕ := (raw 300 42337 0x51050420c11551060832412040811471852821054c20c114a1460c63460843840843031440c818414610b0c11410c50c31030873842091020ca0890c130c0c31860812c114310608a2430863030db10308d4820423461820c31061411882431031891416c20453c61021081c60c20c60c10871821c33030c51862890c32040832824021c50431880420c60451030811470c31894441433030451813c51c61880c30490833c70830c10c20c70c210518340510b0450cc1023c30462040c20c42070c30811460481c204228914114318f1091850430c2186042189301143108103 (raw 300 39191 0x228c0c31471412c31c53422441861460c42031030cb0452850d62431410831c23420461440841821842c40c52430c40c60842451831810c20481861c51c31460460c20c118234324314304914408d14a0c82861441412032852823c108420124204314918724320a0c21030831841411830810c50481871431033810c93d10481812480c41441441560c308a0810873840c81cf0cf0871430c408918304b1840c608708304224a0c84c80420c15151c20c13050c12451812010c80c40811431050492041891831850c32461c204528318320d0890424051030830c70c9081245 (raw 300 36011 0x32030481811820c31c50c41822411442030cf04524114408418c5011850c60460810832471830873c21051031491021c80c40830450460810831020d03051091410c50422431812012c30c424224610308a0cf2c60432427c20460c504618e0421cb0c10c31470811431051c50c118b2441491811821811410c90c34430460832490480c310314910510504224d18b04204b0c31c80ca1460495423010c51810c51020c618408318f2833031460452830c21871491840c608714118f2011830810833422410831db0da0480c318d0810cb0c11860c5241186149183103143102 (raw 300 32909 0xe1c81c21c60830c14820ca18c0cb0482461890430c30831c204b1060c50c41891831412c70c30890ca2c118c0892412c10861061470812484c30c31850c61030831cf0c510b0c418504504314114624a0c210b0c33c31c31860c50453c12040810c90810c23421031410831020cf1810c308a2c40810a410210b0421c50422831490ca20310308a18b04204614904b0c93c11471442190c51051832412c30420c40c314904b0481c50c11852821c30920420c60421c60c20c10c22850450c604c1860c308c0423010c20c42030451870d10c70c204f2c408310204e04308d24b (raw 300 29759 0x30450420c30432c90c91841831460480450452432820432c30c90c71880430c21c60812484860c738118318308120f10c0cf1412420c610b0432c90450453c13831c80ca2010c24020420c11820c31810c20c40c228240510804b0420c40c81c224408a0c618314114118e1890491441580420c414114f0520c50c12420c42072031c22820c11460431830c21810c21831020432450c41832c10c62421c308a0c810210b1060c320624f1020420cd08730b0c10c50c70c31850c11851842491431080c310828204504518310314a1493420cf04210318624210b0c11910c9183 (raw 300 26687 0x708108f0c10c504f2c10831030c81860c40813060831030c504318e1c30861031820c70c61430c40c30810841821c914120328314408f48610b1810c62030c12423421091441431c228b24610e1830c40c63081c21c60c518a0c210918914108a1470830453090422881c51c30832831430460cf1440c20c45010811890831050c92411881030830c168708a2010831810c61830871430c71472040c60842c30492c30490c81c50c60430842462010870841863c81020432c61050c30c70c91460450423421840891051c80c31050c40c614a1440863490862433c31032c6042 (raw 250 23603 0x40c31440812450ca2c40cf0810890cf0421030831874470c20430870810ce0420c414114114108f0461852461c50460c50c71821c22411440841462491032481c30c51c20c11860830c60480460c21c30811890922461810810841824832411850c63040c320604914a1410c90815030480421091460c114408318114910308a0834830450cc0c720324114a1440c20c11411820421050c62471881032040810c93091460421c50c30c91813891c81873062c30451020421c60c2 [])))))))
private def ps22x1x2 : List ℕ := (raw 300 64783 0x310c2c30460831c210c0830c12ca0c21c20c31031431032070c32c33100c90c91443c90c81831810c21840cb1030871492850430813890450c30c750c04210608a0902480d21030831c20cd0c51c91430c71430c70cc0872c41851062452443051023032430453c11410815013840c32431470893c90463c33c22460421c314310314604318504908a0831c30cb0c31092450450430831890451022410c30c51050c91841830831c80460834c30c828e2850c31c23421c52473810872013831034440890481035042423c31813c31475071411851021030ce0421872043c8241 (raw 300 61381 0x31020c33450492420480490831020c60430ce4c21083420451811440c51811413023cd0c32430cb04524d0891030c62031080c420155d1020c10842032821860c60450432c11431031470c30891051081c50450460c228511a1050c11441430c41412c10831c204c1823490831cf0c20c12c408304b0c42031c20c91060c630f2044442c31c52470861024830c114108a0c31460c15040ce0c118908c1c30c52851c81c80c44821860c66460c20c31031411412451c810308a0811431c91531490450460810870c51140ca0861034442c418504854610b10b1034410c21c3201 (raw 300 58031 0x924408d1412c41470c224418e0430860cc0c414a2043c30c20451c31502c904204210b10918e0481891c52460d01470c50450432c10831050c70c218f3030c40c20420c40c32c91020490c204824a1430cf0463830c304614424908424504e0451c204f18b3451031442070c31470c20451810c510204534b0c118908d0841431c50490c52830c23010840c81c82410860450431850c32830834c20c61c21841461840831c50c60452412451050460873812012431431081cf14a0c53013811880c44821021c61441820c40831cb1030811432851030cb2412032823421cb1c2 (raw 300 54829 0x70860c40c90c51870c210b0c13890491431c50451c31412c310320610b0421c918330314118b2432831470810c62c71820c42c114611404314409528240614318604510308408d24210e0c90c60450c31c518730308a2c12420c60482470c30831090873c224414108418218904614120408f0433811412451c234324228308424218d30228b0492c10860430c30831c23060c904638708310b0c624408a0c20c124308618438310504c18530414a18318608718c4491050c91021081c30833010c20c12030ca3020421c22410c60870812480c30482830cf0840cc2030c418f (raw 300 51551 0x714108c1871430430833420c304b1090891023011860816812430831810c61440813050450460c95032880460c51810831c618b0c40812091810c80c10c218f10804914c04330204b0480431822440870893030431411530c51c30cc0811881c81810c53420460c21841852431ce0431410874410cb0451c20481050c41440830480c324f1c308f0451c22851021090870c23030c92414831471820c13c30810ce2822863082461c30864060c51050c90481c32c318124210f1821811532c10870c63020421c614120328228b18108118b3030c10c20c11461830432040c2246 (raw 300 48371 0x141080d204308304b2411434871822440871411440812481871470c35450c32851060862411472452440c21c314f1c30c21930810831061432436430831841500cb04518904308f1030c914108628510c1410cb0c12451813c918e0430831c318510218d1440c80452470c20c72010c218a08a0831814820c11412c40c518624731208a3050c138324408310308118e2472072451030830c42c60452430491411852500c20c31030c52831851051c31470812c90450422820510460c50452431c618b1032031021831024830ca30318914114d0c810308c244186149181302189 (raw 250 45007 0x51c31830c204c0831030810831c210530c1810c62cf0432450c31020431441431080c70c230414118309204b0c40c51031851c50c91811823451c82442461832073051842c30457830421081c50cc0c624c04f0811831410870c804510b2830900c90810810846872c12ca1441410c21c20ca08304618318804614408304e1841460421ce1030810830467431c504339008f1030831860420c31c810f0811440c20cd0860452461890421841852821081840c81051870c210608a [])))))))
private def ps22x1x3 : List ℕ := (raw 300 87797 0x71430c31030872420c60452443d40490831c90c21831831c534320120f0450550ce1c314118918314618a0c20450c61871910c11850c40c21930c52413810c63c804510204824d0831092c32820c604318224304b1840c824f18c0450430c20d21c32c17441831415040ce0421c30c91440870843c20c40c32420421c62450421811441471491840c51c510b0432c60c418e0581822441471470863cc0c40c211b08114610518624130210b18a0860462013810cc14138108a0860c70831cb30a0870c314f1052410c32010c308130204c1430450432c40840c2241242108342 (raw 300 84401 0x204210504204b0c31c224634314420108a14354114310c1830831813841892435c41431c20430835441441412420c618108a14618408d24b1032072012450430c51c204f0810841430462037050461441830871410840c228318b0d01411461c33920c30460830c42c124504308a1440831c90d52c10813810890c30c604c1520c118534c2480c31cc1821031821082943421810c20451c504234638120d0c50431431030c31460ca50a0812060c610224118534620124c1821cb2851c60891841460cf1c23033c30c10cb4030830ca201144185043144212103081381386045 (raw 300 81001 0x308a0c62c30451810c21060871851c218d14708d0cf0892440c81051c510528b2880490c20c318114d0842490c90c20cc0ca44d1413861051810cb0462010c314720a0c24c31431085410c20c30c720708a14108424519204554408a30810b0c40810cb0c310e0452470c224414708610518708118608324f1930c61412451840840c204c18908108174610c1410830c60421c30c818109008c0c310504b2462833c23c30421c308720118504318614310b10618320324a2c904b04804b1c52854021050c12c31810c20421c63050462010831c31460481d11810c30c2285346 (raw 300 77591 0x40c21c30cf0831c204e0432c40892490460c22850c31c518118f4461030811412060451093030861c21021c20c328308425a04218409308d3081830461880430c21872041892031050c714604504230354c1050c30c11821c30ce0c11461832820c708118518c0c40c308c18a2073c90c234608304308138450114408a0c91410960c918308304b0c73c53011442090492c41430c70842420492490c23090480c324a20a0870c22891410c530114c0c33031813861c30c60cb1861120861c228518c0420c604204518d0c81021051034411883030450490840c80c10c30c21c2 (raw 300 74257 0x61411430461882851843c51c20c40c22893021840813033050420c10c30c23011460431440c52410c228c1460460cc0921c810b0c40810cb2881890462030c60c60431851081032041820c32861820ca0860450433cb0c10931410812c12010c52833021871824c53c30461820cf1c21094820ca0811850431460c61030cc08f2834850460c21030861031820c708a1820c90422412063c30c45046032091c60c908a1410c510f0862831830d10c324310518310504230310b0c11831460cc0c719208c0451050c715008414634908328228320304f1831410c51840810c518d (raw 300 70951 0x40c51841411460c618a38a1471441430421c30c60c614714720414d0810c21c20c61033c918318818604e0c71520420c418b2413c92ca2454c30813020c30450c714408c1c81cb0ca1470861812040c32420c72c30552011430420c414a20f10510504f0c34851080c118e0420c91831050426422823c40831813021090c20c414108150948f3c42070c63812c10863c60c108714124b1890452500c204314a1850c62860c20480480c70812010c80c40842c91060840cc2c30463c31460c12c30460cb1062c11432460431890c228b1063081c53c9043087141185183048181 (raw 250 67511 0x90d00890c11852410c51c938310804228510914114408318328204308a14d2450490c81c23421c51870c30871413c92c12010840c32010c61441821c20ca1460430c204504f2062890830421081c92c304b0c32411521020ca0860c708138c1020c63c940b1120c21811820ca1492440c23041470c210620120310818714f1c218418314118e0c618a1411470c33c210608114708d24614310218330910504608618304b0420462071412094020ca2c41411430421c33021020c6 [])))))))
private def ps22x1x4 : List ℕ := (raw 300 101293 0x20450451024840862430c72c10cc0c530a2c31d238310330318e04908108a2c41412421051c50c40c318818714904530c0c604b0ca2c10860434832c304e1890421c30811412011440c52460c70832463420c70c518108114c1054051050c124638f0490831c30842c43c914d0812c40840c234218a2431852410830463832832040c30832860c228320340524118830310644328b0481c30870cc3c21060c82851c20481811440cf1851c51050c108714115024210e28228308f1032c91811460c90db0c70830c730318518330624424204204b1050461470c20465c30c10c3 (raw 300 97841 0x12c30c30432070cf2011410860461470c510e0520c81c228c0c210224408708304c20708d2011500c20c60d21060810840c228614c1811850c60432420c30c43031463c71441831460490c210230a0841461062031c21022590c308310314d1430450450d31821052830c324504620118608d14328950610518124614114d08318408f0c10c830c2461840c210510308a14d08c0c119524308d0ce0c11440c31441412c108a08348708a2c31c314408108725110b1c530304504314d24524c2413140420c10c53431860c248114630108414304230109204b1cc2550c504c206 (raw 300 94379 0x51d704804b0c11411410c22850cf1030c23c40c30cb4810840c30871852820423c31c818f0420c43c511124610b2821c528308114708d0d21890840c20c13830cc10534330210c14a0811472010c30831093870c81c30830c40810860460c63810c61470960c504618f0860431460450450c41431c81031850451061491020423432c31c50c13831170c32430c40c52410c62451063c50450420c90422860831110c33061122010c20420ca0cc0810892832c45c904828b04c2c120c2880421050451c210908408714130810320a1410c23c12100c614c1062480460c218304e (raw 276 90997 0x42ca2040833031c62011821c50421894051cc19411118708904e18a0c505424718248304b0c714c5412014440c20421d41060cc2420c10c204204c1440c31470c824724c0830c408a1431811821c30c30872121c308708330408a1471911050c30c70871831491c51830430ce0423030421080ca0811411448031060871850460c524c0c11440c82821c30c60c20c10842c31020482470cb1c51c20c108714610810510c5031810c908108f04f0842461820421d22090461431890490c32c94c314904510320c1c30831c8303184 []))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor22 : Nat.count Nat.Prime 10263801990 = 466501109 := by
  have kh0x0 : parts 10263801989 2173 131072 supply22 ps22x0x0 = 55695699 := by decide +kernel
  have kh0x1 : parts 10263801989 2173 131072 supply22 ps22x0x1 = 42847960 := by decide +kernel
  have kh0x2 : parts 10263801989 2173 131072 supply22 ps22x0x2 = 76337925 := by decide +kernel
  have kh0x3 : parts 10263801989 2173 131072 supply22 ps22x0x3 = 61081866 := by decide +kernel
  have kh0x4 : parts 10263801989 2173 65536 supply22 ps22x0x4 = 29588400 := by decide +kernel
  have kh0x5 : parts 10263801989 2173 32768 supply22 ps22x0x5 = 20743271 := by decide +kernel
  have kh0x6 : parts 10263801989 2173 32768 supply22 ps22x0x6 = 13504537 := by decide +kernel
  have kh0x7 : parts 10263801989 2173 16384 supply22 ps22x0x7 = 931149 := by decide +kernel
  have kh0x8 : fastParts 10263801989 supply22 ps22x0x8 = 26357452 := by decide +kernel
  have kh0x9 : fastParts 10263801989 supply22 ps22x0x9 = 10772938 := by decide +kernel
  have kh0x10 : fastParts 10263801989 supply22 ps22x0x10 = 3761263 := by decide +kernel
  have kh0x11 : fastParts 10263801989 supply22 ps22x0x11 = 222708 := by decide +kernel
  have kh1x0 : summary 10263801989 1 131072 supply22 ps22x1x0 = 199694142 := by decide +kernel
  have kh1x1 : summary 10263801989 1 65536 supply22 ps22x1x1 = 58669868 := by decide +kernel
  have kh1x2 : summary 10263801989 1 65536 supply22 ps22x1x2 = 35298490 := by decide +kernel
  have kh1x3 : summary 10263801989 1 65536 supply22 ps22x1x3 = 25234682 := by decide +kernel
  have kh1x4 : summary 10263801989 1 65536 supply22 ps22x1x4 = 11779198 := by decide +kernel
  have base : Primes 0 2173 supply22 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g0x0 : Primes 31 41 ps22x0x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x0 : (∑ j ∈ band 31 41, (second 10263801989 2173) j) = 55695699 :=
    sPart base g0x0 (by decide) (by decide) (by decide) (by decide) kh0x0
  have g0x1 : Primes 41 47 ps22x0x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x1 : (∑ j ∈ band 41 47, (second 10263801989 2173) j) = 42847960 :=
    sPart base g0x1 (by decide) (by decide) (by decide) (by decide) kh0x1
  have mh0x1 : (∑ j ∈ band 31 47, (second 10263801989 2173) j) = 98543659 :=
    combine (second 10263801989 2173) (by decide) (by decide) h0x0 h0x1
  have g0x2 : Primes 47 73 ps22x0x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x2 : (∑ j ∈ band 47 73, (second 10263801989 2173) j) = 76337925 :=
    sPart base g0x2 (by decide) (by decide) (by decide) (by decide) kh0x2
  have mh0x2 : (∑ j ∈ band 31 73, (second 10263801989 2173) j) = 174881584 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x1 h0x2
  have g0x3 : Primes 73 127 ps22x0x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x3 : (∑ j ∈ band 73 127, (second 10263801989 2173) j) = 61081866 :=
    sPart base g0x3 (by decide) (by decide) (by decide) (by decide) kh0x3
  have mh0x3 : (∑ j ∈ band 31 127, (second 10263801989 2173) j) = 235963450 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x2 h0x3
  have g0x4 : Primes 127 179 ps22x0x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x4 : (∑ j ∈ band 127 179, (second 10263801989 2173) j) = 29588400 :=
    sPart base g0x4 (by decide) (by decide) (by decide) (by decide) kh0x4
  have mh0x4 : (∑ j ∈ band 31 179, (second 10263801989 2173) j) = 265551850 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x3 h0x4
  have g0x5 : Primes 179 241 ps22x0x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x5 : (∑ j ∈ band 179 241, (second 10263801989 2173) j) = 20743271 :=
    sPart base g0x5 (by decide) (by decide) (by decide) (by decide) kh0x5
  have mh0x5 : (∑ j ∈ band 31 241, (second 10263801989 2173) j) = 286295121 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x4 h0x5
  have g0x6 : Primes 241 313 ps22x0x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x6 : (∑ j ∈ band 241 313, (second 10263801989 2173) j) = 13504537 :=
    sPart base g0x6 (by decide) (by decide) (by decide) (by decide) kh0x6
  have mh0x6 : (∑ j ∈ band 31 313, (second 10263801989 2173) j) = 299799658 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x5 h0x6
  have g0x7 : Primes 313 318 ps22x0x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x7 : (∑ j ∈ band 313 318, (second 10263801989 2173) j) = 931149 :=
    sPart base g0x7 (by decide) (by decide) (by decide) (by decide) kh0x7
  have mh0x7 : (∑ j ∈ band 31 318, (second 10263801989 2173) j) = 300730807 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x6 h0x7
  have g0x8 : Primes 318 641 ps22x0x8 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x8 : (∑ j ∈ band 318 641, (second 10263801989 2173) j) = 26357452 :=
    qPart base g0x8 (by decide) (by decide) (by decide) (by decide) kh0x8
  have mh0x8 : (∑ j ∈ band 31 641, (second 10263801989 2173) j) = 327088259 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x7 h0x8
  have g0x9 : Primes 641 1051 ps22x0x9 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x9 : (∑ j ∈ band 641 1051, (second 10263801989 2173) j) = 10772938 :=
    qPart base g0x9 (by decide) (by decide) (by decide) (by decide) kh0x9
  have mh0x9 : (∑ j ∈ band 31 1051, (second 10263801989 2173) j) = 337861197 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x8 h0x9
  have g0x10 : Primes 1051 1693 ps22x0x10 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x10 : (∑ j ∈ band 1051 1693, (second 10263801989 2173) j) = 3761263 :=
    qPart base g0x10 (by decide) (by decide) (by decide) (by decide) kh0x10
  have mh0x10 : (∑ j ∈ band 31 1693, (second 10263801989 2173) j) = 341622460 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x9 h0x10
  have g0x11 : Primes 1693 2173 ps22x0x11 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x11 : (∑ j ∈ band 1693 2173, (second 10263801989 2173) j) = 222708 :=
    qPart base g0x11 (by decide) (by decide) (by decide) (by decide) kh0x11
  have mh0x11 : (∑ j ∈ band 31 2173, (second 10263801989 2173) j) = 341845168 :=
    combine (second 10263801989 2173) (by decide) (by decide) mh0x10 h0x11
  have g1x0 : Primes 2173 21143 ps22x1x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x0 : (∑ j ∈ band 2173 21143, (fun p => phi 2173 (10263801989/p)) j) = 199694142 :=
    sumPart base g1x0 (by decide) (by decide) (by decide) kh1x0
  have g1x1 : Primes 21143 42337 ps22x1x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x1 : (∑ j ∈ band 21143 42337, (fun p => phi 2173 (10263801989/p)) j) = 58669868 :=
    sumPart base g1x1 (by decide) (by decide) (by decide) kh1x1
  have mh1x1 : (∑ j ∈ band 2173 42337, (fun p => phi 2173 (10263801989/p)) j) = 258364010 :=
    combine (fun p => phi 2173 (10263801989/p)) (by decide) (by decide) h1x0 h1x1
  have g1x2 : Primes 42337 64783 ps22x1x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x2 : (∑ j ∈ band 42337 64783, (fun p => phi 2173 (10263801989/p)) j) = 35298490 :=
    sumPart base g1x2 (by decide) (by decide) (by decide) kh1x2
  have mh1x2 : (∑ j ∈ band 2173 64783, (fun p => phi 2173 (10263801989/p)) j) = 293662500 :=
    combine (fun p => phi 2173 (10263801989/p)) (by decide) (by decide) mh1x1 h1x2
  have g1x3 : Primes 64783 87797 ps22x1x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x3 : (∑ j ∈ band 64783 87797, (fun p => phi 2173 (10263801989/p)) j) = 25234682 :=
    sumPart base g1x3 (by decide) (by decide) (by decide) kh1x3
  have mh1x3 : (∑ j ∈ band 2173 87797, (fun p => phi 2173 (10263801989/p)) j) = 318897182 :=
    combine (fun p => phi 2173 (10263801989/p)) (by decide) (by decide) mh1x2 h1x3
  have g1x4 : Primes 87797 101310 ps22x1x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x4 : (∑ j ∈ band 87797 101310, (fun p => phi 2173 (10263801989/p)) j) = 11779198 :=
    sumPart base g1x4 (by decide) (by decide) (by decide) kh1x4
  have mh1x4 : (∑ j ∈ band 2173 101310, (fun p => phi 2173 (10263801989/p)) j) = 330676380 :=
    combine (fun p => phi 2173 (10263801989/p)) (by decide) (by decide) mh1x3 h1x4
  have term : first 10263801989 (below supply22 31 2173) = 1157471599 := by decide +kernel
  have v : phi 2173 10263801989 = 753217788 :=
    full_phi base le_rfl (by decide) term (show short31 10263801989 = 1568844219 by decide +kernel) mh0x11 (by decide)
  exact integral (x:=10263801989) (z:=101310) (a:=326) (u:=9376) (r:=466501109)
    (by decide) (by decide) (by decide) (by decide) (by decide) base v
    (by decide +kernel) (by decide +kernel) (by decide) mh1x4 (by decide)

private def supply23 : List ℕ := (raw 300 3023 0x40871460450420451c20421c20422821051020c31c20c31031820c11410c50450432420420c31030cb0451050c31060830c10c61490420c10c20421810d10c31091470810831020431850420420c61841830831021021c20c108304314a0c204c0811460451030c32430811851842070c20420451830c904804b0c40c204210314114714318108114604804308114424c0831080421080421030c21812c30430831c30810c20c60c31c20c610308d2451020c10cb1812040861c50421030c20420c40810c50451021c51810c20481c20c40c22441430c41461c20c304e045102 (raw 133 757 0x410810810830430810830c10c20430831020420421c20c11410c30830c11410811860810830450c30c10c20451c20421c31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c30811850420c30460831051051030c2103 [2]))
private def ps23x0x0 : List ℕ := (raw 1 37 0x0 [])
private def ps23x0x1 : List ℕ := (raw 1 41 0x0 [])
private def ps23x0x2 : List ℕ := (raw 1 43 0x0 [])
private def ps23x0x3 : List ℕ := (raw 3 59 0xc3 [])
private def ps23x0x4 : List ℕ := (raw 3 71 0xc2 [])
private def ps23x0x5 : List ℕ := (raw 5 97 0xc20c4 [])
private def ps23x0x6 : List ℕ := (raw 5 113 0x42042 [])
private def ps23x0x7 : List ℕ := (raw 5 149 0x83045 [])
private def ps23x0x8 : List ℕ := (raw 6 179 0x30c20c3 [])
private def ps23x0x9 : List ℕ := (raw 6 211 0x5042046 [])
private def ps23x0x10 : List ℕ := (raw 6 241 0x20420c1 [])
private def ps23x0x11 : List ℕ := (raw 6 277 0x30c3043 [])
private def ps23x0x12 : List ℕ := (raw 7 317 0x451c2042 [])
private def ps23x0x13 : List ℕ := (raw 7 367 0xc50420c4 [])
private def ps23x0x14 : List ℕ := (raw 6 401 0x3083102 [])
private def ps23x0x15 : List ℕ := (raw 36 631 0x50450430831020421840840831812431430c10c50c30430c2046 [])
private def ps23x0x16 : List ℕ := (raw 40 907 0x10830c11820c41441440c30840c21021c518114108114708108708108a [])
private def ps23x0x17 : List ℕ := (raw 46 1229 0x41440830c70830c40c60830450431411410c90810830c40c32c11441430c41820c3 [])
private def ps23x0x18 : List ℕ := (raw 55 1619 0xc61490420c10c20421810d10c31091470810831020431850420420c61841830831021021c20c1083 [])
private def ps23x0x19 : List ℕ := (raw 73 2207 0xc52830813020451811440c30c90c20461461081c30810811460c32412012c31030810840c50451c50c60420451812010c2045109302 [])
private def ps23x0x20 : List ℕ := (raw 105 3023 0x1080421080421030c21812c30430831c30810c20c60c31c20c610308d2451020c10cb1812040861c50421030c20420c40810c50451021c51810c20481c20c40c22441430c41461c20c304e045102 [])
private def ps23x1x0 : List ℕ := (raw 300 22153 0x32061051d40c10c21870810810840c50c30430c31833050450c60c31c30da2831411441461810c21c81060cb0451032c12c31051860450c60421c50432421842460c30830c708118608324918120610914d0831030c20452820c408a14144108c0461850c118f0c620604b2461c50461820420c604824150420310504224414418224124504204210e0432c60c72420c40c31440812450ca2c40cf0810890cf0421030831874470c20430870810ce0420c414114114108f0461852461c50460c50c71821c22411440841462491032481c30c51c20c11860830c60480460c21c3 (raw 300 19259 0x30490870ce2470c51810c63c30830c70813020c33452431030cf0861812010c218904308d18318230c1830463840831812430830ca2010c32450c10840c33080c41431cb1080c118204b1094410c90830c41442430810842011860c90830c30431852862420c120114708f04518130320414118b0c120a1411862451830450431490460c20c130e0420450481842c10c20450ca1851060c30c22410862411830812061870842421870c30840c228614708120118f08330a3051061460c61831081c308348a14f1810813861c32c40890c72420c10d1241203241302043183185 (raw 300 16217 0xe1c80460c22850c30c41461c51c81c51c320310320a1410c20421811410cb0c108910510b0452470810890420c41413c23c11412422431c50422920c20c708a1472c304f1852410870cb2411830840840c50462451c81c20c30430813813830420c70861c81c20c40c20c30c40840872040c21842011440833431440831873c21cb1060831050c71430451861c30c91431090830431411440c31412450460831051871821050c32821c81c51051812431851810811830840960810811460c31c20c30c40d22420c11830c30872c604914334c0810810870830c420605508108c (raw 300 13337 0x62013842c40830c70841830c22822411830831c91441500c50c30432030460ce0451080c40c530a1411411820ca08118914114108a20d0840c21831061830842c12071431861c308a0860c10c32042c13840c228218c2821050480461910420c60c31030810cc08a1430c70830c11831411432823420432c13020c10833031020510c42060450450c408418b0c708d0811851021060870c80c40830c40c51810c32040c31850432420c30c62440c51090870c91441460431864820c40830422460c40c308904204c0830c73c30831832821021030c23c114610510c0c6087083 (raw 300 10499 0xf08c0c31861c30810890c61030860463c80432c70c51830421050c33070c21062450450420ca0c21c20421c318c14310504f0830460870d11840c50422851080451c20460c80c40840831030c60c20c310908a0860450c11460422833c30841460c13810c20481810c510c1832430870c21840c608318318120a0811491021c20432c31c30c50c11410812c10830c60c71460c40921c60c20c118318804510b0460c20c90460c21840c60831830461821c32030451090d104e04b0c11460430842c30451020c40862462820c31020481811441410831c62c438108a081087146 (raw 300 7757 0xe0c708414418908108c1830480c31c51c23c30c31030811830810cb0c10890421810c23430c21054080430810811470c21050ca0810cf0841430c40c60830430830450480ca0861ce0ca0891030831c30c50451841411441853010840c21091430c10c51811430c31031430430c31443032c12421053c42420450c10c22441892030460c504504314708c0480450452820421080c30462040833c11410c20c31030860c41821c614c0c60c12c42450c70810c51030833c71411850480493090c82430490830451050c31020c11411820c30460872420ca0840c21021c3087182 (raw 250 5113 0x21060c60832850483420460c218310210b0420463810c30c20c118218114120120328810204204b1060c50420c10c50461411470c20c40c32060421c30841440c32c30451c20c90451c20451c21090830420c118228b1810830c10cb0432031810c62010831c20493050c11411411430450450c43c50451031490c61812430830c90451c308108c0460c81030c92010830430c50c618904308910c0810830460873c50c61c31460420c40c50421c30c20c11412061090831810c3 [])))))))
private def ps23x1x1 : List ℕ := (raw 300 43499 0xd4820423461820c31061411882431031891416c20453c61021081c60c20c60c10871821c33030c51862890c32040832824021c50431880420c60451030811470c31894441433030451813c51c61880c30490833c70830c10c20c70c210518340510b0450cc1023c30462040c20c42070c30811460481c204228914114318f1091850430c21860421893011431081031851c31830c204c0831030810831c210530c1810c62cf0432450c31020431441431080c70c230414118309204b0c40c51031851c50c91811823451c82442461832073051842c30457830421081c50cc0c6 (raw 300 40357 0x82861441412032852823c108420124204314918724320a0c21030831841411830810c50481871431033810c93d10481812480c41441441560c308a0810873840c81cf0cf0871430c408918304b1840c608708304224a0c84c80420c15151c20c13050c12451812010c80c40811431050492041891831850c32461c204528318320d0890424051030830c70c90812451051050420c11551060832412040811471852821054c20c114a1460c63460843840843031440c818414610b0c11410c50c31030873842091020ca0890c130c0c31860812c114310608a2430863030db103 (raw 300 37117 0xa0cf2c60432427c20460c504618e0421cb0c10c31470811431051c50c118b2441491811821811410c90c34430460832490480c310314910510504224d18b04204b0c31c80ca1460495423010c51810c51020c618408318f2833031460452830c21871491840c608714118f2011830810833422410831db0da0480c318d0810cb0c11860c524118614918310314310204228c0c31471412c31c53422441861460c42031030cb0452850d62431410831c23420461440841821842c40c52430c40c60842451831810c20481861c51c31460460c20c118234324314304914408d14a (raw 300 33937 0x210b0c33c31c31860c50453c12040810c90810c23421031410831020cf1810c308a2c40810a410210b0421c50422831490ca20310308a18b04204614904b0c93c11471442190c51051832412c30420c40c314904b0481c50c11852821c30920420c60421c60c20c10c22850450c604c1860c308c0423010c20c42030451870d10c70c204f2c408310204e04308d24b0432030481811820c31c50c41822411442030cf04524114408418c5011850c60460810832471830873c21051031491021c80c40830450460810831020d03051091410c50422431812012c30c4242246103 (raw 300 30931 0x20c40c228240510804b0420c40c81c224408a0c618314114118e1890491441580420c414114f0520c50c12420c42072031c22820c11460431830c21810c21831020432450c41832c10c62421c308a0c810210b1060c320624f1020420cd08730b0c10c50c70c31850c11851842491431080c310828204504518310314a1493420cf04210318624210b0c11910c918304e1c81c21c60830c14820ca18c0cb0482461890430c30831c204b1060c50c41891831412c70c30890ca2c118c0892412c10861061470812484c30c31850c61030831cf0c510b0c418504504314114624a (raw 300 27793 0x63081c21c60c518a0c210918914108a1470830453090422881c51c30832831430460cf1440c20c45010811890831050c92411881030830c168708a2010831810c61830871430c71472040c60842c30492c30490c81c50c60430842462010870841863c81020432c61050c30c70c91460450423421840891051c80c31050c40c614a1440863490862433c31032c60420c30450420c30432c90c91841831460480450452432820432c30c90c71880430c21c60812484860c738118318308120f10c0cf1412420c610b0432c90450453c13831c80ca2010c24020420c11820c3181 (raw 250 24691 0x11890922461810810841824832411850c63040c320604914a1410c90815030480421091460c114408318114910308a0834830450cc0c720324114a1440c20c11411820421050c62471881032040810c93091460421c50c30c91813891c81873062c30451020421c60c20c708108f0c10c504f2c10831030c81860c40813060831030c504318e1c30861031820c70c61430c40c30810841821c914120328314408f48610b1810c62030c12423421091441431c228b24610e1830c4 [])))))))
private def ps23x1x2 : List ℕ := (raw 300 65927 0x71430c70cc0872c41851062452443051023032430453c11410815013840c32431470893c90463c33c22460421c314310314604318504908a0831c30cb0c31092450450430831890451022410c30c51050c91841830831c80460834c30c828e2850c31c23421c52473810872013831034440890481035042423c31813c31475071411851021030ce0421872043c82411490d00890c11852410c51c938310804228510914114408318328204308a14d2450490c81c23421c51870c30871413c92c12010840c32010c61441821c20ca1460430c204504f2062890830421081c92c3 (raw 300 62597 0x50450460c228511a1050c11441430c41412c10831c204c1823490831cf0c20c12c408304b0c42031c20c91060c630f2044442c31c52470861024830c114108a0c31460c15040ce0c118908c1c30c52851c81c80c44821860c66460c20c31031411412451c810308a0811431c91531490450460810870c51140ca0861034442c418504854610b10b1034410c21c32012c310c2c30460831c210c0830c12ca0c21c20c31031431032070c32c33100c90c91443c90c81831810c21840cb1030871492850430813890450c30c750c04210608a0902480d21030831c20cd0c51c9143 (raw 300 59183 0xf0463830c304614424908424504e0451c204f18b3451031442070c31470c20451810c510204534b0c118908d0841431c50490c52830c23010840c81c82410860450431850c32830834c20c61c21841461840831c50c60452412451050460873812012431431081cf14a0c53013811880c44821021c61441820c40831cb1030811432851030cb2412032823421cb1c21831020c33450492420480490831020c60430ce4c21083420451811440c51811413023cd0c32430cb04524d0891030c62031080c420155d1020c10842032821860c60450432c11431031470c3089105108 (raw 300 56003 0x518730308a2c12420c60482470c30831090873c224414108418218904614120408f0433811412451c234324228308424218d30228b0492c10860430c30831c23060c904638708310b0c624408a0c20c124308618438310504c18530414a18318608718c4491050c91021081c30833010c20c12030ca3020421c22410c60870812480c30482830cf0840cc2030c418f08924408d1412c41470c224418e0430860cc0c414a2043c30c20451c31502c904204210b10918e0481891c52460d01470c50450432c10831050c70c218f3030c40c20420c40c32c91020490c204824a143 (raw 300 52733 0x93030431411530c51c30cc0811881c81810c53420460c21841852431ce0431410874410cb0451c20481050c41440830480c324f1c308f0451c22851021090870c23030c92414831471820c13c30810ce2822863082461c30864060c51050c90481c32c318124210f1821811532c10870c63020421c614120328228b18108118b3030c10c20c11461830432040c22461870860c40c90c51870c210b0c13890491431c50451c31412c310320610b0421c918330314118b2432831470810c62c71820c42c114611404314409528240614318604510308408d24210e0c90c60450c3 (raw 300 49477 0x10cb0c12451813c918e0430831c318510218d1440c80452470c20c72010c218a08a0831814820c11412c40c518624731208a3050c138324408310308118e2472072451030830c42c60452430491411852500c20c31030c52831851051c31470812c90450422820510460c50452431c618b1032031021831024830ca30318914114d0c810308c24418614918130218918714108c1871430430833420c304b1090891023011860816812430831810c61440813050450460c95032880460c51810831c618b0c40812091810c80c10c218f10804914c04330204b048043182244087 (raw 250 46261 0xc04f0811831410870c804510b2830900c90810810846872c12ca1441410c21c20ca08304618318804614408304e1841460421ce1030810830467431c504339008f1030831860420c31c810f0811440c20cd0860452461890421841852821081840c81051870c210608a0d41080d204308304b2411434871822440871411440812481871470c35450c32851060862411472452440c21c314f1c30c21930810831061432436430831841500cb04518904308f1030c914108628510c [])))))))
private def ps23x1x3 : List ℕ := (raw 300 89119 0x224304b1840c824f18c0450430c20d21c32c17441831415040ce0421c30c91440870843c20c40c32420421c62450421811441471491840c51c510b0432c60c418e0581822441471470863cc0c40c211b08114610518624130210b18a0860462013810cc14138108a0860c70831cb30a0870c314f1052410c32010c308130204c1430450432c40840c22412421083420c42ca2040833031c62011821c50421894051cc19411118708904e18a0c505424718248304b0c714c5412014440c20421d41060cc2420c10c204204c1440c31470c824724c0830c408a1431811821c30c3 (raw 300 85627 0x30871410840c228318b0d01411461c33920c30460830c42c124504308a1440831c90d52c10813810890c30c604c1520c118534c2480c31cc1821031821082943421810c20451c504234638120d0c50431431030c31460ca50a0812060c610224118534620124c1821cb2851c60891841460cf1c23033c30c10cb4030830ca2011441850431442121030813813860450c71430c31030872420c60452443d40490831c90c21831831c534320120f0450550ce1c314118918314618a0c20450c61871910c11850c40c21930c52413810c63c804510204824d0831092c32820c6043 (raw 300 82171 0xa14108424519204554408a30810b0c40810cb0c310e0452470c224414708610518708118608324f1930c61412451840840c204c18908108174610c1410830c60421c30c818109008c0c310504b2462833c23c30421c308720118504318614310b10618320324a2c904b04804b1c52854021050c12c31810c20421c63050462010831c31460481d11810c30c228534618204210504204b0c31c224634314420108a14354114310c1830831813841892435c41431c20430835441441412420c618108a14618408d24b1032072012450430c51c204f081084143046203705046144 (raw 300 78853 0xc1050c30c11821c30ce0c11461832820c708118518c0c40c308c18a2073c90c234608304308138450114408a0c91410960c918308304b0c73c53011442090492c41430c70842420492490c23090480c324a20a0870c22891410c530114c0c33031813861c30c60cb1861120861c228518c0420c604204518d0c81021051034411883030450490840c80c10c30c21c228308a0c62c30451810c21060871851c218d14708d0cf0892440c81051c510528b2880490c20c318114d0842490c90c20cc0ca44d1413861051810cb0462010c314720a0c24c31431085410c20c30c7207 (raw 300 75437 0x60450433cb0c10931410812c12010c52833021871824c53c30461820cf1c21094820ca0811850431460c61030cc08f2834850460c21030861031820c708a1820c90422412063c30c45046032091c60c908a1410c510f0862831830d10c324310518310504230310b0c11831460cc0c719208c0451050c715008414634908328228320304f1831410c51840810c518d2c40c21c30cf0831c204e0432c40892490460c22850c31c518118f4461030811412060451093030861c21021c20c328308425a04218409308d3081830461880430c21872041892031050c7146045042303 (raw 300 72073 0x20c72c30552011430420c414a20f10510504f0c34851080c118e0420c91831050426422823c40831813021090c20c414108150948f3c42070c63812c10863c60c108714124b1890452500c204314a1850c62860c20480480c70812010c80c40842c91060840cc2c30463c31460c12c30460cb1062c11432460431890c228b1063081c53c90430871411851830481810c61411430461882851843c51c20c40c22893021840813033050420c10c30c23011460431440c52410c228c1460460cc0921c810b0c40810cb2881890462030c60c60431851081032041820c32861820ca (raw 250 68749 0xb0c32411521020ca0860c708138c1020c63c940b1120c21811820ca1492440c23041470c210620120310818714f1c218418314118e0c618a1411470c33c210608114708d24614310218330910504608618304b0420462071412094020ca2c41411430421c33021020c61840c51841411460c618a38a1471441430421c30c60c614714720414d0810c21c20c61033c918318818604e0c71520420c418b2413c92ca2454c30813020c30450c714408c1c81cb0ca1470861812040c3 [])))))))
private def ps23x1x4 : List ℕ := (raw 300 112787 0x93071890c51053430861020cd14414120114d1412420ca1820c41850492c115608a1530871850450420451c51030c50c90c934f0c81840831d21502d31821c510210528504829e18308924118504c0c51c30810840c50c31c318308f3c90490890cf0c304e1c80491440810830c40891065011830931831410c80d308a0c504c14304f2031c20cd48908408c2820421861834c21831861c218310f3050492030c11442c30421c50c304b2833c20c708a2c63c30491431051051c52491031470830421091410c33020c11460510cd3cb2834881810830c60492c70cc099201188 (raw 300 109201 0x32450c16064441881032071470830c72031816c80c60434490c12430813091820460c30860452440c20c90c70c50c41414473c308160e0431461020431860c22431840810cb0421cb3c30430833421c81840812073862821810c61412421d11870842481090833c72040832a01021c34416c92420c62833080c31c204b0c71821d21410871431080ca08714a1491020451c22891490490842c91020451030c51c81080421150862412c61092420510421c60841821c85830c338f0491861442c10c22434831020420c71430c70811410c228518c18714c0c41460c10c6141381 (raw 300 105701 0x50c10871821050434430481842c43c504c08714a20108a1431021023031c24020c70c204b7810cc0872462460c23c12012c72090d20c90451020433093c30d11c36812061c810f0810c51813831c63892821030c20c42c33040c618318229724714130204c2c71434060811411410830c61870c33812430c23011860c230c0430930c518118228b1811432551810c62c71430c11491c23481842420451030830c31c80460c518130224124518a0c81c30c620628210344d14f0cc0cd1880451811431150840c22410c30c51020cf1893040831050421080d30c30cf0870c5105 (raw 300 102161 0xe1890421c30811412011440c52460c70832463420c70c518108114c1054051050c124638f0490831c30842c43c914d0812c40840c234218a2431852410830463832832040c30832860c228320340524118830310644328b0481c30870cc3c21060c82851c20481811440cf1851c51050c108714115024210e28228308f1032c91811460c90db0c70830c730318518330624424204204b1050461470c20465c30c10c33c51031821c32061052891430c60451c204230610908420718524610908708304b24414d08130308318d0841490c71460460c210620114304b0421c9146 (raw 300 98807 0x30c43031463c71441831460490c210230a0841461062031c21022590c308310314d1430450450d31821052830c324504620118608d14328950610518124614114d08318408f0c10c830c2461840c210510308a14d08c0c119524308d0ce0c11440c31441412c108a08348708a2c31c314408108725110b1c530304504314d24524c2413140420c10c53431860c248114630108414304230109204b1cc2550c504c2060420450451024840862430c72c10cc0c530a2c31d238310330318e04908108a2c41412421051c50c40c318818714904530c0c604b0ca2c10860434832c3 (raw 300 95261 0x13830cc10534330210c14a0811472010c30831093870c81c30830c40810860460c63810c61470960c504618f0860431460450450c41431c81031850451061491020423432c31c50c13831170c32430c40c52410c62451063c50450420c90422860831110c33061122010c20420ca0cc0810892832c45c904828b04c2c120c2880421050451c210908408714130810320a1410c23c12100c614c1062480460c218304e2412c30c30432070cf2011410860461470c510e0520c81c228c0c210224408708304c20708d2011500c20c60d21060810840c228614c1811850c6043242 (raw 250 91961 0x72121c308708330408a1471911050c30c70871831491c51830430ce0423030421080ca0811411448031060871850460c524c0c11440c82821c30c60c20c10842c31020482470cb1c51c20c108714610810510c5031810c908108f04f0842461820421d22090461431890490c32c94c314904510320c1c30831c83031841851d704804b0c11411410c22850cf1030c23c40c30cb4810840c30871852820423c31c818f0420c43c511124610b2821c528308114708d0d21890840c2 [])))))))
private def ps23x1x5 : List ℕ := (raw 300 136711 0x414304228804314604e1021872c408f18328b0481861d10481060890c60430c548628504918528254f1c21811834431030c908304248c1050c72030c42070c32420510c30460c20c138120a0ce2470838830810863cf10204810c14630624f0460c50c72c40813024c51050451c314918624628b1060860452881c30812491490421cb0460c90812060420452472cd1851020c10c30831c504614d0890430861cc0c63c61443830c60481140511c314714130318b0cc1c60871431c51c608d0c51030831051831c20421c21090c51050491440840c20c61ce0421ce043441201 (raw 300 133241 0x13921870861030cc1531910c42012480c40902432040c60831062c328c18804518918304318c08f0c31c20452850462041461030cc0831080cd14f0450430830433030c33d41c22820c61812076cf1821032c118924210f1412070cb40510524120d0831030920c415024308304e0451020c630928528314604f2070c20491831460c10875011463c10c52430c10c615024e0451900c23070c608d3c21031432821872012070c218a0c62013cb1061820421035490840840c51c31851020c11891410c205b2090c108c0c924904210308930a0c62421c50c310240218708718e (raw 300 129631 0xb3461820421081d20830c70841533061470861030810c93030902450491463c41850c70c210308a5421860c16c52831832d50421ce04b2850c90cd24504b0c11850c604308a14628534228c0ce0c31cb1843c210308304e0c31030c50451830431430c42093450490c31440c248414a2c324c1870d71810ce0c31c81811442012481c22850c604308d1820c60490c61830c20c328504e04638408910e0420c40c530f0460d70c604228218330a2011441411410831051871862c31080c10d52430861810d11c20c108a3831c92c120a08310210b0c11441410831ce0c10872c1 (raw 300 126143 0x114f1092c11442063c40c31460c12423c414708310f0c51c91490c42c40c834b18310614a14a2421894020490831840c31442c604308714a0813811442460c810314c0c610204228f0861c210228530c1841462830831022972853011431032450450c724804e1c30810ce0420c11827810871860c608a2060490c531014d0831c30870891c31410c20450ca08c0d61411503810c218718c14f1030c20461444470831811462442460842451c918218420318624d1412461940ca0831811441470831c20c70c314c18118511530504b0c10842424c50430840c20ca18914a086 (raw 300 122611 0x20cc3010811854c234e0452551c52880430c32ca0c50ca0811831411412c71461811471821c21050491853c10cc1441411490cc0c12450460c32520c21c60c51c51cf0c50ca1892c61030861c254f10e1830c31052860890c71431812421080451c21900c30c21c21840c614414114408108f2820c30c124b0421d52060c60451143c40861090840c314304314114c2490430c82431032042030c60c118804614108c3451c50d23016c51c80ca1850c604608d0871430420c11412062491c80490ce04204518a1820c328b0422883010830550c22431840810c90cc089241141 (raw 300 119227 0x30c10c20451c21840c60830460810841413813c80432c91c35450430c91491051811530871820c74861441850cc1870c21c518420c0420453c75c90c90c12461850d50430c81032091cb10608108a0c518408c0c70811493c41440cf08c0450c72011441463461412c414120c1c20c36c10840c61412c40d404c2060432c10c60c22830c50c414604b0c114d0810c518328b1c204505508310308a1912880c124b0433810831c22972440871850460cc08310b4870cb1831c80463840840c22442c40833c60491862462430810831c24836c30c41461c20450432c13870c2112 (raw 250 115751 0x43062093040830431862062470c20421811462410c22430c41820420c10c204218a0870d711404620108414144a2072c408630124530f04c14d4410842450480421c61490d81020c61871430c70c61891413030830cc3c70833420421c210f1440891841473833c64080c31036c324320304608c0431411441412cf0c40840842011490c718c0c618e34330218305208318a24308324114a24518718528b0431410c20c324148b10f14138714c0c4149102045243283207443105 [])))))))
private def ps23x1x6 : List ℕ := (raw 300 161167 0xa20114460504524115518310b04b0c71440c23451840833012541020c418930348818124e18424204524430534614304210b1c61470d42461051c60831050c70c21871434902011411431c65031c21ce1c21c92c62820d21c32480d30830451810c51c20db0c910914118e1c21c50ca0c30891022490461430493830c14820451c20c720130308310204318b0c708604e18a0d404b10518120c0c10c204c3090831c90c51c615c0833071431c50c31c918e04811118d08418804314114118318314604620604230424308618a20108a08d4411881842031030c62033c7084144 (raw 300 157519 0x24c308d2070830c304314720d0812c138120708a1411861441831890872c40c828e0c42ca3810c504b0c12cc0461443020c70c824114420910b0420c73c30834c518310528b18109024810308a1410c518a24b1021c50d30c204218714a14418e1062012461411831460cd0831090831050421050cd0831c210618804504c0813ab0842c904524a1440841837850461820454c61490c41580483ca0812452531821090841491830421060861032102012431445c604638130210e0c324604308a2c324310b1c21090830450460830c60420461821c32c118f24804230a0c3303 (raw 300 153947 0x31c21113031c31491061820490834054c51cb3011460cf0c72c60430840c614f0431850480421cb04344f2860830c124618c0810832831474410872c11433430892830c81050c40c60841832430812c30c42031030c51c60920460861c230304b1870810ce04e0511c504504b1c20452463120c40c50c610524a0c21da1c21021c50420c60480542460433023c12430c50481c54830cc1c50c42450460810840cb24114f0430c32c40847440810862432821d47061410c20cd0c90c50c610e0460c50c31062461411410c23033490862445062470c20c40db30f0c504b048183 (raw 300 150401 0x418c0c204b24120d1431053c118620918114304c14a0c20c61061430cc1c308414f0433032073030831c63030862471412070c91822440831030c620d0c225324638a2045011431902040810872c30432c70cf2c13842c31c31821091491811891821c318c0cf2430cc0812c124504228824114c18c0c10c324b10308120408f0c71430ca0811441460450433050c11851c83450431891461c51052830860c60c108924f0430c804504510504830a08178b04218124510228630504b0c32831411491c804b1053c61031430c10c530a24c0830c10c20481141812c31cf081089 (raw 300 146921 0x24c230f1c60cc2431430c60430831051c80422881062c12041461841474860c50c40c20540c13930c90c224724330504f48b0420423ca2430c31891440862443c23010871861490481ce04b0c40c308924f1023c41460c70c314318d1851120811491c52830c53011850c32832c91860d32070c34431080c709518a1442431441440840c51c50421c60813861813c20c92410c80c604f0811832c41820d02490ce0481c20490890450452430421c80c930a1890c31442453090c11440cc1851810c91431c63920c10c608a24b0c42c42c40812493032453031870830c4441302 (raw 300 143281 0x41440c33871890cc1461050c724230118308415608605418a2040831c31470c51870c620a0860c618928308304228308a0960c32010cf0c510314114a0870810ce1811490460c920708304c0812c10862854c30d124a0c30cb0c714d0890491460451080c310324308444318d0c534224a2011412451921c60c20c41821c20c11441411463c30422851090890451121470c224114a2061841440833c11863830451c30890c310344d2c43c61851890c328840e1030830c40c80450c115320c0462cc04620114634234204c0c24051c30830467853c7081302249295083102049 (raw 250 139709 0x30c604811104e1050490831170c11850c40810cf60504e0461820cc0c40c21052862c33092411830831c20c31cc0c20cc0c420624f0c70c23450c70d41031470ce0c718c0892410920480c40c53450c44460c60c12c30cd0870c80450c63c10c24032c408718b04818108a0c804510c0870cf1820c10c20c62461020c724258210c3c204b1062c31c30832431cb10558644618918115210518150d0c90c204308a0c22430490c21870c52413020c414d14c2410c61444412480c3 [])))))))
private def ps23x1x7 : List ℕ := (raw 300 166783 0x34415c41412422411460c618a0c56011831471823450c10c848408108f3490c33861030c20c91832500841891442c42c30c30451891095c30430810871881831c908a08f04c1441442c10c504818610518a20310314d0c50460812c334525318318908108d1470c90cb1cc0892861430551895453060520830452820c73ce1842c42421d40c90421c60c91821035030c40c31501820c41410c52411850d21c338108108304e3ca18318230a0c21cf1431cb3c40c218a2496020c61c324624518720408120f0430cf0c20c418e1c86ca0c234204308310218714114714a201501 (raw 151 163019 0x28608d0872c31c50c12c714a0950c11500870c21890430891062060493111811411441410c230c10f08304f1413051810c32040834832862453211842c30c31050426483c12c32860c82832430813020c72041460c610b0c31060c21c210504e1023c10c51030cb1060c52853012040c8 []))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor23 : Nat.count Nat.Prime 27819196746 = 1209471696 := by
  have kh0x0 : parts 27819196745 3030 262144 supply23 ps23x0x0 = 86497124 := by decide +kernel
  have kh0x1 : parts 27819196745 3030 262144 supply23 ps23x0x1 = 73489813 := by decide +kernel
  have kh0x2 : parts 27819196745 3030 262144 supply23 ps23x0x2 = 66183979 := by decide +kernel
  have kh0x3 : parts 27819196745 3030 262144 supply23 ps23x0x3 = 147393711 := by decide +kernel
  have kh0x4 : parts 27819196745 3030 262144 supply23 ps23x0x4 = 102931830 := by decide +kernel
  have kh0x5 : parts 27819196745 3030 262144 supply23 ps23x0x5 = 118050026 := by decide +kernel
  have kh0x6 : parts 27819196745 3030 131072 supply23 ps23x0x6 = 79168739 := by decide +kernel
  have kh0x7 : parts 27819196745 3030 131072 supply23 ps23x0x7 = 54073102 := by decide +kernel
  have kh0x8 : parts 27819196745 3030 131072 supply23 ps23x0x8 = 47321226 := by decide +kernel
  have kh0x9 : parts 27819196745 3030 65536 supply23 ps23x0x9 = 35337423 := by decide +kernel
  have kh0x10 : parts 27819196745 3030 65536 supply23 ps23x0x10 = 26835418 := by decide +kernel
  have kh0x11 : parts 27819196745 3030 65536 supply23 ps23x0x11 = 21666809 := by decide +kernel
  have kh0x12 : parts 27819196745 3030 32768 supply23 ps23x0x12 = 20711700 := by decide +kernel
  have kh0x13 : parts 27819196745 3030 32768 supply23 ps23x0x13 = 16771132 := by decide +kernel
  have kh0x14 : parts 27819196745 3030 32768 supply23 ps23x0x14 = 12340772 := by decide +kernel
  have kh0x15 : fastParts 27819196745 supply23 ps23x0x15 = 49294635 := by decide +kernel
  have kh0x16 : fastParts 27819196745 supply23 ps23x0x16 = 28656543 := by decide +kernel
  have kh0x17 : fastParts 27819196745 supply23 ps23x0x17 = 17550907 := by decide +kernel
  have kh0x18 : fastParts 27819196745 supply23 ps23x0x18 = 10412321 := by decide +kernel
  have kh0x19 : fastParts 27819196745 supply23 ps23x0x19 = 5292024 := by decide +kernel
  have kh0x20 : fastParts 27819196745 supply23 ps23x0x20 = 1122734 := by decide +kernel
  have kh1x0 : summary 27819196745 1 131072 supply23 ps23x1x0 = 437364650 := by decide +kernel
  have kh1x1 : summary 27819196745 1 65536 supply23 ps23x1x1 = 142257986 := by decide +kernel
  have kh1x2 : summary 27819196745 1 65536 supply23 ps23x1x2 = 86732671 := by decide +kernel
  have kh1x3 : summary 27819196745 1 65536 supply23 ps23x1x3 = 62410789 := by decide +kernel
  have kh1x4 : summary 27819196745 1 65536 supply23 ps23x1x4 = 48729023 := by decide +kernel
  have kh1x5 : summary 27819196745 1 65536 supply23 ps23x1x5 = 39927017 := by decide +kernel
  have kh1x6 : summary 27819196745 1 65536 supply23 ps23x1x6 = 33815264 := by decide +kernel
  have kh1x7 : summary 27819196745 1 65536 supply23 ps23x1x7 = 6783363 := by decide +kernel
  have base : Primes 0 3030 supply23 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g0x0 : Primes 31 37 ps23x0x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x0 : (∑ j ∈ band 31 37, (second 27819196745 3030) j) = 86497124 :=
    sPart base g0x0 (by decide) (by decide) (by decide) (by decide) kh0x0
  have g0x1 : Primes 37 41 ps23x0x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x1 : (∑ j ∈ band 37 41, (second 27819196745 3030) j) = 73489813 :=
    sPart base g0x1 (by decide) (by decide) (by decide) (by decide) kh0x1
  have mh0x1 : (∑ j ∈ band 31 41, (second 27819196745 3030) j) = 159986937 :=
    combine (second 27819196745 3030) (by decide) (by decide) h0x0 h0x1
  have g0x2 : Primes 41 43 ps23x0x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x2 : (∑ j ∈ band 41 43, (second 27819196745 3030) j) = 66183979 :=
    sPart base g0x2 (by decide) (by decide) (by decide) (by decide) kh0x2
  have mh0x2 : (∑ j ∈ band 31 43, (second 27819196745 3030) j) = 226170916 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x1 h0x2
  have g0x3 : Primes 43 59 ps23x0x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x3 : (∑ j ∈ band 43 59, (second 27819196745 3030) j) = 147393711 :=
    sPart base g0x3 (by decide) (by decide) (by decide) (by decide) kh0x3
  have mh0x3 : (∑ j ∈ band 31 59, (second 27819196745 3030) j) = 373564627 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x2 h0x3
  have g0x4 : Primes 59 71 ps23x0x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x4 : (∑ j ∈ band 59 71, (second 27819196745 3030) j) = 102931830 :=
    sPart base g0x4 (by decide) (by decide) (by decide) (by decide) kh0x4
  have mh0x4 : (∑ j ∈ band 31 71, (second 27819196745 3030) j) = 476496457 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x3 h0x4
  have g0x5 : Primes 71 97 ps23x0x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x5 : (∑ j ∈ band 71 97, (second 27819196745 3030) j) = 118050026 :=
    sPart base g0x5 (by decide) (by decide) (by decide) (by decide) kh0x5
  have mh0x5 : (∑ j ∈ band 31 97, (second 27819196745 3030) j) = 594546483 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x4 h0x5
  have g0x6 : Primes 97 113 ps23x0x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x6 : (∑ j ∈ band 97 113, (second 27819196745 3030) j) = 79168739 :=
    sPart base g0x6 (by decide) (by decide) (by decide) (by decide) kh0x6
  have mh0x6 : (∑ j ∈ band 31 113, (second 27819196745 3030) j) = 673715222 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x5 h0x6
  have g0x7 : Primes 113 149 ps23x0x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x7 : (∑ j ∈ band 113 149, (second 27819196745 3030) j) = 54073102 :=
    sPart base g0x7 (by decide) (by decide) (by decide) (by decide) kh0x7
  have mh0x7 : (∑ j ∈ band 31 149, (second 27819196745 3030) j) = 727788324 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x6 h0x7
  have g0x8 : Primes 149 179 ps23x0x8 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x8 : (∑ j ∈ band 149 179, (second 27819196745 3030) j) = 47321226 :=
    sPart base g0x8 (by decide) (by decide) (by decide) (by decide) kh0x8
  have mh0x8 : (∑ j ∈ band 31 179, (second 27819196745 3030) j) = 775109550 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x7 h0x8
  have g0x9 : Primes 179 211 ps23x0x9 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x9 : (∑ j ∈ band 179 211, (second 27819196745 3030) j) = 35337423 :=
    sPart base g0x9 (by decide) (by decide) (by decide) (by decide) kh0x9
  have mh0x9 : (∑ j ∈ band 31 211, (second 27819196745 3030) j) = 810446973 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x8 h0x9
  have g0x10 : Primes 211 241 ps23x0x10 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x10 : (∑ j ∈ band 211 241, (second 27819196745 3030) j) = 26835418 :=
    sPart base g0x10 (by decide) (by decide) (by decide) (by decide) kh0x10
  have mh0x10 : (∑ j ∈ band 31 241, (second 27819196745 3030) j) = 837282391 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x9 h0x10
  have g0x11 : Primes 241 277 ps23x0x11 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x11 : (∑ j ∈ band 241 277, (second 27819196745 3030) j) = 21666809 :=
    sPart base g0x11 (by decide) (by decide) (by decide) (by decide) kh0x11
  have mh0x11 : (∑ j ∈ band 31 277, (second 27819196745 3030) j) = 858949200 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x10 h0x11
  have g0x12 : Primes 277 317 ps23x0x12 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x12 : (∑ j ∈ band 277 317, (second 27819196745 3030) j) = 20711700 :=
    sPart base g0x12 (by decide) (by decide) (by decide) (by decide) kh0x12
  have mh0x12 : (∑ j ∈ band 31 317, (second 27819196745 3030) j) = 879660900 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x11 h0x12
  have g0x13 : Primes 317 367 ps23x0x13 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x13 : (∑ j ∈ band 317 367, (second 27819196745 3030) j) = 16771132 :=
    sPart base g0x13 (by decide) (by decide) (by decide) (by decide) kh0x13
  have mh0x13 : (∑ j ∈ band 31 367, (second 27819196745 3030) j) = 896432032 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x12 h0x13
  have g0x14 : Primes 367 408 ps23x0x14 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x14 : (∑ j ∈ band 367 408, (second 27819196745 3030) j) = 12340772 :=
    sPart base g0x14 (by decide) (by decide) (by decide) (by decide) kh0x14
  have mh0x14 : (∑ j ∈ band 31 408, (second 27819196745 3030) j) = 908772804 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x13 h0x14
  have g0x15 : Primes 408 631 ps23x0x15 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x15 : (∑ j ∈ band 408 631, (second 27819196745 3030) j) = 49294635 :=
    qPart base g0x15 (by decide) (by decide) (by decide) (by decide) kh0x15
  have mh0x15 : (∑ j ∈ band 31 631, (second 27819196745 3030) j) = 958067439 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x14 h0x15
  have g0x16 : Primes 631 907 ps23x0x16 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x16 : (∑ j ∈ band 631 907, (second 27819196745 3030) j) = 28656543 :=
    qPart base g0x16 (by decide) (by decide) (by decide) (by decide) kh0x16
  have mh0x16 : (∑ j ∈ band 31 907, (second 27819196745 3030) j) = 986723982 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x15 h0x16
  have g0x17 : Primes 907 1229 ps23x0x17 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x17 : (∑ j ∈ band 907 1229, (second 27819196745 3030) j) = 17550907 :=
    qPart base g0x17 (by decide) (by decide) (by decide) (by decide) kh0x17
  have mh0x17 : (∑ j ∈ band 31 1229, (second 27819196745 3030) j) = 1004274889 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x16 h0x17
  have g0x18 : Primes 1229 1619 ps23x0x18 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x18 : (∑ j ∈ band 1229 1619, (second 27819196745 3030) j) = 10412321 :=
    qPart base g0x18 (by decide) (by decide) (by decide) (by decide) kh0x18
  have mh0x18 : (∑ j ∈ band 31 1619, (second 27819196745 3030) j) = 1014687210 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x17 h0x18
  have g0x19 : Primes 1619 2207 ps23x0x19 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x19 : (∑ j ∈ band 1619 2207, (second 27819196745 3030) j) = 5292024 :=
    qPart base g0x19 (by decide) (by decide) (by decide) (by decide) kh0x19
  have mh0x19 : (∑ j ∈ band 31 2207, (second 27819196745 3030) j) = 1019979234 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x18 h0x19
  have g0x20 : Primes 2207 3030 ps23x0x20 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x20 : (∑ j ∈ band 2207 3030, (second 27819196745 3030) j) = 1122734 :=
    qPart base g0x20 (by decide) (by decide) (by decide) (by decide) kh0x20
  have mh0x20 : (∑ j ∈ band 31 3030, (second 27819196745 3030) j) = 1021101968 :=
    combine (second 27819196745 3030) (by decide) (by decide) mh0x19 h0x20
  have g1x0 : Primes 3030 22153 ps23x1x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x0 : (∑ j ∈ band 3030 22153, (fun p => phi 3030 (27819196745/p)) j) = 437364650 :=
    sumPart base g1x0 (by decide) (by decide) (by decide) kh1x0
  have g1x1 : Primes 22153 43499 ps23x1x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x1 : (∑ j ∈ band 22153 43499, (fun p => phi 3030 (27819196745/p)) j) = 142257986 :=
    sumPart base g1x1 (by decide) (by decide) (by decide) kh1x1
  have mh1x1 : (∑ j ∈ band 3030 43499, (fun p => phi 3030 (27819196745/p)) j) = 579622636 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) h1x0 h1x1
  have g1x2 : Primes 43499 65927 ps23x1x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x2 : (∑ j ∈ band 43499 65927, (fun p => phi 3030 (27819196745/p)) j) = 86732671 :=
    sumPart base g1x2 (by decide) (by decide) (by decide) kh1x2
  have mh1x2 : (∑ j ∈ band 3030 65927, (fun p => phi 3030 (27819196745/p)) j) = 666355307 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x1 h1x2
  have g1x3 : Primes 65927 89119 ps23x1x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x3 : (∑ j ∈ band 65927 89119, (fun p => phi 3030 (27819196745/p)) j) = 62410789 :=
    sumPart base g1x3 (by decide) (by decide) (by decide) kh1x3
  have mh1x3 : (∑ j ∈ band 3030 89119, (fun p => phi 3030 (27819196745/p)) j) = 728766096 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x2 h1x3
  have g1x4 : Primes 89119 112787 ps23x1x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x4 : (∑ j ∈ band 89119 112787, (fun p => phi 3030 (27819196745/p)) j) = 48729023 :=
    sumPart base g1x4 (by decide) (by decide) (by decide) kh1x4
  have mh1x4 : (∑ j ∈ band 3030 112787, (fun p => phi 3030 (27819196745/p)) j) = 777495119 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x3 h1x4
  have g1x5 : Primes 112787 136711 ps23x1x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x5 : (∑ j ∈ band 112787 136711, (fun p => phi 3030 (27819196745/p)) j) = 39927017 :=
    sumPart base g1x5 (by decide) (by decide) (by decide) kh1x5
  have mh1x5 : (∑ j ∈ band 3030 136711, (fun p => phi 3030 (27819196745/p)) j) = 817422136 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x4 h1x5
  have g1x6 : Primes 136711 161167 ps23x1x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x6 : (∑ j ∈ band 136711 161167, (fun p => phi 3030 (27819196745/p)) j) = 33815264 :=
    sumPart base g1x6 (by decide) (by decide) (by decide) kh1x6
  have mh1x6 : (∑ j ∈ band 3030 161167, (fun p => phi 3030 (27819196745/p)) j) = 851237400 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x5 h1x6
  have g1x7 : Primes 161167 166790 ps23x1x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x7 : (∑ j ∈ band 161167 166790, (fun p => phi 3030 (27819196745/p)) j) = 6783363 :=
    sumPart base g1x7 (by decide) (by decide) (by decide) kh1x7
  have mh1x7 : (∑ j ∈ band 3030 166790, (fun p => phi 3030 (27819196745/p)) j) = 858020763 :=
    combine (fun p => phi 3030 (27819196745/p)) (by decide) (by decide) mh1x6 h1x7
  have term : first 27819196745 (below supply23 31 3030) = 3315376206 := by decide +kernel
  have v : phi 3030 27819196745 = 1957949825 :=
    full_phi base le_rfl (by decide) term (show short31 27819196745 = 4252224063 by decide +kernel) mh0x20 (by decide)
  exact integral (x:=27819196745) (z:=166790) (a:=434) (u:=14801) (r:=1209471696)
    (by decide) (by decide) (by decide) (by decide) (by decide) base v
    (by decide +kernel) (by decide +kernel) (by decide) mh1x7 (by decide)

private def supply24 : List ℕ := (raw 300 4219 0x51842070c20420451830c904804b0c40c204210314114714318108114604804308114424c0831080421080421030c21812c30430831c30810c20c60c31c20c610308d2451020c10cb1812040861c50421030c20420c40810c50451021c51810c20481c20c40c22441430c41461c20c304e0451021c21060c60832850483420460c218310210b0420463810c30c20c118218114120120328810204204b1060c50420c10c50461411470c20c40c32060421c30841440c32c30451c20c90451c20451c21090830420c118228b1810830c10cb0432031810c62010831c20493050c1 (raw 277 1789 0x410810810830430810830c10c20430831020420421c20c11410c30830c11410811860810830450c30c10c20451c20421c31410831030c20c40841411410c20c40810861021020c60490c50c30431430c10c30811850420c30460831051051030c21030840871460450420451c20421c20422821051020c31c20c31031820c11410c50450432420420c31030cb0451050c31060830c10c61490420c10c20421810d10c31091470810831020431850420420c61841830831021021c20c108304314a0c204c0811460451030c3243081 [2]))
private def ps24x0x0 : List ℕ := (raw 1 37 0x0 [])
private def ps24x0x1 : List ℕ := (raw 1 41 0x0 [])
private def ps24x0x2 : List ℕ := (raw 1 43 0x0 [])
private def ps24x0x3 : List ℕ := (raw 3 59 0xc3 [])
private def ps24x0x4 : List ℕ := (raw 3 71 0xc2 [])
private def ps24x0x5 : List ℕ := (raw 5 97 0xc20c4 [])
private def ps24x0x6 : List ℕ := (raw 5 113 0x42042 [])
private def ps24x0x7 : List ℕ := (raw 5 149 0x83045 [])
private def ps24x0x8 : List ℕ := (raw 6 179 0x30c20c3 [])
private def ps24x0x9 : List ℕ := (raw 6 211 0x5042046 [])
private def ps24x0x10 : List ℕ := (raw 6 241 0x20420c1 [])
private def ps24x0x11 : List ℕ := (raw 6 277 0x30c3043 [])
private def ps24x0x12 : List ℕ := (raw 7 317 0x451c2042 [])
private def ps24x0x13 : List ℕ := (raw 7 367 0xc50420c4 [])
private def ps24x0x14 : List ℕ := (raw 7 409 0xc20c4084 [])
private def ps24x0x15 : List ℕ := (raw 7 449 0x45043083 [])
private def ps24x0x16 : List ℕ := (raw 7 491 0x81086102 [])
private def ps24x0x17 : List ℕ := (raw 5 523 0x83181 [])
private def ps24x0x18 : List ℕ := (raw 27 701 0xc50c30431430c10c30811850420c3046083105 [])
private def ps24x0x19 : List ℕ := (raw 28 887 0x51030c21030840871460450420451c20421c2042 [])
private def ps24x0x20 : List ℕ := (raw 30 1097 0x21051020c31c20c31031820c11410c5045043242042 [])
private def ps24x0x21 : List ℕ := (raw 32 1321 0x31030cb0451050c31060830c10c61490420c10c2042181 [])
private def ps24x0x22 : List ℕ := (raw 35 1597 0x4430c42451c20420c40810c61410810831861060c20c4084087 [])
private def ps24x0x23 : List ℕ := (raw 39 1889 0xc108304314a0c204c0811460451030c32430811851842070c2042045 [])
private def ps24x0x24 : List ℕ := (raw 45 2251 0xc32412012c31030810840c50451c50c60420451812010c20451093020c4201084 [])
private def ps24x0x25 : List ℕ := (raw 53 2677 0x421030c21812c30430831c30810c20c60c31c20c610308d2451020c10cb1812040861c5042103 [])
private def ps24x0x26 : List ℕ := (raw 68 3221 0x20420c40810c50451021c51810c20481c20c40c22441430c41461c20c304e0451021c21060c60832850483420460c2183102 [])
private def ps24x0x27 : List ℕ := (raw 106 4079 0xb0420463810c30c20c118218114120120328810204204b1060c50420c10c50461411470c20c40c32060421c30841440c32c30451c20c90451c20451c21090830420c118228b1810830c10cb043203 [])
private def ps24x0x28 : List ℕ := (raw 16 4219 0x10c62010831c20493050c1 [])
private def ps24x1x0 : List ℕ := (raw 300 11923 0x32430870c21840c608318318120a0811491021c20432c31c30c50c11410812c10830c60c71460c40921c60c20c118318804510b0460c20c90460c21840c60831830461821c32030451090d104e04b0c11460430842c30451020c40862462820c31020481811441410831c62c438108a0810871460462013842c40830c70841830c22822411830831c91441500c50c30432030460ce0451080c40c530a1411411820ca08118914114108a20d0840c21831061830842c12071431861c308a0860c10c32042c13840c228218c2821050480461910420c60c31030810cc08a1430c7 (raw 300 9091 0x30c31443032c12421053c42420450c10c22441892030460c504504314708c0480450452820421080c30462040833c11410c20c31030860c41821c614c0c60c12c42450c70810c51030833c71411850480493090c82430490830451050c31020c11411820c30460872420ca0840c21021c308718204f08c0c31861c30810890c61030860463c80432c70c51830421050c33070c21062450450420ca0c21c20421c318c14310504f0830460870d11840c50422851080451c20460c80c40840831030c60c20c310908a0860450c11460422833c30841460c13810c20481810c510c (raw 250 6359 0x11411430450450c43c50451031490c61812430830c90451c308108c0460c81030c92010830430c50c618904308910c0810830460873c50c61c31460420c40c50421c30c20c11412061090831810c30ce0c708414418908108c1830480c31c51c23c30c31030811830810cb0c10890421810c23430c21054080430810811470c21050ca0810cf0841430c40c60830430830450480ca0861ce0ca0891030831c30c50451841411441853010840c21091430c10c51811430c3103143 [])))
private def ps24x1x1 : List ℕ := (raw 300 32411 0x42491431080c310828204504518310314a1493420cf04210318624210b0c11910c918304e1c81c21c60830c14820ca18c0cb0482461890430c30831c204b1060c50c41891831412c70c30890ca2c118c0892412c10861061470812484c30c31850c61030831cf0c510b0c418504504314114624a0c210b0c33c31c31860c50453c12040810c90810c23421031410831020cf1810c308a2c40810a410210b0421c50422831490ca20310308a18b04204614904b0c93c11471442190c51051832412c30420c40c314904b0481c50c11852821c30920420c60421c60c20c10c2285 (raw 300 29231 0x70c91460450423421840891051c80c31050c40c614a1440863490862433c31032c60420c30450420c30432c90c91841831460480450452432820432c30c90c71880430c21c60812484860c738118318308120f10c0cf1412420c610b0432c90450453c13831c80ca2010c24020420c11820c31810c20c40c228240510804b0420c40c81c224408a0c618314114118e1890491441580420c414114f0520c50c12420c42072031c22820c11460431830c21810c21831020432450c41832c10c62421c308a0c810210b1060c320624f1020420cd08730b0c10c50c70c31850c1185 (raw 300 26183 0x62471881032040810c93091460421c50c30c91813891c81873062c30451020421c60c20c708108f0c10c504f2c10831030c81860c40813060831030c504318e1c30861031820c70c61430c40c30810841821c914120328314408f48610b1810c62030c12423421091441431c228b24610e1830c40c63081c21c60c518a0c210918914108a1470830453090422881c51c30832831430460cf1440c20c45010811890831050c92411881030830c168708a2010831810c61830871430c71472040c60842c30492c30490c81c50c60430842462010870841863c81020432c61050c3 (raw 300 23081 0x118608324918120610914d0831030c20452820c408a14144108c0461850c118f0c620604b2461c50461820420c604824150420310504224414418224124504204210e0432c60c72420c40c31440812450ca2c40cf0810890cf0421030831874470c20430870810ce0420c414114114108f0461852461c50460c50c71821c22411440841462491032481c30c51c20c11860830c60480460c21c30811890922461810810841824832411850c63040c320604914a1410c90815030480421091460c114408318114910308a0834830450cc0c720324114a1440c20c1141182042105 (raw 300 20143 0x118204b1094410c90830c41442430810842011860c90830c30431852862420c120114708f04518130320414118b0c120a1411862451830450431490460c20c130e0420450481842c10c20450ca1851060c30c22410862411830812061870842421870c30840c228614708120118f08330a3051061460c61831081c308348a14f1810813861c32c40890c72420c10d12412032413020431831851032061051d40c10c21870810810840c50c30430c31833050450c60c31c30da2831411441461810c21c81060cb0451032c12c31051860450c60421c50432421842460c30830c7 (raw 300 17183 0x10870cb2411830840840c50462451c81c20c30430813813830420c70861c81c20c40c20c30c40840872040c21842011440833431440831873c21cb1060831050c71430451861c30c91431090830431411440c31412450460831051871821050c32821c81c51051812431851810811830840960810811460c31c20c30c40d22420c11830c30872c604914334c0810810870830c420605508108c0c30490870ce2470c51810c63c30830c70813020c33452431030cf0861812010c218904308d18318230c1830463840831812430830ca2010c32450c10840c33080c41431cb108 (raw 250 14303 0x30c11831411432823420432c13020c10833031020510c42060450450c408418b0c708d0811851021060870c80c40830c40c51810c32040c31850432420c30c62440c51090870c91441460431864820c40830422460c40c308904204c0830c73c30831832821021030c23c114610510c0c608708304e1c80460c22850c30c41461c51c81c51c320310320a1410c20421811410cb0c108910510b0452470810890420c41413c23c11412422431c50422920c20c708a1472c304f185 [])))))))
private def ps24x1x2 : List ℕ := (raw 300 54347 0x132c10870c63020421c614120328228b18108118b3030c10c20c11461830432040c22461870860c40c90c51870c210b0c13890491431c50451c31412c310320610b0421c918330314118b2432831470810c62c71820c42c114611404314409528240614318604510308408d24210e0c90c60450c31c518730308a2c12420c60482470c30831090873c224414108418218904614120408f0433811412451c234324228308424218d30228b0492c10860430c30831c23060c904638708310b0c624408a0c20c124308618438310504c18530414a18318608718c4491050c9102108 (raw 300 51061 0x52431c618b1032031021831024830ca30318914114d0c810308c24418614918130218918714108c1871430430833420c304b1090891023011860816812430831810c61440813050450460c95032880460c51810831c618b0c40812091810c80c10c218f10804914c04330204b0480431822440870893030431411530c51c30cc0811881c81810c53420460c21841852431ce0431410874410cb0451c20481050c41440830480c324f1c308f0451c22851021090870c23030c92414831471820c13c30810ce2822863082461c30864060c51050c90481c32c318124210f182181 (raw 300 47807 0x20c31c810f0811440c20cd0860452461890421841852821081840c81051870c210608a0d41080d204308304b2411434871822440871411440812481871470c35450c32851060862411472452440c21c314f1c30c21930810831061432436430831841500cb04518904308f1030c914108628510c1410cb0c12451813c918e0430831c318510218d1440c80452470c20c72010c218a08a0831814820c11412c40c518624731208a3050c138324408310308118e2472072451030830c42c60452430491411852500c20c31030c52831851051c31470812c90450422820510460c5 (raw 300 44531 0x30451813c51c61880c30490833c70830c10c20c70c210518340510b0450cc1023c30462040c20c42070c30811460481c204228914114318f1091850430c21860421893011431081031851c31830c204c0831030810831c210530c1810c62cf0432450c31020431441431080c70c230414118309204b0c40c51031851c50c91811823451c82442461832073051842c30457830421081c50cc0c624c04f0811831410870c804510b2830900c90810810846872c12ca1441410c21c20ca08304618318804614408304e1841460421ce1030810830467431c504339008f103083186 (raw 300 41357 0x30c408918304b1840c608708304224a0c84c80420c15151c20c13050c12451812010c80c40811431050492041891831850c32461c204528318320d0890424051030830c70c90812451051050420c11551060832412040811471852821054c20c114a1460c63460843840843031440c818414610b0c11410c50c31030873842091020ca0890c130c0c31860812c114310608a2430863030db10308d4820423461820c31061411882431031891416c20453c61021081c60c20c60c10871821c33030c51862890c32040832824021c50431880420c60451030811470c3189444143 (raw 300 38167 0x60495423010c51810c51020c618408318f2833031460452830c21871491840c608714118f2011830810833422410831db0da0480c318d0810cb0c11860c524118614918310314310204228c0c31471412c31c53422441861460c42031030cb0452850d62431410831c23420461440841821842c40c52430c40c60842451831810c20481861c51c31460460c20c118234324314304914408d14a0c82861441412032852823c108420124204314918724320a0c21030831841411830810c50481871431033810c93d10481812480c41441441560c308a0810873840c81cf0cf087 (raw 250 34939 0x50c604c1860c308c0423010c20c42030451870d10c70c204f2c408310204e04308d24b0432030481811820c31c50c41822411442030cf04524114408418c5011850c60460810832471830873c21051031491021c80c40830450460810831020d03051091410c50422431812012c30c424224610308a0cf2c60432427c20460c504618e0421cb0c10c31470811431051c50c118b2441491811821811410c90c34430460832490480c310314910510504224d18b04204b0c31c80ca [])))))))
private def ps24x1x3 : List ℕ := (raw 300 77137 0x60cc0c719208c0451050c715008414634908328228320304f1831410c51840810c518d2c40c21c30cf0831c204e0432c40892490460c22850c31c518118f4461030811412060451093030861c21021c20c328308425a04218409308d3081830461880430c21872041892031050c714604504230354c1050c30c11821c30ce0c11461832820c708118518c0c40c308c18a2073c90c234608304308138450114408a0c91410960c918308304b0c73c53011442090492c41430c70842420492490c23090480c324a20a0870c22891410c530114c0c33031813861c30c60cb186112 (raw 300 73699 0x60c12c30460cb1062c11432460431890c228b1063081c53c90430871411851830481810c61411430461882851843c51c20c40c22893021840813033050420c10c30c23011460431440c52410c228c1460460cc0921c810b0c40810cb2881890462030c60c60431851081032041820c32861820ca0860450433cb0c10931410812c12010c52833021871824c53c30461820cf1c21094820ca0811850431460c61030cc08f2834850460c21030861031820c708a1820c90422412063c30c45046032091c60c908a1410c510f0862831830d10c324310518310504230310b0c1183 (raw 300 70429 0x310218330910504608618304b0420462071412094020ca2c41411430421c33021020c61840c51841411460c618a38a1471441430421c30c60c614714720414d0810c21c20c61033c918318818604e0c71520420c418b2413c92ca2454c30813020c30450c714408c1c81cb0ca1470861812040c32420c72c30552011430420c414a20f10510504f0c34851080c118e0420c91831050426422823c40831813021090c20c414108150948f3c42070c63812c10863c60c108714124b1890452500c204314a1850c62860c20480480c70812010c80c40842c91060840cc2c30463c3 (raw 300 67033 0x90451022410c30c51050c91841830831c80460834c30c828e2850c31c23421c52473810872013831034440890481035042423c31813c31475071411851021030ce0421872043c82411490d00890c11852410c51c938310804228510914114408318328204308a14d2450490c81c23421c51870c30871413c92c12010840c32010c61441821c20ca1460430c204504f2062890830421081c92c304b0c32411521020ca0860c708138c1020c63c940b1120c21811820ca1492440c23041470c210620120310818714f1c218418314118e0c618a1411470c33c210608114708d246 (raw 300 63617 0xe0c118908c1c30c52851c81c80c44821860c66460c20c31031411412451c810308a0811431c91531490450460810870c51140ca0861034442c418504854610b10b1034410c21c32012c310c2c30460831c210c0830c12ca0c21c20c31031431032070c32c33100c90c91443c90c81831810c21840cb1030871492850430813890450c30c750c04210608a0902480d21030831c20cd0c51c91430c71430c70cc0872c41851062452443051023032430453c11410815013840c32431470893c90463c33c22460421c314310314604318504908a0831c30cb0c3109245045043083 (raw 300 60217 0x30834c20c61c21841461840831c50c60452412451050460873812012431431081cf14a0c53013811880c44821021c61441820c40831cb1030811432851030cb2412032823421cb1c21831020c33450492420480490831020c60430ce4c21083420451811440c51811413023cd0c32430cb04524d0891030c62031080c420155d1020c10842032821860c60450432c11431031470c30891051081c50450460c228511a1050c11441430c41412c10831c204c1823490831cf0c20c12c408304b0c42031c20c91060c630f2044442c31c52470861024830c114108a0c31460c1504 (raw 250 56963 0x30833010c20c12030ca3020421c22410c60870812480c30482830cf0840cc2030c418f08924408d1412c41470c224418e0430860cc0c414a2043c30c20451c31502c904204210b10918e0481891c52460d01470c50450432c10831050c70c218f3030c40c20420c40c32c91020490c204824a1430cf0463830c304614424908424504e0451c204f18b3451031442070c31470c20451810c510204534b0c118908d0841431c50490c52830c23010840c81c82410860450431850c3 [])))))))
private def ps24x1x4 : List ℕ := (raw 300 100447 0xa2c31c314408108725110b1c530304504314d24524c2413140420c10c53431860c248114630108414304230109204b1cc2550c504c2060420450451024840862430c72c10cc0c530a2c31d238310330318e04908108a2c41412421051c50c40c318818714904530c0c604b0ca2c10860434832c304e1890421c30811412011440c52460c70832463420c70c518108114c1054051050c124638f0490831c30842c43c914d0812c40840c234218a2431852410830463832832040c30832860c228320340524118830310644328b0481c30870cc3c21060c82851c20481811440cf (raw 300 96907 0x20ca0cc0810892832c45c904828b04c2c120c2880421050451c210908408714130810320a1410c23c12100c614c1062480460c218304e2412c30c30432070cf2011410860461470c510e0520c81c228c0c210224408708304c20708d2011500c20c60d21060810840c228614c1811850c60432420c30c43031463c71441831460490c210230a0841461062031c21022590c308310314d1430450450d31821052830c324504620118608d14328950610518124614114d08318408f0c10c830c2461840c210510308a14d08c0c119524308d0ce0c11440c31441412c108a083487 (raw 300 93491 0xb1c51c20c108714610810510c5031810c908108f04f0842461820421d22090461431890490c32c94c314904510320c1c30831c83031841851d704804b0c11411410c22850cf1030c23c40c30cb4810840c30871852820423c31c818f0420c43c511124610b2821c528308114708d0d21890840c20c13830cc10534330210c14a0811472010c30831093870c81c30830c40810860460c63810c61470960c504618f0860431460450450c41431c81031850451061491020423432c31c50c13831170c32430c40c52410c62451063c50450420c90422860831110c33061122010c2 (raw 300 90121 0x71470863cc0c40c211b08114610518624130210b18a0860462013810cc14138108a0860c70831cb30a0870c314f1052410c32010c308130204c1430450432c40840c22412421083420c42ca2040833031c62011821c50421894051cc19411118708904e18a0c505424718248304b0c714c5412014440c20421d41060cc2420c10c204204c1440c31470c824724c0830c408a1431811821c30c30872121c308708330408a1471911050c30c70871831491c51830430ce0423030421080ca0811411448031060871850460c524c0c11440c82821c30c60c20c10842c3102048247 (raw 300 86719 0x504234638120d0c50431431030c31460ca50a0812060c610224118534620124c1821cb2851c60891841460cf1c23033c30c10cb4030830ca2011441850431442121030813813860450c71430c31030872420c60452443d40490831c90c21831831c534320120f0450550ce1c314118918314618a0c20450c61871910c11850c40c21930c52413810c63c804510204824d0831092c32820c604318224304b1840c824f18c0450430c20d21c32c17441831415040ce0421c30c91440870843c20c40c32420421c62450421811441471491840c51c510b0432c60c418e058182244 (raw 300 83243 0x1008c0c310504b2462833c23c30421c308720118504318614310b10618320324a2c904b04804b1c52854021050c12c31810c20421c63050462010831c31460481d11810c30c228534618204210504204b0c31c224634314420108a14354114310c1830831813841892435c41431c20430835441441412420c618108a14618408d24b1032072012450430c51c204f0810841430462037050461441830871410840c228318b0d01411461c33920c30460830c42c124504308a1440831c90d52c10813810890c30c604c1520c118534c2480c31cc1821031821082943421810c2045 (raw 250 79903 0x61c228518c0420c604204518d0c81021051034411883030450490840c80c10c30c21c228308a0c62c30451810c21060871851c218d14708d0cf0892440c81051c510528b2880490c20c318114d0842490c90c20cc0ca44d1413861051810cb0462010c314720a0c24c31431085410c20c30c720708a14108424519204554408a30810b0c40810cb0c310e0452470c224414708610518708118608324f1930c61412451840840c204c18908108174610c1410830c60421c30c8181 [])))))))
private def ps24x1x5 : List ℕ := (raw 300 124337 0x414114408108f2820c30c124b0421d52060c60451143c40861090840c314304314114c2490430c82431032042030c60c118804614108c3451c50d23016c51c80ca1850c604608d0871430420c11412062491c80490ce04204518a1820c328b0422883010830550c22431840810c90cc08924114150114f1092c11442063c40c31460c12423c414708310f0c51c91490c42c40c834b18310614a14a2421894020490831840c31442c604308714a0813811442460c810314c0c610204228f0861c210228530c1841462830831022972853011431032450450c724804e1c30810ce (raw 300 120889 0xc1c20c36c10840c61412c40d404c2060432c10c60c22830c50c414604b0c114d0810c518328b1c204505508310308a1912880c124b0433810831c22972440871850460cc08310b4870cb1831c80463840840c22442c40833c60491862462430810831c24836c30c41461c20450432c13870c21120c20cc3010811854c234e0452551c52880430c32ca0c50ca0811831411412c71461811471821c21050491853c10cc1441411490cc0c12450460c32520c21c60c51c51cf0c50ca1892c61030861c254f10e1830c31052860890c71431812421080451c21900c30c21c21840c6 (raw 300 117373 0x20c61871430c70c61891413030830cc3c70833420421c210f1440891841473833c64080c31036c324320304608c0431411441412cf0c40840842011490c718c0c618e34330218305208318a24308324114a24518718528b0431410c20c324148b10f14138714c0c41491020452432832074431050c30c10c20451c21840c60830460810841413813c80432c91c35450430c91491051811530871820c74861441850cc1870c21c518420c0420453c75c90c90c12461850d50430c81032091cb10608108a0c518408c0c70811493c41440cf08c0450c72011441463461412c4141 (raw 300 113891 0x1e18308924118504c0c51c30810840c50c31c318308f3c90490890cf0c304e1c80491440810830c40891065011830931831410c80d308a0c504c14304f2031c20cd48908408c2820421861834c21831861c218310f3050492030c11442c30421c50c304b2833c20c708a2c63c30491431051051c52491031470830421091410c33020c11460510cd3cb2834881810830c60492c70cc0992011881843062093040830431862062470c20421811462410c22430c41820420c10c204218a0870d711404620108414144a2072c408630124530f04c14d4410842450480421c61490d8 (raw 300 110339 0x21cb3c30430833421c81840812073862821810c61412421d11870842481090833c72040832a01021c34416c92420c62833080c31c204b0c71821d21410871431080ca08714a1491020451c22891490490842c91020451030c51c81080421150862412c61092420510421c60841821c85830c338f0491861442c10c22434831020420c71430c70811410c228518c18714c0c41460c10c61413811493071890c51053430861020cd14414120114d1412420ca1820c41850492c115608a1530871850450420451c51030c50c90c934f0c81840831d21502d31821c5102105285048 (raw 300 106781 0xf0810c51813831c63892821030c20c42c33040c618318229724714130204c2c71434060811411410830c61870c33812430c23011860c230c0430930c518118228b1811432551810c62c71430c11491c23481842420451030830c31c80460c518130224124518a0c81c30c620628210344d14f0cc0cd1880451811431150840c22410c30c51020cf1893040831050421080d30c30cf0870c51053432450c16064441881032071470830c72031816c80c60434490c12430813091820460c30860452440c20c90c70c50c41414473c308160e0431461020431860c22431840810cb (raw 250 103349 0x51c51050c108714115024210e28228308f1032c91811460c90db0c70830c730318518330624424204204b1050461470c20465c30c10c33c51031821c32061052891430c60451c204230610908420718524610908708304b24414d08130308318d0841490c71460460c210620114304b0421c91462850c10871821050434430481842c43c504c08714a20108a1431021023031c24020c70c204b7810cc0872462460c23c12012c72090d20c90451020433093c30d11c36812061c8 [])))))))
private def ps24x1x6 : List ℕ := (raw 300 148669 0x32c91860d32070c34431080c709518a1442431441440840c51c50421c60813861813c20c92410c80c604f0811832c41820d02490ce0481c20490890450452430421c80c930a1890c31442453090c11440cc1851810c91431c63920c10c608a24b0c42c42c40812493032453031870830c444130218418c0c204b24120d1431053c118620918114304c14a0c20c61061430cc1c308414f0433032073030831c63030862471412070c91822440831030c620d0c225324638a2045011431902040810872c30432c70cf2c13842c31c31821091491811891821c318c0cf2430cc081 (raw 300 145043 0xd0c534224a2011412451921c60c20c41821c20c11441411463c30422851090890451121470c224114a2061841440833c11863830451c30890c310344d2c43c61851890c328840e1030830c40c80450c115320c0462cc04620114634234204c0c24051c30830467853c70813022492950831020490c24c230f1c60cc2431430c60430831051c80422881062c12041461841474860c50c40c20540c13930c90c224724330504f48b0420423ca2430c31891440862443c23010871861490481ce04b0c40c308924f1023c41460c70c314318d1851120811491c52830c53011850c3 (raw 300 141359 0x10920480c40c53450c44460c60c12c30cd0870c80450c63c10c24032c408718b04818108a0c804510c0870cf1820c10c20c62461020c724258210c3c204b1062c31c30832431cb10558644618918115210518150d0c90c204308a0c22430490c21870c52413020c414d14c2410c61444412480c31841440c33871890cc1461050c724230118308415608605418a2040831c31470c51870c620a0860c618928308304228308a0960c32010cf0c510314114a0870810ce1811490460c920708304c0812c10862854c30d124a0c30cb0c714d0890491460451080c3103243084443 (raw 300 137849 0x20c138120a0ce2470838830810863cf10204810c14630624f0460c50c72c40813024c51050451c314918624628b1060860452881c30812491490421cb0460c90812060420452472cd1851020c10c30831c504614d0890430861cc0c63c61443830c60481140511c314714130318b0cc1c60871431c51c608d0c51030831051831c20421c21090c51050491440840c20c61ce0421ce0434412012030c604811104e1050490831170c11850c40810cf60504e0461820cc0c40c21052862c33092411830831c20c31cc0c20cc0c420624f0c70c23450c70d41031470ce0c718c089 (raw 300 134353 0x22820c61812076cf1821032c118924210f1412070cb40510524120d0831030920c415024308304e0451020c630928528314604f2070c20491831460c10875011463c10c52430c10c615024e0451900c23070c608d3c21031432821872012070c218a0c62013cb1061820421035490840840c51c31851020c11891410c205b2090c108c0c924904210308930a0c62421c50c310240218708718e18414304228804314604e1021872c408f18328b0481861d10481060890c60430c548628504918528254f1c21811834431030c908304248c1050c72030c42070c32420510c3046 (raw 300 130769 0x628534228c0ce0c31cb1843c210308304e0c31030c50451830431430c42093450490c31440c248414a2c324c1870d71810ce0c31c81811442012481c22850c604308d1820c60490c61830c20c328504e04638408910e0420c40c530f0460d70c604228218330a2011441411410831051871862c31080c10d52430861810d11c20c108a3831c92c120a08310210b0c11441410831ce0c10872c11413921870861030cc1531910c42012480c40902432040c60831062c328c18804518918304318c08f0c31c20452850462041461030cc0831080cd14f0450430830433030c33d4 (raw 250 127321 0x20c11827810871860c608a2060490c531014d0831c30870891c31410c20450ca08c0d61411503810c218718c14f1030c20461444470831811462442460842451c918218420318624d1412461940ca0831811441470831c20c70c314c18118511530504b0c10842424c50430840c20ca18914a08610b3461820421081d20830c70841533061470861030810c93030902450491463c41850c70c210308a5421860c16c52831832d50421ce04b2850c90cd24504b0c11850c604308a [])))))))
private def ps24x1x7 : List ℕ := (raw 300 173293 0xe0c40c320f0490831c20c40cf0862442450c924114624d1851050c70840831c21870ce1c30811430460c228e0cd1470c33811832cc0c90c40cb2860c23c41410c308c1021c50c40c810318b0cd0874880c708108c04618e3c108114c3c904510b0c918654904c18524108414d1850460c61911840860c60432450c31cc0813c30841823060c40843830c415b1060c224a14708f28308604524708108a20a0871431051840c83461410830c16091412c61061431030861c50c40c51032c408a1443870cb2820c40830d94821030c32c12070cb0c64c210e0c30480453c7083241 (raw 300 169783 0x92580831870c91891461c81020483c10c33c308310638721b28308d0810c20c40861c50451c52880540481082410810840c24c51892430c42c40811431022830831840c204f1470870c810e1830540431850541870c50c40810cb1843c80d908714108310b1c338924618304b11a0450c408418348920d1431033021832892045421c828314310218f1080d324c2010c324510c0831095012060463c22880c60c324418b6060c90c30463034471820453c708114708724b1090892412c10c530c0c304318224408d1493c71830842c42c720420a0c31440831c5048309048103 (raw 300 166043 0xa18320a0c90c204c0831c81051831842c30c418308708414138408f0431440c32c418314a14c0481032010d10571050490890451831862831580460c51c608d1430432121020423cd2430ce1840c30832460c940210624510b10b0c30c11462442570c10c20421c62060c72422823c130510510b0431412061841462880c40c534314118204b0cd1494c60c62420423451c32432c730224a1850c154625514c1814820c114a0831cf38610b1090875032410871832460840d40c31030c54060831050431490461434870ce0420420c138f2860c608c2830873c50c72cf103086 (raw 300 162413 0x11411431c65031c21ce1c21c92c62820d21c32480d30830451810c51c20db0c910914118e1c21c50ca0c30891022490461430493830c14820451c20c720130308310204318b0c708604e18a0d404b10518120c0c10c204c3090831c90c51c615c0833071431c50c31c918e04811118d08418804314114118318314604620604230424308618a20108a08d4411881842031030c62033c708414444a1823421cb0c714304b1c52825430454021c30862410c224418818124c44604504510504308c3043c20c13c504c1460430c81020d20ca18914c84610b0c30c414109920f04b (raw 300 158731 0x109024810308a1410c518a24b1021c50d30c204218714a14418e1062012461411831460cd0831090831050421050cd0831c210618804504c0813ab0842c904524a1440841837850461820454c61490c41580483ca0812452531821090841491830421060861032102012431445c604638130210e0c324604308a2c324310b1c21090830450460830c60420461821c32c118f24804230a0c330308a20114460504524115518310b04b0c71440c23451840833012541020c418930348818124e18424204524430534614304210b1c61470d42461051c60831050c70c2187143490 (raw 300 155069 0x40c60841832430812c30c42031030c51c60920460861c230304b1870810ce04e0511c504504b1c20452463120c40c50c610524a0c21da1c21021c50420c60480542460433023c12430c50481c54830cc1c50c42450460810840cb24114f0430c32c40847440810862432821d47061410c20cd0c90c50c610e0460c50c31062461411410c23033490862445062470c20c40db30f0c504b0481830424c308d2070830c304314720d0812c138120708a1411861441831890872c40c828e0c42ca3810c504b0c12cc0461443020c70c824114420910b0420c73c30834c518310528b (raw 250 151517 0x124504228824114c18c0c10c324b10308120408f0c71430ca0811441460450433050c11851c83450431891461c51052830860c60c108924f0430c804504510504830a08178b04218124510228630504b0c32831411491c804b1053c61031430c10c530a24c0830c10c20481141812c31cf0810890c31c21113031c31491061820490834054c51cb3011460cf0c72c60430840c614f0431850480421cb04344f2860830c124618c0810832831474410872c11433430892830c8105 [])))))))
private def ps24x1x8 : List ℕ := (raw 300 198083 0xe1023070c83461494c30c614108a0c20c32890930831062c10812c418320f1c21110c70810890c61c90c20ca0813c20cd1860c60c23c41460450cf1830c72071851c21c81815060de2470c62c108108414a0c22445c31c20c70c31414820421c30cf0c210b1033032ca1410c20c31173030461823035445451c324b04908904318908720f1c20490c614414618904e2470c82410cb0c61113c11431c53421c30c62031c51815421c61470840831c20463810c61411410cf08918d38724620108c04518a0c23430c51813860c40c33023036420481830c7141083055087182345 (raw 300 194431 0x31c218310338904510211d24c0c30c41472452821c20491884c20c604f20150119e3830420c10c32431411460421c504828b0cf1810c60831053c130510504c08108c4c210930810b1032040c20d30c31441881861c205208318408448504224108d08310830f05104f1440c21c50421c50421810cf14a5030c41471441832070c32430813831091850c11860c224610320a5031031490431950872c93452850c30430cf1440c21833070ce1051c228204218f1c830a0871430c42420c604e0c60450420c45c10840cb1c51c53c60460831060cb1091890d23020541cf243489 (raw 300 190783 0x20c12c40c21022430421d208d4411460c30c40c81031442c30433c32481873110420461442461853c63033ca2450c31c50460c22861473030849cf0c218610511a1861051021030c524414a1831470c32071443840cf20c0c618a3020c310308414c1c61853420451c20432ca2030c118234818304b0490de1850492463031460421d208d1410842060450c718204c0830c60481030c918c1431c204c14414a0c218a14714f0490ce0432420c71882411831430c43c22863c23042462cd4831851870861051091412421837d22031033c20421080ca0c510504f1410d20c20c7 (raw 300 187127 0x150430830c934c2c40c50426014461c354308d1413031460433020c91021c810330320a08c0c114628524604318918608725410c0c81c504b0c33c31020cf0490812012490c51050c328c5c30430c828b04548414130204b0cc0c30c10c614c1031821031430d018530c1020c709008304f3863450c43840810c21031413032ca14d0811431021871410872c42030450482822820c70cc0830462031c30c21c210b3430830cf10204c08a2011440c31862011433510460cb2472450632460421c91490422441460c124314708114a0d52450430c338f1960c920324108414a182 (raw 300 183523 0x20c40c810204218610504320a14904229430904f1460c10c60890c12420c70c51c51062c324d1490c310b0c10c80d80c324a18b3c904b0c70811923063151550481842c124348920d1430450433052820c708174d14114624905404614718264204528e04c2430841460c108714130c4412011850c40861c51c81812011831413c50430860c114910504b10c0c22492463030464413831061470812070c52461891030c21c518118204b0c714144d0c51c510918314a0c32c304228218624c1c20c610b04e40830658608a0c50431411470c61820c31140461460c4141083046 (raw 300 179897 0x318608118e0432c40c20461431810c824304504918534b1813830cc04504314114f10f18224108324d0c32420433181440870920d20430c82461c92421c54023460c20510c40c324b0c74862cc3c119808904c0831c62015420421c30861c308718b28804e04b0451c51c524708a2042011413860ca0c80454020c72c10cb1830461890cb04308d0810c21031824c50427023060c40c20462c31c21840c20461410c62c74440841433431440843090c33c308a1491060cf0833031860451c22440861051021cb10320714304504528524304620108c0490c33cb0c30c10c3218 (raw 250 176369 0x64c50630551440c23c40831863491890841411821840c81813c20423061061850cc0c610315210218714138118308304614a2030c418e30a20108910518904314a2c90c91871411830920d20462070870c60831c330920618108334b10b1092040c51811883c118534b0c11412cd1a32500c51c60c90c818f04510b1c314918328228f38a14120714708414708d0812c13891031431c90c614904518120604c0812430811490c14433030491850c31031432530870830421c3086 [])))))))
private def ps24x1x9 : List ℕ := (raw 300 223243 0x904e0420c91c30891020422850451c314408a1442c31c30811431830423420c14837890c218310638d48614328324308408910210534b0540481031431c314c6420c40c61463451c60c21c23c90460811440810861810d160d1850430c20c474604c0810c51030c614a2c40c58430450510c414318418e0452470c82413c20460cf0c20420c414d3050c708930925014108f0451021831812040d10421c51811413c20582ca0890c30c41411831851c824c4031880ca08f1c60cc08628e0c95431020433080480c70cf0c61430c714118804524604504c18234225c083045181 (raw 300 219619 0x51831870cb0541cc14a1820c310320420340320d08d3811493010c908a14a3c62073812010cf14c0c108424c2061840c22410c218d1851092c114304e28324504c0cc1863c30920c33c10c60831862520420c70811850420491460451052433452415011820543090c70c20ca1430c430518f0ca1550c130240504b24d2c408108a0831c30c32ca2c70c83c48c31051062010871430c124f0840c22413861061820461432823c30421c618b1c61470c20c42074890c80c12010842011851831861030c81c53493c338d0861050541050c62413021c608c1870c30873c51840c3 (raw 300 215893 0x930924310528320a0812460931827081ce1021c50c40c62c36421831034432490430c998714d1431080421080c31035c60c62820c73061832c604314c1061431030c90c52430491851061412c40c55460c71501431c240518114708415b1031475042c30c718b0c72451c20422821870811850451060c90930840c81c62c10c90c83071951851051110c60c30c604810504614904e1c23041830c20c94030842421060812420c72421c810b34230a0dd1871522411442421035451860c918418b0432c408324d0860451870c21c54051cf4832c30423c720708d08d0c51030cf (raw 300 212029 0x304504314c3060492423450c71412c414a38610f0d118120a08138138108c1053042513061c31460451030c81030813c60c50c70c204614610f1441460ca2c71431c20450483012041852470c504c3022461020c12070c234f1411470c60c308c1060c824d0840870840871821c20482821031431c320904230604f14108720c0c70c210c0833150491862064c20c610b18f0c11821870864030811431c90d44050450420ca0902c13050c31c20450450cc1840c80c70c52823cc0c42063030434881811472ca0870812450491821c33c21061435440c2045052081143285250 (raw 300 208489 0x309218114a0c62031090841431c81c50451c81cf1461062510c12420420c41851c30831c61441820cf1c21840c90c205425308a4431c54023cc1810c30871412060c30c40891020543cc0421030c31860860461430451024c30891c81020433870c50c318910811508328218115864f08a0830c10da1051810c314318150a0861022860d110318f2420c13860481890c40cb04504c0833043051c30c50450c60430812430860ca08d1471441410cf1412ca0ce0461461cb1171050c31c204c0810ce1841433461441410d524308310b10804210914708f18408120c1080420ca (raw 300 204947 0xb1c23c328b10b3c604530604b2410811833c52821051860cc1030c52442c61c50460c20c61810810874440870840871431060c908a14918108a18518305b0872461911812491821c22830c50d03c518d14a2451cb1031412c318730608708108a2c90c92490452471412090c40c61830c818378c4053010840c320f1c80430812011411490420cc0450491418c91c31463451c60810835980c204824118b1c608c18114d0c80431851030c23061110cd0831050457896011441412c304308328f08304224a0cb0430920ca0860461493463861c804f14108325204620d083108 (raw 250 201209 0x31891910c708c04914304908a1851c504e1c31821c504b04314618d08a2490831c51c20c61c81891ce1150c308108304511404e1020450c408328c18204540b0d504e1870921c32cc1080c72032821031890c234204504b48420904920a1820c414c10504504c0c810204318b28218a18504e0d00831030c210b30f1cb0c60c31053420ca20a08d0c61430c41412433c324320f7020c408318f2472451c51141051054890c11851020c905518204908a0c630e0c604918608d143 [])))))))
private def ps24x1x10 : List ℕ := (raw 300 248593 0x1308750d0c20d018228b0492c10833550c21051842422560c908304944108c1830430ce04c0813830451c91413840890c30c618340e04624804504f2c70810cb0d030c2c11412480c70c50c40c90c228318e0451c318528648f08c1811821891842c40813020492c324108910f0840c31430432036451030c20c10c20cc10b0cc48108719554510b0c610528b10e0422831850481860c61932450480cd1850420422880540421c318528504524604824328314618d0874410812c61050c310318524124228314114604e18714c0431440ce0c72460cc1431c608334c083345103 (raw 300 244897 0x308324138138418614328b0422832010cb10205208418218408a2064050451c20c33070c30832821811441861430462180451c51091491c504c08d2070860cf28e1c32031c32c30421c608424504625418708408310624210c20120d0c51050c35820c730609624518a5421c51050481840833c30c90c32824c540c30504914108c1020c43c20c30c730308130510608c04e04205e1831852851830c424b0c72ca2070c61855822461060c50492c904c08310f0c20452831831460460c21060cb0c31051872c90c40c80c40c81c204e0490861051870c32c334c081201182184 (raw 300 241321 0x30450cd0861c21c53cf0c124324524f1020422821051830540460c20d01430421052830c50c41470cc20310510b04308c2832061840c224a14120d2521851081051831c204918b1063840860c90421cb04908324c34308d2060d024528210b3c108310614715008714d0813830c114a38a1830840871461051c61443c91460490c83422823060c10c80c74821c50c72c408330108114720610224418908c0c360108418240b0c10891151824831860c444a20114420414924c0c61030c22833872461831460450c73c50c43c81c51811430451cc1473840cc2ca083045286144 (raw 300 237673 0x218978714904f0c204804e1c51cb1cc2031c91441460c70c20420c40cb2861430cc0421050492d83420420cd1880450433080451c83031c53c40c314328614408304b1c218330714720604314114708108f10318b1060d518308918a1413c824138628e5410d20c22830870860c91c50c750114328c30240204224148b0c60452443081892824050c414a0891c51d404518f34308d0c20d30831842ca1850c13021842c71522471832c90430c50c418b04308c0db0450450421843d10452443051c20480570c40c20450cc1c83070c30871831862460cb11d28b4c8105346195 (raw 300 233713 0x344114604804b1cf1821c21060c50c70c35071440c30c92041460c12060460861c20424c90870842c340614108f1d20c52853451c90c20433861032060452530830491442c120118518718e04b4ce3493810c60832431080451063c518114904804614d08708408424510204918920c10578a1460421812460c810908a0870d20834812c304518310630920124555608d30308714904320318304e18714d2422831471852831891413c504c3051023031050c714318930131160118f08c0480461492851062061c23420460c30874850421d418a5010d110510228b0c708108a (raw 300 229849 0xa1460481890c904528230a2010893c41850c30c40c32c35862040c314708108a38f0420cc0d828834e1022412480c31051812061812431472427840c50c310618b0c408120408918108c0c11860830c12012c11442c31061475c43cb28229b08d18228534620a0c51c211520108418524330904308a0c218330d1410c810308414f04308120a2420c31050c12453cf0c90421c320a0813c60c30c518108714114330304b0c73055863c20c31c21c51051c20c71410840c83462c42ca0c20c714d1491841852410842c30451870830551830840c51860430830430891c32420c1 (raw 250 226313 0x30c708310614318304b0c72ca0c504b0c61872c708138640608f1812074830812d50c10c20436c80493033c620310314604f1880490890ca0841860c61433040831053040932c31c31830c91461d20c51861031824840c81831840c818d2094031850c60451090891083c730314114a1471431020426420421c80cc04511104204224115608d0891c30831c20541812450431444460c430620120114138610528624f1850431880c31830c748c1822830843870c50481c5348303 [])))))))
private def ps24x1x11 : List ℕ := (raw 300 274213 0x310504f2091840811470c20c42462c310614610524618138304b1842541c51032040c33c51032071462462414431023c31c51841820455890c308d20a2c61060c50484022413032090460d214a0cc20120a0891840840c624320418e0462c30491470d14c53c408304504c0891030812462460840c20431460481020c334230f3420451c21cb24f10c14c0492c11433c10992042040c50cd1850431413870860430c53031c22443030d42880450432c114d14484c20f1c20cc2501821860455861441911c50c90cf3090460c51813021091461ce1061851c2048108103146046 (raw 300 270421 0x23030451830c70c21c30c50c928661104308c2830c21c50423460cb04314c18a2011411431810c62450460870c20491431860c31050481030811830830510c10c50451c91430c42423031c50c30430c818905514f0c70cb4052892451023481c21840d779228e0c40c504504314d4433032503840871411830810cb04204224124b1c60840c54020c70813031412030ca38714d1410831841411431c331214310534308108a0c504528650310608918324a0c914628918308910624211e3840833481033831ce0432c604c3050451c308c2440c3141381206102183103384387 (raw 300 266839 0x21841440871891410870c52971c21811460c40d704614304608c0c324318114d0832970c42c15480432031c20462450480c414108d3032012c31861051870c204e0454055431c318b1060c20c628644328c5013032422412460c32134440831030c51020492011501440832862450481c30c21c854604c0c31850c30cc1cc1430461410922820552421c308c1061852413810870c210e0c30690c10c614414c0ca0c31850c71411443d208d2031c20490810cb0430831831842032434c92c41850424890431462850cf04e04504f3931823c40c810308108118511410f08a201 (raw 300 263129 0x55434062540431471442c10d41051c314f0ca2010c21021c51c50ca0c524a1412461431023543420c324c0450c10c331110b3511050450c108940360614c3061810812c61032034c60830490840cb28908a0d20833031062480541020450c738a1441470861810871880450c618d5016c318528528b0c414334524a0810c61825470ce0c70830c42460c204f3050c42490861c210c3110cf5460420cc28b04914c0c11430c31020510cc1c320415014414318124908418b3452861410cb0451c81cc0c80c10cc18218714304344130644c0c708438610c3873081030c3185105 (raw 300 259213 0x21c60840c338a2013022821020c418f08a1470c249204308414414a14108c1c504218f04504810b1cc08408720318304518478b0c33061c32c13c938118308324c2831411470cf08414d18b0511ce0462550861813842451cb1d220420310824a14318f0491471440c30871491812452410cf0c218720408120a2cf2881891c80490810876840d42820420451c524d0ce0c108d0843c34430420c40861c218c1cb10630320904504320a2070831080c32890842c318618318d0810831032c70870c30871820ca20420324a3083c13c51020c31051051e12c13830420c40c9141 (raw 300 255467 0xc0cf30e0492c11470891030831cb0432c118918218454b4c21030c30841881c528c0c308a0c224930414414618310324e30424c0c908330d3090870833031930c20541020c30c60432462c408a1521c92c330a0818c708d4472c31830460cf0c20c310b1861033030c51c338304228204614904b1c810518310504614408f1c210b0c11491812490c30890c60430c91922c31c92450424842c11443d41030c90cc1473813892923c22860921c80450c32820c418c0813060831061880462421031431c608a0c22430c71470c30863030450421842c40810db20a18518f0cc1c5 (raw 250 251663 0x618318120d2431821c608d0831081031861430451020450df1433ca2ca1440c22820454c31860c608a08f3031863450c72c10c30811474410870860c12ca0c21d41860cd2431461c82472032820421053c62822820482431c20c30c10c82491cc0c83db0c418b0d22550c714415314155448c3c40c31431831811413050c31032040861c224f3c11820451c53c90c10841431893431460c118308120114130204c08334c0c33833060430cc0c20c41460c40c30890d50450481c5 [])))))))
private def ps24x1x12 : List ℕ := (raw 22 274529 0x70c81830c940810254a2450421c9386 [])
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem anchor24 : Nat.count Nat.Prime 75391645404 = 3141281383 := by
  have kh0x0 : parts 75391645403 4224 262144 supply24 ps24x0x0 = 246880950 := by decide +kernel
  have kh0x1 : parts 75391645403 4224 262144 supply24 ps24x0x1 = 210102615 := by decide +kernel
  have kh0x2 : parts 75391645403 4224 262144 supply24 ps24x0x2 = 189530436 := by decide +kernel
  have kh0x3 : parts 75391645403 4224 262144 supply24 ps24x0x3 = 423297408 := by decide +kernel
  have kh0x4 : parts 75391645403 4224 262144 supply24 ps24x0x4 = 296895757 := by decide +kernel
  have kh0x5 : parts 75391645403 4224 262144 supply24 ps24x0x5 = 342683055 := by decide +kernel
  have kh0x6 : parts 75391645403 4224 131072 supply24 ps24x0x6 = 232098281 := by decide +kernel
  have kh0x7 : parts 75391645403 4224 131072 supply24 ps24x0x7 = 160248779 := by decide +kernel
  have kh0x8 : parts 75391645403 4224 131072 supply24 ps24x0x8 = 141555232 := by decide +kernel
  have kh0x9 : parts 75391645403 4224 65536 supply24 ps24x0x9 = 106322830 := by decide +kernel
  have kh0x10 : parts 75391645403 4224 65536 supply24 ps24x0x10 = 80646657 := by decide +kernel
  have kh0x11 : parts 75391645403 4224 65536 supply24 ps24x0x11 = 64700870 := by decide +kernel
  have kh0x12 : parts 75391645403 4224 32768 supply24 ps24x0x12 = 61283350 := by decide +kernel
  have kh0x13 : parts 75391645403 4224 32768 supply24 ps24x0x13 = 49088324 := by decide +kernel
  have kh0x14 : parts 75391645403 4224 32768 supply24 ps24x0x14 = 41390619 := by decide +kernel
  have kh0x15 : parts 75391645403 4224 32768 supply24 ps24x0x15 = 35452161 := by decide +kernel
  have kh0x16 : parts 75391645403 4224 32768 supply24 ps24x0x16 = 31182428 := by decide +kernel
  have kh0x17 : parts 75391645403 4224 32768 supply24 ps24x0x17 = 19902479 := by decide +kernel
  have kh0x18 : fastParts 75391645403 supply24 ps24x0x18 = 82486333 := by decide +kernel
  have kh0x19 : fastParts 75391645403 supply24 ps24x0x19 = 57448776 := by decide +kernel
  have kh0x20 : fastParts 75391645403 supply24 ps24x0x20 = 42572727 := by decide +kernel
  have kh0x21 : fastParts 75391645403 supply24 ps24x0x21 = 31944904 := by decide +kernel
  have kh0x22 : fastParts 75391645403 supply24 ps24x0x22 = 24223557 := by decide +kernel
  have kh0x23 : fastParts 75391645403 supply24 ps24x0x23 = 18500834 := by decide +kernel
  have kh0x24 : fastParts 75391645403 supply24 ps24x0x24 = 13649975 := by decide +kernel
  have kh0x25 : fastParts 75391645403 supply24 ps24x0x25 = 9317843 := by decide +kernel
  have kh0x26 : fastParts 75391645403 supply24 ps24x0x26 = 5500186 := by decide +kernel
  have kh0x27 : fastParts 75391645403 supply24 ps24x0x27 = 1718041 := by decide +kernel
  have kh0x28 : fastParts 75391645403 supply24 ps24x0x28 = 3695 := by decide +kernel
  have kh1x0 : summary 75391645403 1 262144 supply24 ps24x1x0 = 577617397 := by decide +kernel
  have kh1x1 : summary 75391645403 1 131072 supply24 ps24x1x1 = 539787444 := by decide +kernel
  have kh1x2 : summary 75391645403 1 65536 supply24 ps24x1x2 = 273008722 := by decide +kernel
  have kh1x3 : summary 75391645403 1 65536 supply24 ps24x1x3 = 183429376 := by decide +kernel
  have kh1x4 : summary 75391645403 1 65536 supply24 ps24x1x4 = 138126162 := by decide +kernel
  have kh1x5 : summary 75391645403 1 65536 supply24 ps24x1x5 = 110675521 := by decide +kernel
  have kh1x6 : summary 75391645403 1 65536 supply24 ps24x1x6 = 92357175 := by decide +kernel
  have kh1x7 : summary 75391645403 1 65536 supply24 ps24x1x7 = 79180092 := by decide +kernel
  have kh1x8 : summary 75391645403 1 65536 supply24 ps24x1x8 = 69247148 := by decide +kernel
  have kh1x9 : summary 75391645403 1 65536 supply24 ps24x1x9 = 61579701 := by decide +kernel
  have kh1x10 : summary 75391645403 1 65536 supply24 ps24x1x10 = 55375937 := by decide +kernel
  have kh1x11 : summary 75391645403 1 65536 supply24 ps24x1x11 = 50299314 := by decide +kernel
  have kh1x12 : summary 75391645403 1 65536 supply24 ps24x1x12 = 515703 := by decide +kernel
  have base : Primes 0 4224 supply24 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g0x0 : Primes 31 37 ps24x0x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x0 : (∑ j ∈ band 31 37, (second 75391645403 4224) j) = 246880950 :=
    sPart base g0x0 (by decide) (by decide) (by decide) (by decide) kh0x0
  have g0x1 : Primes 37 41 ps24x0x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x1 : (∑ j ∈ band 37 41, (second 75391645403 4224) j) = 210102615 :=
    sPart base g0x1 (by decide) (by decide) (by decide) (by decide) kh0x1
  have mh0x1 : (∑ j ∈ band 31 41, (second 75391645403 4224) j) = 456983565 :=
    combine (second 75391645403 4224) (by decide) (by decide) h0x0 h0x1
  have g0x2 : Primes 41 43 ps24x0x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x2 : (∑ j ∈ band 41 43, (second 75391645403 4224) j) = 189530436 :=
    sPart base g0x2 (by decide) (by decide) (by decide) (by decide) kh0x2
  have mh0x2 : (∑ j ∈ band 31 43, (second 75391645403 4224) j) = 646514001 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x1 h0x2
  have g0x3 : Primes 43 59 ps24x0x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x3 : (∑ j ∈ band 43 59, (second 75391645403 4224) j) = 423297408 :=
    sPart base g0x3 (by decide) (by decide) (by decide) (by decide) kh0x3
  have mh0x3 : (∑ j ∈ band 31 59, (second 75391645403 4224) j) = 1069811409 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x2 h0x3
  have g0x4 : Primes 59 71 ps24x0x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x4 : (∑ j ∈ band 59 71, (second 75391645403 4224) j) = 296895757 :=
    sPart base g0x4 (by decide) (by decide) (by decide) (by decide) kh0x4
  have mh0x4 : (∑ j ∈ band 31 71, (second 75391645403 4224) j) = 1366707166 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x3 h0x4
  have g0x5 : Primes 71 97 ps24x0x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x5 : (∑ j ∈ band 71 97, (second 75391645403 4224) j) = 342683055 :=
    sPart base g0x5 (by decide) (by decide) (by decide) (by decide) kh0x5
  have mh0x5 : (∑ j ∈ band 31 97, (second 75391645403 4224) j) = 1709390221 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x4 h0x5
  have g0x6 : Primes 97 113 ps24x0x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x6 : (∑ j ∈ band 97 113, (second 75391645403 4224) j) = 232098281 :=
    sPart base g0x6 (by decide) (by decide) (by decide) (by decide) kh0x6
  have mh0x6 : (∑ j ∈ band 31 113, (second 75391645403 4224) j) = 1941488502 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x5 h0x6
  have g0x7 : Primes 113 149 ps24x0x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x7 : (∑ j ∈ band 113 149, (second 75391645403 4224) j) = 160248779 :=
    sPart base g0x7 (by decide) (by decide) (by decide) (by decide) kh0x7
  have mh0x7 : (∑ j ∈ band 31 149, (second 75391645403 4224) j) = 2101737281 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x6 h0x7
  have g0x8 : Primes 149 179 ps24x0x8 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x8 : (∑ j ∈ band 149 179, (second 75391645403 4224) j) = 141555232 :=
    sPart base g0x8 (by decide) (by decide) (by decide) (by decide) kh0x8
  have mh0x8 : (∑ j ∈ band 31 179, (second 75391645403 4224) j) = 2243292513 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x7 h0x8
  have g0x9 : Primes 179 211 ps24x0x9 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x9 : (∑ j ∈ band 179 211, (second 75391645403 4224) j) = 106322830 :=
    sPart base g0x9 (by decide) (by decide) (by decide) (by decide) kh0x9
  have mh0x9 : (∑ j ∈ band 31 211, (second 75391645403 4224) j) = 2349615343 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x8 h0x9
  have g0x10 : Primes 211 241 ps24x0x10 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x10 : (∑ j ∈ band 211 241, (second 75391645403 4224) j) = 80646657 :=
    sPart base g0x10 (by decide) (by decide) (by decide) (by decide) kh0x10
  have mh0x10 : (∑ j ∈ band 31 241, (second 75391645403 4224) j) = 2430262000 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x9 h0x10
  have g0x11 : Primes 241 277 ps24x0x11 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x11 : (∑ j ∈ band 241 277, (second 75391645403 4224) j) = 64700870 :=
    sPart base g0x11 (by decide) (by decide) (by decide) (by decide) kh0x11
  have mh0x11 : (∑ j ∈ band 31 277, (second 75391645403 4224) j) = 2494962870 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x10 h0x11
  have g0x12 : Primes 277 317 ps24x0x12 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x12 : (∑ j ∈ band 277 317, (second 75391645403 4224) j) = 61283350 :=
    sPart base g0x12 (by decide) (by decide) (by decide) (by decide) kh0x12
  have mh0x12 : (∑ j ∈ band 31 317, (second 75391645403 4224) j) = 2556246220 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x11 h0x12
  have g0x13 : Primes 317 367 ps24x0x13 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x13 : (∑ j ∈ band 317 367, (second 75391645403 4224) j) = 49088324 :=
    sPart base g0x13 (by decide) (by decide) (by decide) (by decide) kh0x13
  have mh0x13 : (∑ j ∈ band 31 367, (second 75391645403 4224) j) = 2605334544 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x12 h0x13
  have g0x14 : Primes 367 409 ps24x0x14 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x14 : (∑ j ∈ band 367 409, (second 75391645403 4224) j) = 41390619 :=
    sPart base g0x14 (by decide) (by decide) (by decide) (by decide) kh0x14
  have mh0x14 : (∑ j ∈ band 31 409, (second 75391645403 4224) j) = 2646725163 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x13 h0x14
  have g0x15 : Primes 409 449 ps24x0x15 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x15 : (∑ j ∈ band 409 449, (second 75391645403 4224) j) = 35452161 :=
    sPart base g0x15 (by decide) (by decide) (by decide) (by decide) kh0x15
  have mh0x15 : (∑ j ∈ band 31 449, (second 75391645403 4224) j) = 2682177324 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x14 h0x15
  have g0x16 : Primes 449 491 ps24x0x16 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x16 : (∑ j ∈ band 449 491, (second 75391645403 4224) j) = 31182428 :=
    sPart base g0x16 (by decide) (by decide) (by decide) (by decide) kh0x16
  have mh0x16 : (∑ j ∈ band 31 491, (second 75391645403 4224) j) = 2713359752 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x15 h0x16
  have g0x17 : Primes 491 523 ps24x0x17 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x17 : (∑ j ∈ band 491 523, (second 75391645403 4224) j) = 19902479 :=
    sPart base g0x17 (by decide) (by decide) (by decide) (by decide) kh0x17
  have mh0x17 : (∑ j ∈ band 31 523, (second 75391645403 4224) j) = 2733262231 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x16 h0x17
  have g0x18 : Primes 523 701 ps24x0x18 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x18 : (∑ j ∈ band 523 701, (second 75391645403 4224) j) = 82486333 :=
    qPart base g0x18 (by decide) (by decide) (by decide) (by decide) kh0x18
  have mh0x18 : (∑ j ∈ band 31 701, (second 75391645403 4224) j) = 2815748564 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x17 h0x18
  have g0x19 : Primes 701 887 ps24x0x19 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x19 : (∑ j ∈ band 701 887, (second 75391645403 4224) j) = 57448776 :=
    qPart base g0x19 (by decide) (by decide) (by decide) (by decide) kh0x19
  have mh0x19 : (∑ j ∈ band 31 887, (second 75391645403 4224) j) = 2873197340 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x18 h0x19
  have g0x20 : Primes 887 1097 ps24x0x20 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x20 : (∑ j ∈ band 887 1097, (second 75391645403 4224) j) = 42572727 :=
    qPart base g0x20 (by decide) (by decide) (by decide) (by decide) kh0x20
  have mh0x20 : (∑ j ∈ band 31 1097, (second 75391645403 4224) j) = 2915770067 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x19 h0x20
  have g0x21 : Primes 1097 1321 ps24x0x21 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x21 : (∑ j ∈ band 1097 1321, (second 75391645403 4224) j) = 31944904 :=
    qPart base g0x21 (by decide) (by decide) (by decide) (by decide) kh0x21
  have mh0x21 : (∑ j ∈ band 31 1321, (second 75391645403 4224) j) = 2947714971 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x20 h0x21
  have g0x22 : Primes 1321 1597 ps24x0x22 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x22 : (∑ j ∈ band 1321 1597, (second 75391645403 4224) j) = 24223557 :=
    qPart base g0x22 (by decide) (by decide) (by decide) (by decide) kh0x22
  have mh0x22 : (∑ j ∈ band 31 1597, (second 75391645403 4224) j) = 2971938528 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x21 h0x22
  have g0x23 : Primes 1597 1889 ps24x0x23 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x23 : (∑ j ∈ band 1597 1889, (second 75391645403 4224) j) = 18500834 :=
    qPart base g0x23 (by decide) (by decide) (by decide) (by decide) kh0x23
  have mh0x23 : (∑ j ∈ band 31 1889, (second 75391645403 4224) j) = 2990439362 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x22 h0x23
  have g0x24 : Primes 1889 2251 ps24x0x24 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x24 : (∑ j ∈ band 1889 2251, (second 75391645403 4224) j) = 13649975 :=
    qPart base g0x24 (by decide) (by decide) (by decide) (by decide) kh0x24
  have mh0x24 : (∑ j ∈ band 31 2251, (second 75391645403 4224) j) = 3004089337 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x23 h0x24
  have g0x25 : Primes 2251 2677 ps24x0x25 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x25 : (∑ j ∈ band 2251 2677, (second 75391645403 4224) j) = 9317843 :=
    qPart base g0x25 (by decide) (by decide) (by decide) (by decide) kh0x25
  have mh0x25 : (∑ j ∈ band 31 2677, (second 75391645403 4224) j) = 3013407180 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x24 h0x25
  have g0x26 : Primes 2677 3221 ps24x0x26 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x26 : (∑ j ∈ band 2677 3221, (second 75391645403 4224) j) = 5500186 :=
    qPart base g0x26 (by decide) (by decide) (by decide) (by decide) kh0x26
  have mh0x26 : (∑ j ∈ band 31 3221, (second 75391645403 4224) j) = 3018907366 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x25 h0x26
  have g0x27 : Primes 3221 4079 ps24x0x27 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x27 : (∑ j ∈ band 3221 4079, (second 75391645403 4224) j) = 1718041 :=
    qPart base g0x27 (by decide) (by decide) (by decide) (by decide) kh0x27
  have mh0x27 : (∑ j ∈ band 31 4079, (second 75391645403 4224) j) = 3020625407 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x26 h0x27
  have g0x28 : Primes 4079 4224 ps24x0x28 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0x28 : (∑ j ∈ band 4079 4224, (second 75391645403 4224) j) = 3695 :=
    qPart base g0x28 (by decide) (by decide) (by decide) (by decide) kh0x28
  have mh0x28 : (∑ j ∈ band 31 4224, (second 75391645403 4224) j) = 3020629102 :=
    combine (second 75391645403 4224) (by decide) (by decide) mh0x27 h0x28
  have g1x0 : Primes 4224 11923 ps24x1x0 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x0 : (∑ j ∈ band 4224 11923, (fun p => phi 4224 (75391645403/p)) j) = 577617397 :=
    sumPart base g1x0 (by decide) (by decide) (by decide) kh1x0
  have g1x1 : Primes 11923 32411 ps24x1x1 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x1 : (∑ j ∈ band 11923 32411, (fun p => phi 4224 (75391645403/p)) j) = 539787444 :=
    sumPart base g1x1 (by decide) (by decide) (by decide) kh1x1
  have mh1x1 : (∑ j ∈ band 4224 32411, (fun p => phi 4224 (75391645403/p)) j) = 1117404841 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) h1x0 h1x1
  have g1x2 : Primes 32411 54347 ps24x1x2 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x2 : (∑ j ∈ band 32411 54347, (fun p => phi 4224 (75391645403/p)) j) = 273008722 :=
    sumPart base g1x2 (by decide) (by decide) (by decide) kh1x2
  have mh1x2 : (∑ j ∈ band 4224 54347, (fun p => phi 4224 (75391645403/p)) j) = 1390413563 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x1 h1x2
  have g1x3 : Primes 54347 77137 ps24x1x3 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x3 : (∑ j ∈ band 54347 77137, (fun p => phi 4224 (75391645403/p)) j) = 183429376 :=
    sumPart base g1x3 (by decide) (by decide) (by decide) kh1x3
  have mh1x3 : (∑ j ∈ band 4224 77137, (fun p => phi 4224 (75391645403/p)) j) = 1573842939 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x2 h1x3
  have g1x4 : Primes 77137 100447 ps24x1x4 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x4 : (∑ j ∈ band 77137 100447, (fun p => phi 4224 (75391645403/p)) j) = 138126162 :=
    sumPart base g1x4 (by decide) (by decide) (by decide) kh1x4
  have mh1x4 : (∑ j ∈ band 4224 100447, (fun p => phi 4224 (75391645403/p)) j) = 1711969101 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x3 h1x4
  have g1x5 : Primes 100447 124337 ps24x1x5 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x5 : (∑ j ∈ band 100447 124337, (fun p => phi 4224 (75391645403/p)) j) = 110675521 :=
    sumPart base g1x5 (by decide) (by decide) (by decide) kh1x5
  have mh1x5 : (∑ j ∈ band 4224 124337, (fun p => phi 4224 (75391645403/p)) j) = 1822644622 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x4 h1x5
  have g1x6 : Primes 124337 148669 ps24x1x6 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x6 : (∑ j ∈ band 124337 148669, (fun p => phi 4224 (75391645403/p)) j) = 92357175 :=
    sumPart base g1x6 (by decide) (by decide) (by decide) kh1x6
  have mh1x6 : (∑ j ∈ band 4224 148669, (fun p => phi 4224 (75391645403/p)) j) = 1915001797 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x5 h1x6
  have g1x7 : Primes 148669 173293 ps24x1x7 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x7 : (∑ j ∈ band 148669 173293, (fun p => phi 4224 (75391645403/p)) j) = 79180092 :=
    sumPart base g1x7 (by decide) (by decide) (by decide) kh1x7
  have mh1x7 : (∑ j ∈ band 4224 173293, (fun p => phi 4224 (75391645403/p)) j) = 1994181889 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x6 h1x7
  have g1x8 : Primes 173293 198083 ps24x1x8 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x8 : (∑ j ∈ band 173293 198083, (fun p => phi 4224 (75391645403/p)) j) = 69247148 :=
    sumPart base g1x8 (by decide) (by decide) (by decide) kh1x8
  have mh1x8 : (∑ j ∈ band 4224 198083, (fun p => phi 4224 (75391645403/p)) j) = 2063429037 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x7 h1x8
  have g1x9 : Primes 198083 223243 ps24x1x9 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x9 : (∑ j ∈ band 198083 223243, (fun p => phi 4224 (75391645403/p)) j) = 61579701 :=
    sumPart base g1x9 (by decide) (by decide) (by decide) kh1x9
  have mh1x9 : (∑ j ∈ band 4224 223243, (fun p => phi 4224 (75391645403/p)) j) = 2125008738 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x8 h1x9
  have g1x10 : Primes 223243 248593 ps24x1x10 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x10 : (∑ j ∈ band 223243 248593, (fun p => phi 4224 (75391645403/p)) j) = 55375937 :=
    sumPart base g1x10 (by decide) (by decide) (by decide) kh1x10
  have mh1x10 : (∑ j ∈ band 4224 248593, (fun p => phi 4224 (75391645403/p)) j) = 2180384675 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x9 h1x10
  have g1x11 : Primes 248593 274213 ps24x1x11 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x11 : (∑ j ∈ band 248593 274213, (fun p => phi 4224 (75391645403/p)) j) = 50299314 :=
    sumPart base g1x11 (by decide) (by decide) (by decide) kh1x11
  have mh1x11 : (∑ j ∈ band 4224 274213, (fun p => phi 4224 (75391645403/p)) j) = 2230683989 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x10 h1x11
  have g1x12 : Primes 274213 274575 ps24x1x12 := fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1x12 : (∑ j ∈ band 274213 274575, (fun p => phi 4224 (75391645403/p)) j) = 515703 :=
    sumPart base g1x12 (by decide) (by decide) (by decide) kh1x12
  have mh1x12 : (∑ j ∈ band 4224 274575, (fun p => phi 4224 (75391645403/p)) j) = 2231199692 :=
    combine (fun p => phi 4224 (75391645403/p)) (by decide) (by decide) mh1x11 h1x12
  have term : first 75391645403 (below supply24 31 4224) = 9446230555 := by decide +kernel
  have v : phi 4224 75391645403 = 5098173745 :=
    full_phi base le_rfl (by decide) term (show short31 75391645403 = 11523775198 by decide +kernel) mh0x28 (by decide)
  exact integral (x:=75391645403) (z:=274575) (a:=578) (u:=23422) (r:=3141281383)
    (by decide) (by decide) (by decide) (by decide) (by decide) base v
    (by decide +kernel) (by decide +kernel) (by decide) mh1x12 (by decide)

private def d19_0 : List ℕ := (marked 261 1669 0x420420420c10c20420c30430810c20c40810810870830450430c20c30450420461820420c11430c30430811470810870c50420c40c30831021050450430831020421840840831812431430c10c50c30430c20461410830c11820c41441440c30840c21021c518114108114708108708108a0841440830c70830c40c60830450431411410c90810830c40c32c11441430c41820c30431852410830430810860434430c42451c20420c40810c61410810831861060c20c40840870830420c10c5283081 [])
private def a0 := d19_0
private def ds19 := a0
private def d20_1 : List ℕ := (marked 300 19037 0xd3020420421c20c31081815420423030c12421c33891c314604318f0c20c31c204c0830cd1490c40c33c21860480430862410c23460c608c3060c118e1020c60490c20c32880430c91430421030cc2031050c72c42030460812c42510432420c31051090c20421080461832420c30c10c614a1890830480451c23c114604c0c81050462c30482850461891460c11410c524118308304c38108114120610b0430811432861441830c30890421890460c20481861c21090861c30c210308a1851c20480463c20cc28c1441851831860c42070c20d22853c604204e1870cb102243 (marked 300 16001 0x40840c308f0451841443031821c20c138720118308a1430c31051871472071470c80c40c82850430810860450432c30422441442c11491c204224108310504f08f0450490890c714108a4830831c22851cb0c13c61490421c32c90460c21021031411891472070830c10c204e04e0c10831c21872070831030830c31021021c81030861080451020cd0c51020c61cf0872c41820c41431c50c11461870c32450c42420c10c50451030c50491411820c41461c60841430ca0872071441460490c61460420460c21025820420451830c70830c31034890830460c30c21cb181245 (marked 300 13147 0x51050420c718b10e0422820421c518118804e10b1020c31c21060c308a0890460c20c72451054031430c10c80c118338114420310314c2850450460832820462450450422883421030860c41860c210b0481c50c61870c22821830430c810b04e10308a08630a0841412011864410831830c40c20433022850c31c20c30460c50450ca08d0810cb04c0830420cc0c40814431081811411431021062c31c23420461440841821c32031020c31031460430c81030c61410c90830c31891031442421c32451051810c61920831020c10891831030c22410813020c31cf0c20c60ca (marked 300 10301 0x11821c90832821030840870c21c60813c23030c61870c20422431840c218118f2010cb1c31460c10841430cc1c30841891411410832830870810870c63050c41413c20c11821c344610314108a1442011470811832031021020c40c31830830c424228218114304518108a0cf0c210518304e0430812060431443060c90c21c30861031820c60c60482820452440870810cb0c70c314304504204b0420c31831c51831024871830830460c62011442c11830832411830861031820c60c11860870c80c11442434413812c30451810c210b0c114408310218918a0830c4081206 (marked 300 7583 0x10870c30830450481842420c60430c33831c21051062420423060c12030c714708f0c30c40c20460c20432c304224108604308d0c30841502010c20420451c30841432820433c21050c31031820c10c20c11412032821873832822440c20c70c314114610504510614c0421030842450c30431460450c30c40c50c10c30c510c0cb04908414f1090811430430891062480c11831411410c51c230120114114a0810842030c11881020cf0450430830c40c218310608718530318304b1091431c20431440c20cf1c504614120124c2432090c12420c11441430c4083045046083 (marked 300 4957 0x40c23491440830432c60481021871410840c30810831020431411440871460430812070831030891050c31051870830c13811440870841831820ca14120d0811830860c40842c108118e0430c30830460860450480480ca2040810812c41831410830431411850451c30831030c81810870c21051030cb0c11470832411470811470842420c108304608a2c60420c30432c10c80c60431880420c708124c1430450450450c114114310f1411440c52431860490c20c32411470c20423011832040c32480420c10c31431862410c22443020420c11821cf1431870c5181083103 (marked 100 2447 0x20451811440c30c90c20461461081c30810811460c32412012c31030810840c50451c50c60420451812010c20451093020c42010842010840c308604b0c10c20c70c20430831830c7083 [])))))))
private def a1 := d20_1 ++ a0
private def d20_2 : List ℕ := (marked 300 37663 0x34430460832490480c310314910510504224d18b04204b0c31c80ca1460495423010c51810c51020c618408318f2833031460452830c21871491840c608714118f2011830810833422410831db0da0480c318d0810cb0c11860c524118614918310314310204228c0c31471412c31c53422441861460c42031030cb0452850d62431410831c23420461440841821842c40c52430c40c60842451831810c20481861c51c31460460c20c118234324314304914408d14a0c82861441412032852823c108420124204314918724320a0c21030831841411830810c5048187143103 (marked 300 34537 0x21c50422831490ca20310308a18b04204614904b0c93c11471442190c51051832412c30420c40c314904b0481c50c11852821c30920420c60421c60c20c10c22850450c604c1860c308c0423010c20c42030451870d10c70c204f2c408310204e04308d24b0432030481811820c31c50c41822411442030cf04524114408418c5011850c60460810832471830873c21051031491021c80c40830450460810831020d03051091410c50422431812012c30c424224610308a0cf2c60432427c20460c504618e0421cb0c10c31470811431051c50c118b2441491811821811410c9 (marked 300 31511 0x12420c42072031c22820c11460431830c21810c21831020432450c41832c10c62421c308a0c810210b1060c320624f1020420cd08730b0c10c50c70c31850c11851842491431080c310828204504518310314a1493420cf04210318624210b0c11910c918304e1c81c21c60830c14820ca18c0cb0482461890430c30831c204b1060c50c41891831412c70c30890ca2c118c0892412c10861061470812484c30c31850c61030831cf0c510b0c418504504314114624a0c210b0c33c31c31860c50453c12040810c90810c23421031410831020cf1810c308a2c40810a410210b (marked 300 28403 0x11890831050c92411881030830c168708a2010831810c61830871430c71472040c60842c30492c30490c81c50c60430842462010870841863c81020432c61050c30c70c91460450423421840891051c80c31050c40c614a1440863490862433c31032c60420c30450420c30432c90c91841831460480450452432820432c30c90c71880430c21c60812484860c738118318308120f10c0cf1412420c610b0432c90450453c13831c80ca2010c24020420c11820c31810c20c40c228240510804b0420c40c81c224408a0c618314114118e1890491441580420c414114f0520c5 (marked 300 25303 0x61810810841824832411850c63040c320604914a1410c90815030480421091460c114408318114910308a0834830450cc0c720324114a1440c20c11411820421050c62471881032040810c93091460421c50c30c91813891c81873062c30451020421c60c20c708108f0c10c504f2c10831030c81860c40813060831030c504318e1c30861031820c70c61430c40c30810841821c914120328314408f48610b1810c62030c12423421091441431c228b24610e1830c40c63081c21c60c518a0c210918914108a1470830453090422881c51c30832831430460cf1440c20c4501 (marked 300 22229 0x140c10c21870810810840c50c30430c31833050450c60c31c30da2831411441461810c21c81060cb0451032c12c31051860450c60421c50432421842460c30830c708118608324918120610914d0831030c20452820c408a14144108c0461850c118f0c620604b2461c50461820420c604824150420310504224414418224124504204210e0432c60c72420c40c31440812450ca2c40cf0810890cf0421030831874470c20430870810ce0420c414114114108f0461852461c50460c50c71821c22411440841462491032481c30c51c20c11860830c60480460c21c3081189092 (marked 27 19319 0x2420c10d1241203241302043183185103206105 [])))))))
private def a2 := d20_2 ++ a1
private def ds20 := a2
private def d21_3 : List ℕ := (marked 300 58169 0x418e0430860cc0c414a2043c30c20451c31502c904204210b10918e0481891c52460d01470c50450432c10831050c70c218f3030c40c20420c40c32c91020490c204824a1430cf0463830c304614424908424504e0451c204f18b3451031442070c31470c20451810c510204534b0c118908d0841431c50490c52830c23010840c81c82410860450431850c32830834c20c61c21841461840831c50c60452412451050460873812012431431081cf14a0c53013811880c44821021c61441820c40831cb1030811432851030cb2412032823421cb1c21831020c3345049242048 (marked 300 54983 0xb0c13890491431c50451c31412c310320610b0421c918330314118b2432831470810c62c71820c42c114611404314409528240614318604510308408d24210e0c90c60450c31c518730308a2c12420c60482470c30831090873c224414108418218904614120408f0433811412451c234324228308424218d30228b0492c10860430c30831c23060c904638708310b0c624408a0c20c124308618438310504c18530414a18318608718c4491050c91021081c30833010c20c12030ca3020421c22410c60870812480c30482830cf0840cc2030c418f08924408d1412c41470c2 (marked 300 51683 0x20c304b1090891023011860816812430831810c61440813050450460c95032880460c51810831c618b0c40812091810c80c10c218f10804914c04330204b0480431822440870893030431411530c51c30cc0811881c81810c53420460c21841852431ce0431410874410cb0451c20481050c41440830480c324f1c308f0451c22851021090870c23030c92414831471820c13c30810ce2822863082461c30864060c51050c90481c32c318124210f1821811532c10870c63020421c614120328228b18108118b3030c10c20c11461830432040c22461870860c40c90c51870c2 (marked 300 48497 0x34871822440871411440812481871470c35450c32851060862411472452440c21c314f1c30c21930810831061432436430831841500cb04518904308f1030c914108628510c1410cb0c12451813c918e0430831c318510218d1440c80452470c20c72010c218a08a0831814820c11412c40c518624731208a3050c138324408310308118e2472072451030830c42c60452430491411852500c20c31030c52831851051c31470812c90450422820510460c50452431c618b1032031021831024830ca30318914114d0c810308c24418614918130218918714108c187143043083 (marked 300 45181 0x81c204228914114318f1091850430c21860421893011431081031851c31830c204c0831030810831c210530c1810c62cf0432450c31020431441431080c70c230414118309204b0c40c51031851c50c91811823451c82442461832073051842c30457830421081c50cc0c624c04f0811831410870c804510b2830900c90810810846872c12ca1441410c21c20ca08304618318804614408304e1841460421ce1030810830467431c504339008f1030831860420c31c810f0811440c20cd0860452461890421841852821081840c81051870c210608a0d41080d204308304b241 (marked 300 41981 0x31850c32461c204528318320d0890424051030830c70c90812451051050420c11551060832412040811471852821054c20c114a1460c63460843840843031440c818414610b0c11410c50c31030873842091020ca0890c130c0c31860812c114310608a2430863030db10308d4820423461820c31061411882431031891416c20453c61021081c60c20c60c10871821c33030c51862890c32040832824021c50431880420c60451030811470c31894441433030451813c51c61880c30490833c70830c10c20c70c210518340510b0450cc1023c30462040c20c42070c3081146 (marked 100 38821 0x10c93d10481812480c41441441560c308a0810873840c81cf0cf0871430c408918304b1840c608708304224a0c84c80420c15151c20c13050c12451812010c80c4081143105049204189 [])))))))
private def a3 := d21_3 ++ a2
private def d21_4 : List ℕ := (marked 300 61703 0x604510314604504c08f3430c90c32c11493422440c31880c42031080557440830421080ca0861831811410cb0450c40c51c30c224414420714114118308a1446841430451050c310504b0420c708130608d2420c73c308304b1020c12c31080c708324418318c3c811110b0c71491c21840920c30450422830c51830541033830462423070c314a1472072031120861831991830830c40c50450491472040c22820450c72454c52411411820421c31445032821840d110b1061412151842c42c40d10430870c804b0c430b0c11820c70843020c304b2830870830c40c50c40c8 (marked 19 58369 0x2420c40831810c339308420d081 []))
private def a4 := d21_4 ++ a3
private def ds21 := a4
private def d22_5 : List ℕ := (marked 300 83023 0x1d1843050420c31810870c32060424023030c41412c918a0cf08f0c10870c21c80461410c61850c42c41860c80c928b2412c12012c714a15008414304b0c604308108718c1411880420c70c51812074460430c308a14d1860810841410812c30c708918d0c51080422850d50450c43060c20c604e1062490d71050c70810c20d51051050490831860422851861023492c40c81c80491410c31470813c20421050c11880dc1411851060c21c504210308a0c62c34050451870ce4830c11820c310b0491410c22851020c724354b04204e0422430c318130548304614d3092030c7 (marked 300 79697 0xf14c04510824124b1050c31c210908124924308c2412030c92882821c308a24504314c0453030cc0c604e1870c31832c618448218708a1463010831810811463432040841440d104620c0c11412421032030430c308708a0c228318b0c11460430841821c61470863451c23433c224910320414714414a2ca2012430830c604534210924324308330329134504e1841460432c11880430c51c82830930c50c42150430830c31c81c228504210914648115510228c2042c31020432c30c43811491c30891051c21841461c20461820c93c64c3185049146102103081306242042 (marked 300 76289 0x40c60831c228608324108904818f0c31141180c82471832422850431443c218a0c60c34430c90c41460c414108c0c42c30460c51833031c64823011441431c540210518d2420ca08a0c80c13c60c504314610204314634b1030870c33c20c70813810cb10224924118308a1430c71460463d11840c204504818114424c0c21870840870830ca0c21096810861024c234c2060c11862010c30861c81062480c41431c518114108c0d53041430c30460870c33830451860ca0831c20461463031030c23062881cf24308d1820c10c204e1140451022832450425832460c20c12c3 (marked 300 72911 0x318e04b04218f1830421c50492c62411494030810c528614318a1830812012031c204804320310210b24418210330b0c118f0c518304b0c11832c418b0450c91810c624308a2c418c20714f2410c21c50461460c12060431850450c118620a14610f14708310308a24c08610204c0cc1410830430c308c0451810c510314904308a3051811833024872042c31020432ca2062411880c31831810c61442040c81060830ca1860832821811410cf2c30424c504204b04804314a0cc0861c609314f0c11860833c70842520832820461410c51831840c33023ca0d21411830840c2 (marked 300 69677 0x102c448308604608328524910308c1051c30841880480c42061c53c70861060c50463831862850451c30cf0841820451c23491850c40860cc2441411821860c12c10811881c504825008328b1050450c10870cc08408318610314610504518318628e2851c51050c10870c31831851c51c81053420430870831840cf2460c62061813831c54810831062c904f24b2891530c204c0830c11431c51023072072c32851c21860481030c90831cb0c15480450c10831052883c41441413c30d21442030463810832460c414109908a08f1020c604c0842430831050420542523cf108 (marked 300 66221 0x90c114f04504205404e1030c90c51c224f24118f0cf0891810870c50c40c51810c61412422820c70c32c30c42491411410c20c62411440890430c31441432461060c20c72011820d30c320a38a1430c708d0871491ce0421c804e0c40d11022412040d410908f0c604f0c51d41c50461440840c33810861c810f20904524340224304614904314724e0c420108a1442450451020c60ca0810c228534914124320708d0871461c30c21c504f24b0480421030c80431851060870832851810c30811413c818a2420c108420724b0c12c30c90454840832821831c204e30408318f (marked 100 62897 0x30cb0cc40324324510f2432060c60430861032c40c21c524a1410c204e2411430c31d43010841822824092034840c20c70833431472450c31c50c31c33021cb10614418914910c14408c [])))))))
private def a5 := d22_5 ++ a4
private def d22_6 : List ℕ := (marked 300 101399 0x21890c31cb04330314c28b0c748e0c40cc0c638124204228b1050490841471431030c62061c524114c3031812c328b0421810d20cb0c13862410870c20450480451031491831c20c918d0831c314604204530415014414304918e3c12420c70c210b10f24534204b10210308d0862890c61490420c118e0ca0c81030c20ca18308a0c80d014904620c0c41910ca2c12070c21c330f08418320a1470812060451033c61471441430421c504540908438a08a0c23c40cb2460451832436c31c20c31cc0c61460cc1891090810812c41411851c30811970c30430cf1440c60870c8 (marked 300 97919 0x33c80450421811851c314438148320708a3030840891021c20c13081c234804540308318348418204210308a1853060461431810c90830c310c0c518f1c51060c518124308408c2821051841880c70840896430c20c40c53450c11411434c608414a0c30c91411880461823450ca2541841460491850453420c61023c304320c3091861030841440c22853423030465490c23433830451030c510504b0422820d21c228b0c70c51020421c94442c714c0c11410c534914930904c50108304314d0c618309204518c0421050c108c0424812c7309543141308181081141144092 (marked 300 94463 0x504504308a1433c40c308f1030c32d20421030c21c614a08108f0c72063c108310f1444491842ca08714a0c20451c234348624210308304e0c330414d0cc0843052820451c80430c20c424e1c32070c20c310204218118318e0431851c25831411863c21810c51811411431050c72040c614114418524408108d0cb0c714304e0c45c30c90c310314904318914418f14114108324108a1820c44430cc18448804308108328330204224a0cb11724120a2c130b04830a2010841411470842421021c504c2040c828504308f0484031853041892011830860c138904b0c30c10c8 (marked 300 91127 0xb10210308904908420d08310b2881020cc0c71880460871410862501473065044461c22413862831415091c60920c12c31c53150480511030810875041833090830430810813051030c51c32091c93020c31022850c60460870c30c21c84870c21c20cc1022851c64441430c31c21c60c52471460c10c338108c0c10842032820450451200c41821c614118314930304510320a0870c318308304210b0c40812091c32c71470830421c51842041443140c60432420423c13c21091860810874882411850c62412430cb2530c52411440c83070c20c720c0c61061475c12012c3 (marked 300 87643 0x51084840c204e04e1811431c50c30c40c21c908318114910f5012420c72430860c60c714d0c80483c11415433870c50462460c51862830811431861c64430461431030864c314904e04318f2011440812093420c424b0ca0831810c60890c12c61032093c63011410c30834870cb05d1060c50541033810870c32451021c210f0831030c90810871891410860451051c52461031471442c10cb1831063816060891051c51c218f3031030846c204518414618904c0842c628218118804e04330504e0422821831c20c72cc2821c30c53c41490430c80430c204c0813050c1141 (marked 102 84223 0x60840c608420a50d08604308114714108d18e0483431410c50c40c30c518329428204818318408904614d1880493060872ca1471822461051833c708c0cf0c30432d00c20c3288045106141 []))))))
private def a6 := d22_6 ++ a5
private def ds22 := a6
private def d23_7 : List ℕ := (marked 300 123551 0x94830871831471473c314328624b1840c21870953c43860c30c414a1822431c50c60490842011470864030c30870861031851050451020423ca0830c30492c108754818318114450f1021842421030c50c10c50453092410c32090c40c81080c318304620118504230d14714348c05b1472032861431811823421c50c10830450481892472012433810811462860830ca2c108a20c0420c15430890c61020432433022490450540453c424b04510818f1030c518304908f1051c20c43c314724524310b10320d2c60c41852852890862500812420c61030c510b1810c21c5282 (marked 300 120097 0x172432430491861435410c32040c82472c41820422831461023031c204524f1051033c23011431c804510518d18504b1050483070830db04210318504b1035013081810cb04318308a0c31431051812c30453420431460ca2c70811415420c40c228644a2030492c10ce0420c708a5c91021c61411833020c42d21c32c60c720118e10210308910b1020cf1812461891890c20420c70920db0c31051870811410cb04e1c308448308330c04204615308d38114954714a2010c30cb2831432820460c504504b1c51860451c608708414124614f043305105045243303049141183 (marked 300 116579 0x30890c31060810830430810862821c35c45011880421050512881cb10218c04914c3c13053510421091412010871852436040831861c50c31c318624504c0c20c330f1c20cd0810870843c51022461051ce0cf1902030c40db0c90c80c11823010c504510504b3c31021021080452431c630318638d0cc0860c14820c62890c20c90452891461c614a2c10c50430830c90522c43c504e1c53031052440811490ca0c81d10c41430c30430811470861031820c118204210504e04f2010cb2470d51410c32452441460454c21c60831d21851061433061c308714610830108114f (marked 300 113081 0x908328608310614124b0455822854c21c61411410811471440c314324324d3c32061020c748540b4c608714408414a14120a7860c22490461413031470c20421031430c70c60c23cf2412422433c30c13872012451020420c31022441940460c24c60c50432034c22831413050c13c80c708335224210230a0810861860d30860c61870860c43cc1412480c304510b0c10871430c12ca0cf0831c228b18f0c12450c41441471492440c51c20c10842450430cc08304518144334f2ca0d22060420c318124b1c330264804620610c18824c1020c10c61881891c3081086045189 (marked 300 109517 0x31810d12430490c204c2460811830c21811491030832431c31431050511cf0c20583810c51840810c61830890c61020432c10872cf0c10c20cd0872061020481ce18a0860431850490874461c21092042420cf1c81020ca8040870d105b24908318a0cc2030c70812c31c60874850421c50c42032821c528524408114708a24524124210b2440811440c314720420108454218904b1842490814410871821060872160c30ce3c124618510b0430890d20c40810831c50c31c204504308a1463061c530310518304318504e04524c1c624314414d0c2184083345105048045345 (marked 300 106087 0x80422850c408408c0c70900831c30812de0433021c918918308f04804b1c82434832411440810cc24f0c34470da0481872043c204314604e0c718e24a0840c308310b0cc1031860c608a5c91c504c08130b1c50d01820450450420c31861c30ce0490c308c04618308c3010c24c314604608a2c60450c954604318b1c50c304524708d2061090811440c20c30c720118314604c0890491462832070c318818a0840d13453c33033462011460450c45421030890430c31440833c624c1020c41410842034c30c33c21c314414d0c91430581911062040c81c51c20c31c80c605b (marked 100 102461 0x414a2450c318114708108c1842421081c61491842421c20c12c910534204c0c20c63421052431c51811830841880450c12c108724518a1430421c60841410d10c120610b10f1413021c5 [])))))))
private def a7 := d23_7 ++ a6
private def d23_8 : List ℕ := (marked 300 146023 0xf1861462430ca2103840c20c31032011430454c830118b30118804518d08d0813030901470c20c119e14f1c204c08924a5420c408124309308c3c71833090c50c31810c20c414720108a20418b0481051861051d218314310308150304e4c32430891c90cc1413d22c108108f2890c30c624510218910f08c0421c61852412073812c31030c22493c408f1051831c30c50c634614448204524714a0c314c0461430ca0cb2461834c81c30d10c42031c25462851090c510510210314714108718204e18604f0832490432031813c20460cb106083409243381207081242241141 (marked 300 142319 0x418b0c70c20c90c72c41561911862460454841460543432430810c22830890c12430861c314904c0831053453090431851110492030c61051030ce1c62433051841431c908c0460c21055821815062881020c70c51c31461c318828218318624a0c20c108a0c22825830c80433c31440c50452821c20433860452411832481c20c130204b04218a1530c34492830c32c31c53422412451811442030c40c90c21110c634314d08928804504914648718308310608708304510504518f0c108a1442422411444851c30890452881861051020cf04618e0c11470c22430c40d134b (marked 300 138799 0x32420481810811491cb3461440830430c20c71411853422410c218730318f18510e0c31812045014470c51c504c0c62c33071821c50c71471823431440c20c41460c70810870842431441412451021030831873810873810d10480480c31812044413841412420c45c30461431020433d814138118608330310308414a18b0cc2490460c20c70830c73030833031081893c31c308d1431c35040c51c33831c630224904248120310314d14311118318304b0c33421c320114318f0430900cb1021c62c12060422832011443021c33c60830430831891840831c909608430f081 (marked 300 135391 0x1404518f0431490c304318540938114640308c1c318234f0840c50ca0861c80481c308628318804f2c41860810840d52421021031470c61440830462450430816c82430423032492410840c224c2831890871430c40900861c21c63861050c108a2010c51813840861cb1023c60ca2c12061874412041822431810c315218a14124614a0953c70860460d10c40c32420c10923041431c80c31081c30c90814430c118308304e0482833891c20e20c204218f3c408120430518c1893c11831431cb10204c0931441411470c524618918a2c418218114a2070c20492452410872c1 (marked 300 131783 0x31810c23460831812431860c30830ca14138118e10224438108310314c3c11835c318108a0860cc2880451050450420c41461c618b0c42030435490c218604344708304228e0c724b0482820c40842c30451050420c73830421cb04504e4861c21840c33054c64431080492031024090c81031820c418b0ca3062011462460c10c63023c30c708114a1411881051840c33020c42033453c11410c20c10cc0c30cf50708a0831860481db3c60840cb0462490843c50481c32d01441490483420c40c24831054090c20c138114408318c24a14a0c51813c81c30812460c5183042 (marked 300 128311 0x70c504308114328230358504540e0430861c63053c40c30811851111c20c60451891091821091472460861080c61893450491865032820c60451051c20c70831c30c530604614454c1412c30421090931410c21030832862452821842cd1860810842074820c31c21054cc1851c21840c204324c0c240914124518f1061431c30840c229508618305b14a0c60cb5410873812ca1432433491412c30461431810c228518a14d08a3033830c72c610f0840c20c13830c40c31411460c10c50c310824d1412430c510309210528b0c93061c35c60433830c720604510804920708a (marked 100 124721 0xe0451091832040c530318408108a3c218708408a14c30610518a0c20c408a5ca14c0450c40c91411431c92013870c204338108304609e0421c618318228818124314c4053420c70c21c2 [])))))))
private def a8 := d23_8 ++ a7
private def d23_9 : List ℕ := (marked 300 166823 0x171050490890451831862831580460c51c608d1430432121020423cd2430ce1840c30832460c940210624510b10b0c30c11462442570c10c20421c62060c72422823c130510510b0431412061841462880c40c534314118204b0cd1494c60c62420423451c32432c730224a1850c154625514c1814820c114a0831cf38610b1090875032410871832460840d40c31030c54060831050431490461434870ce0420420c138f2860c608c2830873c50c72cf1030862892580831870c91891461c81020483c10c33c308310638721b28308d0810c20c40861c50451c5288054048108 (marked 300 163061 0x22490461430493830c14820451c20c720130308310204318b0c708604e18a0d404b10518120c0c10c204c3090831c90c51c615c0833071431c50c31c918e04811118d08418804314114118318314604620604230424308618a20108a08d4411881842031030c62033c708414444a1823421cb0c714304b1c52825430454021c30862410c224418818124c44604504510504308c3043c20c13c504c1460430c81020d20ca18914c84610b0c30c414109920f04b0ca18320a0c90c204c0831c81051831842c30c418308708414138408f0431440c32c418314a14c0481032010d1 (marked 300 159491 0x50cd0831c210618804504c0813ab0842c904524a1440841837850461820454c61490c41580483ca0812452531821090841491830421060861032102012431445c604638130210e0c324604308a2c324310b1c21090830450460830c60420461821c32c118f24804230a0c330308a20114460504524115518310b04b0c71440c23451840833012541020c418930348818124e18424204524430534614304210b1c61470d42461051c60831050c70c21871434902011411431c65031c21ce1c21c92c62820d21c32480d30830451810c51c20db0c910914118e1c21c50ca0c3089 (marked 300 155723 0x40c50c610524a0c21da1c21021c50420c60480542460433023c12430c50481c54830cc1c50c42450460810840cb24114f0430c32c40847440810862432821d47061410c20cd0c90c50c610e0460c50c31062461411410c23033490862445062470c20c40db30f0c504b0481830424c308d2070830c304314720d0812c138120708a1411861441831890872c40c828e0c42ca3810c504b0c12cc0461443020c70c824114420910b0420c73c30834c518310528b18109024810308a1410c518a24b1021c50d30c204218714a14418e1062012461411831460cd083109083105042 (marked 300 152183 0xc18c0c10c324b10308120408f0c71430ca0811441460450433050c11851c83450431891461c51052830860c60c108924f0430c804504510504830a08178b04218124510228630504b0c32831411491c804b1053c61031430c10c530a24c0830c10c20481141812c31cf0810890c31c21113031c31491061820490834054c51cb3011460cf0c72c60430840c614f0431850480421cb04344f2860830c124618c0810832831474410872c11433430892830c81050c40c60841832430812c30c42031030c51c60920460861c230304b1870810ce04e0511c504504b1c2045246312 (marked 227 148783 0x2430421c80c930a1890c31442453090c11440cc1851810c91431c63920c10c608a24b0c42c42c40812493032453031870830c444130218418c0c204b24120d1431053c118620918114304c14a0c20c61061430cc1c308414f0433032073030831c63030862471412070c91822440831030c620d0c225324638a2045011431902040810872c30432c70cf2c13842c31c31821091491811891821c318c0cf2430cc0812c1245042288241 []))))))
private def a9 := d23_9 ++ a8
private def ds23 := a9
private def d24_10 : List ℕ := (marked 300 189643 0x21c210b3430830cf10204c08a2011440c31862011433510460cb2472450632460421c91490422441460c124314708114a0d52450430c338f1960c920324108414a1820420c12c40c21022430421d208d4411460c30c40c81031442c30433c32481873110420461442461853c63033ca2450c31c50460c22861473030849cf0c218610511a1861051021030c524414a1831470c32071443840cf20c0c618a3020c310308414c1c61853420451c20432ca2030c118234818304b0490de1850492463031460421d208d1410842060450c718204c0830c60481030c918c1431c204c (marked 300 186013 0x52461891030c21c518118204b0c714144d0c51c510918314a0c32c304228218624c1c20c610b04e40830658608a0c50431411470c61820c31140461460c41410830460950430830c934c2c40c50426014461c354308d1413031460433020c91021c810330320a08c0c114628524604318918608725410c0c81c504b0c33c31020cf0490812012490c51050c328c5c30430c828b04548414130204b0cc0c30c10c614c1031821031430d018530c1020c709008304f3863450c43840810c21031413032ca14d0811431021871410872c42030450482822820c70cc0830462031c3 (marked 300 182503 0x20461410c62c74440841433431440843090c33c308a1491060cf0833031860451c22440861051021cb10320714304504528524304620108c0490c33cb0c30c10c32180420c40c810204218610504320a14904229430904f1460c10c60890c12420c70c51c51062c324d1490c310b0c10c80d80c324a18b3c904b0c70811923063151550481842c124348920d1430450433052820c708174d14114624905404614718264204528e04c2430841460c108714130c4412011850c40861c51c81812011831413c50430860c114910504b10c0c2249246303046441383106147081207 (marked 300 178897 0xf04510b1c314918328228f38a14120714708414708d0812c13891031431c90c614904518120604c0812430811490c14433030491850c31031432530870830421c30861c318608118e0432c40c20461431810c824304504918534b1813830cc04504314114f10f18224108324d0c32420433181440870920d20430c82461c92421c54023460c20510c40c324b0c74862cc3c119808904c0831c62015420421c30861c308718b28804e04b0451c51c524708a2042011413860ca0c80454020c72c10cb1830461890cb04308d0810c21031824c50427023060c40c20462c31c2184 (marked 300 175349 0x32450c31cc0813c30841823060c40843830c415b1060c224a14708f28308604524708108a20a0871431051840c83461410830c16091412c61061431030861c50c40c51032c408a1443870cb2820c40830d94821030c32c12070cb0c64c210e0c30480453c70832410864c50630551440c23c40831863491890841411821840c81813c20423061061850cc0c610315210218714138118308304614a2030c418e30a20108910518904314a2c90c91871411830920d20462070870c60831c330920618108334b10b1092040c51811883c118534b0c11412cd1a32500c51c60c90c8 (marked 300 171671 0x31033021832892045421c828314310218f1080d324c2010c324510c0831095012060463c22880c60c324418b6060c90c30463034471820453c708114708724b1090892412c10c530c0c304318224408d1493c71830842c42c720420a0c31440831c50483090481030ce0c40c320f0490831c20c40cf0862442450c924114624d1851050c70840831c21870ce1c30811430460c228e0cd1470c33811832cc0c90c40cb2860c23c41410c308c1021c50c40c810318b0cd0874880c708108c04618e3c108114c3c904510b0c918654904c18524108414d1850460c61911840860c6 (marked 100 168013 0x10810840c24c51892430c42c40811431022830831840c204f1470870c810e1830540431850541870c50c40810cb1843c80d908714108310b1c338924618304b11a0450c408418348920d [])))))))
private def a10 := d24_10 ++ a9
private def d24_11 : List ℕ := (marked 300 212897 0x30813c60c50c70c204614610f1441460ca2c71431c20450483012041852470c504c3022461020c12070c234f1411470c60c308c1060c824d0840870840871821c20482821031431c320904230604f14108720c0c70c210c0833150491862064c20c610b18f0c11821870864030811431c90d44050450420ca0902c13050c31c20450450cc1840c80c70c52823cc0c42063030434881811472ca0870812450491821c33c21061435440c204505208114328525014930924310528320a0812460931827081ce1021c50c40c62c36421831034432490430c998714d143108042108 (marked 300 209249 0x90c205425308a4431c54023cc1810c30871412060c30c40891020543cc0421030c31860860461430451024c30891c81020433870c50c318910811508328218115864f08a0830c10da1051810c314318150a0861022860d110318f2420c13860481890c40cb04504c0833043051c30c50450c60430812430860ca08d1471441410cf1412ca0ce0461461cb1171050c31c204c0810ce1841433461441410d524308310b10804210914708f18408120c1080420ca08304504314c3060492423450c71412c414a38610f0d118120a08138138108c1053042513061c31460451030c8 (marked 300 205627 0x40871431060c908a14918108a18518305b0872461911812491821c22830c50d03c518d14a2451cb1031412c318730608708108a2c90c92490452471412090c40c61830c818378c4053010840c320f1c80430812011411490420cc0450491418c91c31463451c60810835980c204824118b1c608c18114d0c80431851030c23061110cd0831050457896011441412c304308328f08304224a0cb0430920ca0860461493463861c804f14108325204620d08310834309218114a0c62031090841431c81c50451c81cf1461062510c12420420c41851c30831c61441820cf1c2184 (marked 300 201907 0x914304908a1851c504e1c31821c504b04314618d08a2490831c51c20c61c81891ce1150c308108304511404e1020450c408328c18204540b0d504e1870921c32cc1080c72032821031890c234204504b48420904920a1820c414c10504504c0c810204318b28218a18504e0d00831030c210b30f1cb0c60c31053420ca20a08d0c61430c41412433c324320f7020c408318f2472451c51141051054890c11851020c905518204908a0c630e0c604918608d14304b1c23c328b10b3c604530604b2410811833c52821051860cc1030c52442c61c50460c20c6181081087444087 (marked 300 198221 0x94c30c614108a0c20c32890930831062c10812c418320f1c21110c70810890c61c90c20ca0813c20cd1860c60c23c41460450cf1830c72071851c21c81815060de2470c62c108108414a0c22445c31c20c70c31414820421c30cf0c210b1033032ca1410c20c31173030461823035445451c324b04908904318908720f1c20490c614414618904e2470c82410cb0c61113c11431c53421c30c62031c51815421c61470840831c20463810c61411410cf08918d38724620108c04518a0c23430c51813860c40c33023036420481830c71410830550871823451031891910c708c (marked 300 194581 0x510211d24c0c30c41472452821c20491884c20c604f20150119e3830420c10c32431411460421c504828b0cf1810c60831053c130510504c08108c4c210930810b1032040c20d30c31441881861c205208318408448504224108d08310830f05104f1440c21c50421c50421810cf14a5030c41471441832070c32430813831091850c11860c224610320a5031031490431950872c93452850c30430cf1440c21833070ce1051c228204218f1c830a0871430c42420c604e0c60450420c45c10840cb1c51c53c60460831060cb1091890d23020541cf24348918e1023070c8346 (marked 100 190889 0x414a0c218a14714f0490ce0432420c71882411831430c43c22863c23042462cd4831851870861051091412421837d22031033c20421080ca0c510504f1410d20c20c70831c2183103389 [])))))))
private def a11 := d24_11 ++ a10
private def d24_12 : List ℕ := (marked 300 236449 0xd2422831471852831891413c504c3051023031050c714318930131160118f08c0480461492851062061c23420460c30874850421d418a5010d110510228b0c708108a3c218978714904f0c204804e1c51cb1cc2031c91441460c70c20420c40cb2861430cc0421050492d83420420cd1880450433080451c83031c53c40c314328614408304b1c218330714720604314114708108f10318b1060d518308918a1413c824138628e5410d20c22830870860c91c50c750114328c30240204224148b0c60452443081892824050c414a0891c51d404518f34308d0c20d30831842ca (marked 300 232513 0x714114330304b0c73055863c20c31c21c51051c20c71410840c83462c42ca0c20c714d1491841852410842c30451870830551830840c51860430830430891c32420c160344114604804b1cf1821c21060c50c70c35071440c30c92041460c12060460861c20424c90870842c340614108f1d20c52853451c90c20433861032060452530830491442c120118518718e04b4ce3493810c60832431080451063c518114904804614d08708408424510204918920c10578a1460421812460c810908a0870d20834812c304518310630920124555608d30308714904320318304e187 (marked 300 228883 0x21c80cc04511104204224115608d0891c30831c20541812450431444460c430620120114138610528624f1850431880c31830c748c1822830843870c50481c534830330a1460481890c904528230a2010893c41850c30c40c32c35862040c314708108a38f0420cc0d828834e1022412480c31051812061812431472427840c50c310618b0c408120408918108c0c11860830c12012c11442c31061475c43cb28229b08d18228534620a0c51c211520108418524330904308a0c218330d1410c810308414f04308120a2420c31050c12453cf0c90421c320a0813c60c30c5181 (marked 300 225221 0x52470c82413c20460cf0c20420c414d3050c708930925014108f0451021831812040d10421c51811413c20582ca0890c30c41411831851c824c4031880ca08f1c60cc08628e0c95431020433080480c70cf0c61430c714118804524604504c18234225c0830451810830c708310614318304b0c72ca0c504b0c61872c708138640608f1812074830812d50c10c20436c80493033c620310314604f1880490890ca0841860c61433040831053040932c31c31830c91461d20c51861031824840c81831840c818d2094031850c60451090891083c730314114a147143102042642 (marked 300 221537 0x240504b24d2c408108a0831c30c32ca2c70c83c48c31051062010871430c124f0840c22413861061820461432823c30421c618b1c61470c20c42074890c80c12010842011851831861030c81c53493c338d0861050541050c62413021c608c1870c30873c51840c314904e0420c91c30891020422850451c314408a1442c31c30811431830423420c14837890c218310638d48614328324308408910210534b0540481031431c314c6420c40c61463451c60c21c23c90460811440810861810d160d1850430c20c474604c0810c51030c614a2c40c58430450510c414318418e (marked 300 217909 0x130840c81c62c10c90c83071951851051110c60c30c604810504614904e1c23041830c20c94030842421060812420c72421c810b34230a0dd1871522411442421035451860c918418b0432c408324d0860451870c21c54051cf4832c30423c720708d08d0c51030cf0c51831870cb0541cc14a1820c310320420340320d08d3811493010c908a14a3c62073812010cf14c0c108424c2061840c22410c218d1851092c114304e28324504c0cc1863c30920c33c10c60831862520420c70811850420491460451052433452415011820543090c70c20ca1430c430518f0ca1550c1 (marked 100 214087 0x31035c60c62820c73061832c604314c1061431030c90c52430491851061412c40c55460c71501431c240518114708415b1031475042c30c718b0c72451c20422821870811850451060c9 [])))))))
private def a12 := d24_12 ++ a11
private def d24_13 : List ℕ := (marked 300 260003 0x318304518478b0c33061c32c13c938118308324c2831411470cf08414d18b0511ce0462550861813842451cb1d220420310824a14318f0491471440c30871491812452410cf0c218720408120a2cf2881891c80490810876840d42820420451c524d0ce0c108d0843c34430420c40861c218c1cb10630320904504320a2070831080c32890842c318618318d0810831032c70870c30871820ca20420324a3083c13c51020c31051051e12c13830420c40c91410c55434062540431471442c10d41051c314f0ca2010c21021c51c50ca0c524a1412461431023543420c324c045 (marked 300 256147 0x310324e30424c0c908330d3090870833031930c20541020c30c60432462c408a1521c92c330a0818c708d4472c31830460cf0c20c310b1861033030c51c338304228204614904b1c810518310504614408f1c210b0c11491812490c30890c60430c91922c31c92450424842c11443d41030c90cc1473813892923c22860921c80450c32820c418c0813060831061880462421031431c608a0c22430c71470c30863030450421842c40810db20a18518f0cc1c50421c60840c338a2013022821020c418f08a1470c249204308414414a14108c1c504218f04504810b1cc084087 (marked 300 252431 0x21c608d0831081031861430451020450df1433ca2ca1440c22820454c31860c608a08f3031863450c72c10c30811474410870860c12ca0c21d41860cd2431461c82472032820421053c62822820482431c20c30c10c82491cc0c83db0c418b0d22550c714415314155448c3c40c31431831811413050c31032040861c224f3c11820451c53c90c10841431893431460c118308120114130204c08334c0c33833060430cc0c20c41460c40c30890d50450481c51cc0cf30e0492c11470891030831cb0432c118918218454b4c21030c30841881c528c0c308a0c2249304144146 (marked 300 248707 0x228b0492c10833550c21051842422560c908304944108c1830430ce04c0813830451c91413840890c30c618340e04624804504f2c70810cb0d030c2c11412480c70c50c40c90c228318e0451c318528648f08c1811821891842c40813020492c324108910f0840c31430432036451030c20c10c20cc10b0cc48108719554510b0c610528b10e0422831850481860c61932450480cd1850420422880540421c318528504524604824328314618d0874410812c61050c310318524124228314114604e18714c0431440ce0c72460cc1431c608334c08334510308618318120d243 (marked 300 245071 0x614328b0422832010cb10205208418218408a2064050451c20c33070c30832821811441861430462180451c51091491c504c08d2070860cf28e1c32031c32c30421c608424504625418708408310624210c20120d0c51050c35820c730609624518a5421c51050481840833c30c90c32824c540c30504914108c1020c43c20c30c730308130510608c04e04205e1831852851830c424b0c72ca2070c61855822461060c50492c904c08310f0c20452831831460460c21060cb0c31051872c90c40c80c40c81c204e0490861051870c32c334c08120118218409308750d0c20d0 (marked 300 241429 0x53cf0c124324524f1020422821051830540460c20d01430421052830c50c41470cc20310510b04308c2832061840c224a14120d2521851081051831c204918b1063840860c90421cb04908324c34308d2060d024528210b3c108310614715008714d0813830c114a38a1830840871461051c61443c91460490c83422823060c10c80c74821c50c72c408330108114720610224418908c0c360108418240b0c10891151824831860c444a20114420414924c0c61030c22833872461831460450c73c50c43c81c51811430451cc1473840cc2ca0830452861440c3083241381384 (marked 100 237767 0x50c13021842c71522471832c90430c50c418b04308c0db0450450421843d10452443051c20480570c40c20450cc1c83070c30871831862460cb11d28b4c81053461951430450cd0861c2 [])))))))
private def a13 := d24_13 ++ a12
private def d24_14 : List ℕ := (marked 300 274583 0x610524618138304b1842541c51032040c33c51032071462462414431023c31c51841820455890c308d20a2c61060c50484022413032090460d214a0cc20120a0891840840c624320418e0462c30491470d14c53c408304504c0891030812462460840c20431460481020c334230f3420451c21cb24f10c14c0492c11433c10992042040c50cd1850431413870860430c53031c22443030d42880450432c114d14484c20f1c20cc2501821860455861441911c50c90cf3090460c51813021091461ce1061851c20481081031460461470c81830c940810254a2450421c9386642 (marked 300 270679 0xc2830c21c50423460cb04314c18a2011411431810c62450460870c20491431860c31050481030811830830510c10c50451c91430c42423031c50c30430c818905514f0c70cb4052892451023481c21840d779228e0c40c504504314d4433032503840871411830810cb04204224124b1c60840c54020c70813031412030ca38714d1410831841411431c331214310534308108a0c504528650310608918324a0c914628918308910624211e3840833481033831ce0432c604c3050451c308c2440c314138120610218310338438720310504f2091840811470c20c42462c3106 (marked 300 267139 0x40d704614304608c0c324318114d0832970c42c15480432031c20462450480c414108d3032012c31861051870c204e0454055431c318b1060c20c628644328c5013032422412460c32134440831030c51020492011501440832862450481c30c21c854604c0c31850c30cc1cc1430461410922820552421c308c1061852413810870c210e0c30690c10c614414c0ca0c31850c71411443d208d2031c20490810cb0430831831842032434c92c41850424890431462850cf04e04504f3931823c40c810308108118511410f08a2013023030451830c70c21c30c50c9286611043 (marked 264 263423 0x10c331110b3511050450c108940360614c3061810812c61032034c60830490840cb28908a0d20833031062480541020450c738a1441470861810871880450c618d5016c318528528b0c414334524a0810c61825470ce0c70830c42460c204f3050c42490861c210c3110cf5460420cc28b04914c0c11430c31020510cc1c320415014414318124908418b3452861410cb0451c81cc0c80c10cc18218714304344130644c0c708438610c3873081030c31851054c21841440871891410870c52971c2181146 []))))
private def a14 := d24_14 ++ a13
private def ds24 := a14
private def s19x0 : List (ℕ × ℕ × ℕ) := [(427727, 35980, 17820), (672127, 54471, 27050), (696413, 56286, 27963), (734329, 59104, 29363), (750521, 60274, 29959), (793967, 63505, 31549), (837847, 66733, 33186), (876329, 69558, 34614), (966863, 76123, 37890), (978239, 76949, 38304), (990259, 77792, 38740), (1001081, 78580, 39135), (1010431, 79276, 39480), (1058597, 82731, 41199), (1058747, 82744, 41204), (1086247, 84719, 42178), (1184797, 91849, 45748), (1185589, 91902, 45777), (1199663, 92912, 46295), (1232351, 95219, 47437), (1253911, 96728, 48166), (1331153, 102222, 50921), (1396687, 106866, 53213), (1470577, 112082, 55845), (1609549, 121815, 60717), (1622287, 122699, 61156), (1662307, 125489, 62562), (1767523, 132799, 66215), (1767569, 132803, 66218), (1767641, 132807, 66218), (1767691, 132810, 66219), (1783361, 133911, 66759), (1798211, 134940, 67302), (1830533, 137205, 68425), (1867799, 139805, 69732), (1905697, 142413, 70997), (1906087, 142435, 71004), (1916833, 143203, 71393), (1918859, 143347, 71458), (1954097, 145781, 72683), (1980101, 147539, 73572), (2047937, 152249, 75903), (2079199, 154390, 76991), (2110123, 156514, 78039), (2129321, 157829, 78710), (2129779, 157866, 78732), (2174591, 160946, 80301), (2175161, 160983, 80319), (2175223, 160987, 80320), (2175323, 160993, 80322), (2178377, 161213, 80439), (2181463, 161421, 80543), (2181551, 161427, 80547), (2192089, 162140, 80896), (2197387, 162503, 81072), (2197973, 162544, 81093), (2219849, 164014, 81830), (2221379, 164110, 81877), (2221567, 164122, 81883), (2221741, 164133, 81889), (2224379, 164316, 81978), (2224559, 164328, 81985), (2257733, 166614, 83118), (2266709, 167238, 83438), (2280899, 168222, 83919), (2280977, 168227, 83919), (2283451, 168380, 83998), (2294489, 169136, 84382), (2298481, 169405, 84512), (2299337, 169463, 84543), (2321531, 170962, 85287), (2323213, 171072, 85347), (2323229, 171073, 85348), (2326853, 171314, 85464), (2338169, 172090, 85865), (2344267, 172502, 86076), (2364767, 173896, 86766), (2380607, 174958, 87294), (2380613, 174959, 87294), (2380627, 174962, 87295), (2385919, 175320, 87482), (2391119, 175704, 87663), (2392009, 175759, 87693), (2392127, 175765, 87697), (2392139, 175766, 87697), (2392193, 175771, 87700), (2392303, 175776, 87703), (2392307, 175777, 87704), (2393137, 175832, 87729), (2393291, 175840, 87735), (2398061, 176159, 87899), (2398111, 176163, 87900), (2402501, 176461, 88052), (2408507, 176864, 88255), (2411581, 177068, 88361), (2442949, 179193, 89409), (2459491, 180335, 89984), (2459767, 180354, 89995), (2483179, 181930, 90760), (2508223, 183635, 91601), (2508559, 183655, 91612), (2508689, 183664, 91614), (2510309, 183769, 91666), (2510653, 183793, 91677), (2510707, 183796, 91679), (2511101, 183823, 91689), (2512093, 183896, 91727), (2521681, 184530, 92051), (2530013, 185123, 92347), (2538509, 185694, 92649), (2540771, 185845, 92728), (2553547, 186703, 93157), (2561921, 187272, 93459), (2570431, 187841, 93730), (2570921, 187880, 93747), (2571773, 187936, 93772), (2571911, 187943, 93774), (2571953, 187946, 93776), (2580953, 188581, 94098), (2582837, 188716, 94171), (2613503, 190769, 95196), (2614211, 190823, 95223), (2614691, 190860, 95243), (2617379, 191049, 95334), (2651867, 193390, 96494), (2657513, 193784, 96700), (2702893, 196836, 98227), (2708261, 197202, 98403), (2710249, 197342, 98477), (2710777, 197374, 98495), (2710861, 197379, 98497), (2735869, 199048, 99331), (2736571, 199092, 99355), (2736737, 199102, 99361), (2738899, 199243, 99429), (2740039, 199324, 99475), (2740061, 199327, 99478), (2740189, 199334, 99481), (2740207, 199335, 99482), (2741731, 199441, 99526), (2742013, 199463, 99537), (2751253, 200078, 99844), (2751733, 200110, 99861)]
private def rowss19x1 : List (ℕ × ℕ) := []
private def rowss19x0 := (s19x0.map (fun t => (t.1,t.2.1))) ++ rowss19x1
private def rows19 : List (ℕ × ℕ) := [(427727, 35980), (672127, 54471), (696413, 56286), (734329, 59104), (750521, 60274), (793967, 63505), (837847, 66733), (876329, 69558), (966863, 76123), (978239, 76949), (990259, 77792), (1001081, 78580), (1010431, 79276), (1058597, 82731), (1058747, 82744), (1086247, 84719), (1184797, 91849), (1185589, 91902), (1199663, 92912), (1232351, 95219), (1253911, 96728), (1331153, 102222), (1396687, 106866), (1470577, 112082), (1609549, 121815), (1622287, 122699), (1662307, 125489), (1767523, 132799), (1767569, 132803), (1767641, 132807), (1767691, 132810), (1783361, 133911), (1798211, 134940), (1830533, 137205), (1867799, 139805), (1905697, 142413), (1906087, 142435), (1916833, 143203), (1918859, 143347), (1954097, 145781), (1980101, 147539), (2047937, 152249), (2079199, 154390), (2110123, 156514), (2129321, 157829), (2129779, 157866), (2174591, 160946), (2175161, 160983), (2175223, 160987), (2175323, 160993), (2178377, 161213), (2181463, 161421), (2181551, 161427), (2192089, 162140), (2197387, 162503), (2197973, 162544), (2219849, 164014), (2221379, 164110), (2221567, 164122), (2221741, 164133), (2224379, 164316), (2224559, 164328), (2257733, 166614), (2266709, 167238), (2280899, 168222), (2280977, 168227), (2283451, 168380), (2294489, 169136), (2298481, 169405), (2299337, 169463), (2321531, 170962), (2323213, 171072), (2323229, 171073), (2326853, 171314), (2338169, 172090), (2344267, 172502), (2364767, 173896), (2380607, 174958), (2380613, 174959), (2380627, 174962), (2385919, 175320), (2391119, 175704), (2392009, 175759), (2392127, 175765), (2392139, 175766), (2392193, 175771), (2392303, 175776), (2392307, 175777), (2393137, 175832), (2393291, 175840), (2398061, 176159), (2398111, 176163), (2402501, 176461), (2408507, 176864), (2411581, 177068), (2442949, 179193), (2459491, 180335), (2459767, 180354), (2483179, 181930), (2508223, 183635), (2508559, 183655), (2508689, 183664), (2510309, 183769), (2510653, 183793), (2510707, 183796), (2511101, 183823), (2512093, 183896), (2521681, 184530), (2530013, 185123), (2538509, 185694), (2540771, 185845), (2553547, 186703), (2561921, 187272), (2570431, 187841), (2570921, 187880), (2571773, 187936), (2571911, 187943), (2571953, 187946), (2580953, 188581), (2582837, 188716), (2613503, 190769), (2614211, 190823), (2614691, 190860), (2617379, 191049), (2651867, 193390), (2657513, 193784), (2702893, 196836), (2708261, 197202), (2710249, 197342), (2710777, 197374), (2710861, 197379), (2735869, 199048), (2736571, 199092), (2736737, 199102), (2738899, 199243), (2740039, 199324), (2740061, 199327), (2740189, 199334), (2740207, 199335), (2741731, 199441), (2742013, 199463), (2751253, 200078), (2751733, 200110)]
private def s20x0 : List (ℕ × ℕ × ℕ) := [(1414804529, 70688010, 0), (1414812577, 70688403, 198), (1414824923, 70688952, 474), (1414855969, 70690449, 1225), (1414856197, 70690462, 1231), (1414923751, 70693652, 2838), (1414983673, 70696550, 4309), (1414985927, 70696651, 4363), (1415113291, 70702643, 7354), (1415120081, 70702963, 7520), (1415120359, 70702972, 7525), (1415120533, 70702983, 7531), (1415143361, 70704068, 8070), (1415378747, 70715210, 13617), (1415656471, 70728412, 20235), (1415677019, 70729370, 20710), (1415689843, 70729996, 21048), (1415818289, 70736029, 24034), (1415825111, 70736344, 24194), (1415827447, 70736461, 24249), (1415849987, 70737528, 24794), (1415903171, 70739977, 26024), (1415940613, 70741742, 26909), (1416095693, 70749127, 30605), (1416192047, 70753674, 32880), (1416192373, 70753688, 32885), (1416193033, 70753724, 32906), (1416289177, 70758298, 35152), (1416289291, 70758306, 35155), (1416292067, 70758442, 35225), (1416292621, 70758472, 35237), (1416292673, 70758475, 35240), (1416293093, 70758493, 35248), (1416294743, 70758562, 35281), (1416327079, 70760098, 36043), (1416327389, 70760112, 36051), (1416381679, 70762748, 37352), (1416414193, 70764271, 38110), (1416431119, 70765067, 38483), (1416756329, 70780456, 46131), (1416762293, 70780749, 46280), (1417069081, 70795227, 53491), (1417076951, 70795594, 53677), (1417079953, 70795737, 53753), (1417080787, 70795779, 53772), (1417083359, 70795900, 53830), (1417092967, 70796357, 54051), (1417167919, 70799950, 55833), (1417234067, 70803081, 57423), (1417290709, 70805729, 58710), (1417378033, 70809876, 60786), (1417429919, 70812320, 62023), (1417498189, 70815590, 63629), (1417507979, 70816065, 63853), (1417512487, 70816276, 63962), (1417513007, 70816303, 63975), (1417513289, 70816317, 63980), (1417593907, 70820162, 65905), (1417610323, 70820942, 66312)]
private def s20x1 : List (ℕ × ℕ × ℕ) := [(1417824077, 70831110, 3290), (1417841609, 70831955, 3710), (1418150933, 70846750, 11137), (1418186867, 70848435, 11969), (1418498867, 70863252, 19410), (1418547859, 70865604, 20607), (1418556571, 70865999, 20802), (1418559319, 70866130, 20877), (1418559403, 70866135, 20879), (1418730751, 70874283, 24925), (1418732129, 70874343, 24954), (1418733803, 70874425, 24998), (1418758921, 70875648, 25627), (1418764481, 70875902, 25755), (1418768831, 70876117, 25863), (1418769139, 70876133, 25869), (1418776927, 70876484, 26048), (1418797049, 70877498, 26540), (1418844347, 70879702, 27672)]
private def rowss20x2 : List (ℕ × ℕ) := []
private def rowss20x1 := (s20x1.map (fun t => (t.1,t.2.1))) ++ rowss20x2
private def rowss20x0 := (s20x0.map (fun t => (t.1,t.2.1))) ++ rowss20x1
private def rows20 : List (ℕ × ℕ) := [(1414804529, 70688010), (1414812577, 70688403), (1414824923, 70688952), (1414855969, 70690449), (1414856197, 70690462), (1414923751, 70693652), (1414983673, 70696550), (1414985927, 70696651), (1415113291, 70702643), (1415120081, 70702963), (1415120359, 70702972), (1415120533, 70702983), (1415143361, 70704068), (1415378747, 70715210), (1415656471, 70728412), (1415677019, 70729370), (1415689843, 70729996), (1415818289, 70736029), (1415825111, 70736344), (1415827447, 70736461), (1415849987, 70737528), (1415903171, 70739977), (1415940613, 70741742), (1416095693, 70749127), (1416192047, 70753674), (1416192373, 70753688), (1416193033, 70753724), (1416289177, 70758298), (1416289291, 70758306), (1416292067, 70758442), (1416292621, 70758472), (1416292673, 70758475), (1416293093, 70758493), (1416294743, 70758562), (1416327079, 70760098), (1416327389, 70760112), (1416381679, 70762748), (1416414193, 70764271), (1416431119, 70765067), (1416756329, 70780456), (1416762293, 70780749), (1417069081, 70795227), (1417076951, 70795594), (1417079953, 70795737), (1417080787, 70795779), (1417083359, 70795900), (1417092967, 70796357), (1417167919, 70799950), (1417234067, 70803081), (1417290709, 70805729), (1417378033, 70809876), (1417429919, 70812320), (1417498189, 70815590), (1417507979, 70816065), (1417512487, 70816276), (1417513007, 70816303), (1417513289, 70816317), (1417593907, 70820162), (1417610323, 70820942), (1417824077, 70831110), (1417841609, 70831955), (1418150933, 70846750), (1418186867, 70848435), (1418498867, 70863252), (1418547859, 70865604), (1418556571, 70865999), (1418559319, 70866130), (1418559403, 70866135), (1418730751, 70874283), (1418732129, 70874343), (1418733803, 70874425), (1418758921, 70875648), (1418764481, 70875902), (1418768831, 70876117), (1418769139, 70876133), (1418776927, 70876484), (1418797049, 70877498), (1418844347, 70879702)]
private def s21x0 : List (ℕ × ℕ × ℕ) := [(3786675019, 180302246, 0)]
private def s21x1 : List (ℕ × ℕ × ℕ) := [(3789677807, 180438383, 16440), (3789914299, 180448986, 21729), (3790385633, 180470418, 32451), (3790539877, 180477364, 35936), (3791030377, 180499559, 47024)]
private def s21x2 : List (ℕ × ℕ × ℕ) := [(3791520947, 180521781, 6484), (3791976679, 180542490, 16811), (3792887551, 180583611, 37284), (3793017799, 180589529, 40251), (3793120229, 180594136, 42534), (3793239061, 180599522, 45182)]
private def s21x3 : List (ℕ × ℕ × ℕ) := [(3793919671, 180630514, 9113), (3793923139, 180630685, 9190), (3795305159, 180693387, 40676), (3795314279, 180693806, 40881), (3795448171, 180699842, 43863)]
private def s21x4 : List (ℕ × ℕ × ℕ) := [(3796024931, 180726074, 5232), (3797530739, 180794440, 39439)]
private def s21x5 : List (ℕ × ℕ × ℕ) := [(3799646681, 180890109, 35572), (3800054801, 180908659, 44853)]
private def s21x6 : List (ℕ × ℕ × ℕ) := [(3801059729, 180954213, 15869), (3801063173, 180954374, 15953), (3801064303, 180954429, 15980), (3801228397, 180961887, 19720), (3801376339, 180968610, 23149), (3802476731, 181018655, 48162), (3802549007, 181021837, 49730), (3802594483, 181023955, 50791)]
private def s21x7 : List (ℕ × ℕ × ℕ) := [(3802904191, 181037947, 6068), (3803183737, 181050739, 12412), (3803865433, 181081721, 27888), (3804603637, 181115169, 44748)]
private def s21x8 : List (ℕ × ℕ × ℕ) := [(3805393729, 181150832, 10789), (3805787233, 181168664, 19645), (3805935667, 181175424, 22999), (3805941301, 181175691, 23138), (3805984901, 181177732, 24172), (3806990401, 181223416, 47008)]
private def s21x9 : List (ℕ × ℕ × ℕ) := [(3807773243, 181258852, 13132), (3808016831, 181269939, 18682), (3808262401, 181281016, 24179), (3808934197, 181311407, 39378)]
private def rowss21x10 : List (ℕ × ℕ) := []
private def rowss21x9 := (s21x9.map (fun t => (t.1,t.2.1))) ++ rowss21x10
private def rowss21x8 := (s21x8.map (fun t => (t.1,t.2.1))) ++ rowss21x9
private def rowss21x7 := (s21x7.map (fun t => (t.1,t.2.1))) ++ rowss21x8
private def rowss21x6 := (s21x6.map (fun t => (t.1,t.2.1))) ++ rowss21x7
private def rowss21x5 := (s21x5.map (fun t => (t.1,t.2.1))) ++ rowss21x6
private def rowss21x4 := (s21x4.map (fun t => (t.1,t.2.1))) ++ rowss21x5
private def rowss21x3 := (s21x3.map (fun t => (t.1,t.2.1))) ++ rowss21x4
private def rowss21x2 := (s21x2.map (fun t => (t.1,t.2.1))) ++ rowss21x3
private def rowss21x1 := (s21x1.map (fun t => (t.1,t.2.1))) ++ rowss21x2
private def rowss21x0 := (s21x0.map (fun t => (t.1,t.2.1))) ++ rowss21x1
private def rows21 : List (ℕ × ℕ) := [(3786675019, 180302246), (3789677807, 180438383), (3789914299, 180448986), (3790385633, 180470418), (3790539877, 180477364), (3791030377, 180499559), (3791520947, 180521781), (3791976679, 180542490), (3792887551, 180583611), (3793017799, 180589529), (3793120229, 180594136), (3793239061, 180599522), (3793919671, 180630514), (3793923139, 180630685), (3795305159, 180693387), (3795314279, 180693806), (3795448171, 180699842), (3796024931, 180726074), (3797530739, 180794440), (3799646681, 180890109), (3800054801, 180908659), (3801059729, 180954213), (3801063173, 180954374), (3801064303, 180954429), (3801228397, 180961887), (3801376339, 180968610), (3802476731, 181018655), (3802549007, 181021837), (3802594483, 181023955), (3802904191, 181037947), (3803183737, 181050739), (3803865433, 181081721), (3804603637, 181115169), (3805393729, 181150832), (3805787233, 181168664), (3805935667, 181175424), (3805941301, 181175691), (3805984901, 181177732), (3806990401, 181223416), (3807773243, 181258852), (3808016831, 181269939), (3808262401, 181281016), (3808934197, 181311407)]
private def s22x0 : List (ℕ × ℕ × ℕ) := [(10263801991, 466501110, 0)]
private def s22x1 : List (ℕ × ℕ × ℕ) := [(10265635117, 466580575, 6880)]
private def s22x2 : List (ℕ × ℕ × ℕ) := []
private def s22x3 : List (ℕ × ℕ × ℕ) := [(10268555761, 466707297, 4307)]
private def s22x4 : List (ℕ × ℕ × ℕ) := [(10270044107, 466771533, 3685)]
private def s22x5 : List (ℕ × ℕ × ℕ) := [(10271825029, 466848678, 9424), (10272550991, 466880137, 25204)]
private def s22x6 : List (ℕ × ℕ × ℕ) := [(10273487239, 466920898, 12586)]
private def s22x7 : List (ℕ × ℕ × ℕ) := [(10275575309, 467011724, 25023), (10275927119, 467026997, 32697)]
private def s22x8 : List (ℕ × ℕ × ℕ) := [(10276166491, 467037419, 4827), (10276610213, 467056534, 14368), (10276620787, 467057012, 14594)]
private def s22x9 : List (ℕ × ℕ × ℕ) := []
private def s22x10 : List (ℕ × ℕ × ℕ) := [(10279041391, 467162285, 1267), (10279123009, 467165810, 3021), (10279647199, 467188541, 14420)]
private def s22x11 : List (ℕ × ℕ × ℕ) := [(10281445817, 467266451, 20532)]
private def s22x12 : List (ℕ × ℕ × ℕ) := [(10283042797, 467336005, 22345)]
private def rowss22x13 : List (ℕ × ℕ) := []
private def rowss22x12 := (s22x12.map (fun t => (t.1,t.2.1))) ++ rowss22x13
private def rowss22x11 := (s22x11.map (fun t => (t.1,t.2.1))) ++ rowss22x12
private def rowss22x10 := (s22x10.map (fun t => (t.1,t.2.1))) ++ rowss22x11
private def rowss22x9 := (s22x9.map (fun t => (t.1,t.2.1))) ++ rowss22x10
private def rowss22x8 := (s22x8.map (fun t => (t.1,t.2.1))) ++ rowss22x9
private def rowss22x7 := (s22x7.map (fun t => (t.1,t.2.1))) ++ rowss22x8
private def rowss22x6 := (s22x6.map (fun t => (t.1,t.2.1))) ++ rowss22x7
private def rowss22x5 := (s22x5.map (fun t => (t.1,t.2.1))) ++ rowss22x6
private def rowss22x4 := (s22x4.map (fun t => (t.1,t.2.1))) ++ rowss22x5
private def rowss22x3 := (s22x3.map (fun t => (t.1,t.2.1))) ++ rowss22x4
private def rowss22x2 := (s22x2.map (fun t => (t.1,t.2.1))) ++ rowss22x3
private def rowss22x1 := (s22x1.map (fun t => (t.1,t.2.1))) ++ rowss22x2
private def rowss22x0 := (s22x0.map (fun t => (t.1,t.2.1))) ++ rowss22x1
private def rows22 : List (ℕ × ℕ) := [(10263801991, 466501110), (10265635117, 466580575), (10268555761, 466707297), (10270044107, 466771533), (10271825029, 466848678), (10272550991, 466880137), (10273487239, 466920898), (10275575309, 467011724), (10275927119, 467026997), (10276166491, 467037419), (10276610213, 467056534), (10276620787, 467057012), (10279041391, 467162285), (10279123009, 467165810), (10279647199, 467188541), (10281445817, 467266451), (10283042797, 467336005)]
private def s23x0 : List (ℕ × ℕ × ℕ) := [(27819196747, 1209471697, 0)]
private def s23x1 : List (ℕ × ℕ × ℕ) := []
private def s23x2 : List (ℕ × ℕ × ℕ) := []
private def s23x3 : List (ℕ × ℕ × ℕ) := []
private def s23x4 : List (ℕ × ℕ × ℕ) := []
private def s23x5 : List (ℕ × ℕ × ℕ) := []
private def s23x6 : List (ℕ × ℕ × ℕ) := []
private def s23x7 : List (ℕ × ℕ × ℕ) := []
private def s23x8 : List (ℕ × ℕ × ℕ) := [(27827511689, 1209817222, 14322)]
private def s23x9 : List (ℕ × ℕ × ℕ) := []
private def s23x10 : List (ℕ × ℕ × ℕ) := []
private def s23x11 : List (ℕ × ℕ × ℕ) := [(27830354857, 1209935233, 13645)]
private def rowss23x12 : List (ℕ × ℕ) := []
private def rowss23x11 := (s23x11.map (fun t => (t.1,t.2.1))) ++ rowss23x12
private def rowss23x10 := (s23x10.map (fun t => (t.1,t.2.1))) ++ rowss23x11
private def rowss23x9 := (s23x9.map (fun t => (t.1,t.2.1))) ++ rowss23x10
private def rowss23x8 := (s23x8.map (fun t => (t.1,t.2.1))) ++ rowss23x9
private def rowss23x7 := (s23x7.map (fun t => (t.1,t.2.1))) ++ rowss23x8
private def rowss23x6 := (s23x6.map (fun t => (t.1,t.2.1))) ++ rowss23x7
private def rowss23x5 := (s23x5.map (fun t => (t.1,t.2.1))) ++ rowss23x6
private def rowss23x4 := (s23x4.map (fun t => (t.1,t.2.1))) ++ rowss23x5
private def rowss23x3 := (s23x3.map (fun t => (t.1,t.2.1))) ++ rowss23x4
private def rowss23x2 := (s23x2.map (fun t => (t.1,t.2.1))) ++ rowss23x3
private def rowss23x1 := (s23x1.map (fun t => (t.1,t.2.1))) ++ rowss23x2
private def rowss23x0 := (s23x0.map (fun t => (t.1,t.2.1))) ++ rowss23x1
private def rows23 : List (ℕ × ℕ) := [(27819196747, 1209471697), (27827511689, 1209817222), (27830354857, 1209935233)]
private def s24x0 : List (ℕ × ℕ × ℕ) := [(75391645409, 3141281384, 0)]
private def s24x1 : List (ℕ × ℕ × ℕ) := []
private def s24x2 : List (ℕ × ℕ × ℕ) := []
private def s24x3 : List (ℕ × ℕ × ℕ) := []
private def s24x4 : List (ℕ × ℕ × ℕ) := []
private def s24x5 : List (ℕ × ℕ × ℕ) := []
private def s24x6 : List (ℕ × ℕ × ℕ) := []
private def s24x7 : List (ℕ × ℕ × ℕ) := []
private def s24x8 : List (ℕ × ℕ × ℕ) := []
private def s24x9 : List (ℕ × ℕ × ℕ) := [(75397249231, 3141505294, 788)]
private def rowss24x10 : List (ℕ × ℕ) := []
private def rowss24x9 := (s24x9.map (fun t => (t.1,t.2.1))) ++ rowss24x10
private def rowss24x8 := (s24x8.map (fun t => (t.1,t.2.1))) ++ rowss24x9
private def rowss24x7 := (s24x7.map (fun t => (t.1,t.2.1))) ++ rowss24x8
private def rowss24x6 := (s24x6.map (fun t => (t.1,t.2.1))) ++ rowss24x7
private def rowss24x5 := (s24x5.map (fun t => (t.1,t.2.1))) ++ rowss24x6
private def rowss24x4 := (s24x4.map (fun t => (t.1,t.2.1))) ++ rowss24x5
private def rowss24x3 := (s24x3.map (fun t => (t.1,t.2.1))) ++ rowss24x4
private def rowss24x2 := (s24x2.map (fun t => (t.1,t.2.1))) ++ rowss24x3
private def rowss24x1 := (s24x1.map (fun t => (t.1,t.2.1))) ++ rowss24x2
private def rowss24x0 := (s24x0.map (fun t => (t.1,t.2.1))) ++ rowss24x1
private def rows24 : List (ℕ × ℕ) := [(75391645409, 3141281384), (75397249231, 3141505294)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem ranks : Ranked rows19 ∧ Ranked rows20 ∧ Ranked rows21 ∧ Ranked rows22 ∧ Ranked rows23 ∧ Ranked rows24 := by
  have s0 : Pairs 3 1680 d19_0 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup0 : Pairs 3 1680 a0 := s0
  have wf19 : correct ds19 1681 := coded sup0.1 sup0.2
  have s1 : Pairs 1680 19037 d20_1 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup1 : Pairs 3 19037 a1 := pairJoin sup0 s1 (by decide) (by decide)
  have s2 : Pairs 19037 37667 d20_2 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup2 : Pairs 3 37667 a2 := pairJoin sup1 s2 (by decide) (by decide)
  have wf20 : correct ds20 37668 := coded sup2.1 sup2.2
  have s3 : Pairs 37667 58169 d21_3 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup3 : Pairs 3 58169 a3 := pairJoin sup2 s3 (by decide) (by decide)
  have s4 : Pairs 58169 61716 d21_4 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup4 : Pairs 3 61716 a4 := pairJoin sup3 s4 (by decide) (by decide)
  have wf21 : correct ds21 61717 := coded sup4.1 sup4.2
  have s5 : Pairs 61716 83023 d22_5 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup5 : Pairs 3 83023 a5 := pairJoin sup4 s5 (by decide) (by decide)
  have s6 : Pairs 83023 101405 d22_6 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup6 : Pairs 3 101405 a6 := pairJoin sup5 s6 (by decide) (by decide)
  have wf22 : correct ds22 101406 := coded sup6.1 sup6.2
  have s7 : Pairs 101405 123551 d23_7 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup7 : Pairs 3 123551 a7 := pairJoin sup6 s7 (by decide) (by decide)
  have s8 : Pairs 123551 146023 d23_8 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup8 : Pairs 3 146023 a8 := pairJoin sup7 s8 (by decide) (by decide)
  have s9 : Pairs 146023 166824 d23_9 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup9 : Pairs 3 166824 a9 := pairJoin sup8 s9 (by decide) (by decide)
  have wf23 : correct ds23 166825 := coded sup9.1 sup9.2
  have s10 : Pairs 166824 189643 d24_10 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup10 : Pairs 3 189643 a10 := pairJoin sup9 s10 (by decide) (by decide)
  have s11 : Pairs 189643 212897 d24_11 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup11 : Pairs 3 212897 a11 := pairJoin sup10 s11 (by decide) (by decide)
  have s12 : Pairs 212897 236449 d24_12 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup12 : Pairs 3 236449 a12 := pairJoin sup11 s12 (by decide) (by decide)
  have s13 : Pairs 236449 260003 d24_13 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup13 : Pairs 3 260003 a13 := pairJoin sup12 s13 (by decide) (by decide)
  have s14 : Pairs 260003 274585 d24_14 := ⟨fillP (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),by decide +kernel⟩
  have sup14 : Pairs 3 274585 a14 := pairJoin sup13 s14 (by decide) (by decide)
  have wf24 : correct ds24 274586 := coded sup14.1 sup14.2
  have hs19x0_1 : testR ds19 300 458323 1 278 99862 s19x0 = true := by decide +kernel
  have hs19x0_5 : testR ds19 300 458323 5 278 99970 s19x0 = true := by decide +kernel
  have vs19x1 : Valid 2751738 200110 rowss19x1 := finish
  have vs19x0 : Valid 1800 278 rowss19x0 := exactJoin wf19 hs19x0_1 hs19x0_5 vs19x1 (by decide) (by decide)
  have cert19 : Ranked rows19 := by
    rw [show rows19 = rowss19x0 by decide +kernel]
    exact ranked anchor19 vs19x0
  have hs20x0_1 : testR ds20 235800754 480000 1 70688009 68112 s20x0 = true := by decide +kernel
  have hs20x0_5 : testR ds20 235800754 480000 5 70688009 68366 s20x0 = true := by decide +kernel
  have hs20x1_1 : testR ds20 236280754 193304 1 70824487 27672 s20x1 = true := by decide +kernel
  have hs20x1_5 : testR ds20 236280754 193304 5 70824487 27543 s20x1 = true := by decide +kernel
  have vs20x2 : Valid 1418844348 70879702 rowss20x2 := finish
  have vs20x1 : Valid 1417684524 70824487 rowss20x1 := exactJoin wf20 hs20x1_1 hs20x1_5 vs20x2 (by decide) (by decide)
  have vs20x0 : Valid 1414804524 70688009 rowss20x0 := exactJoin wf20 hs20x0_1 hs20x0_5 vs20x1 (by decide) (by decide)
  have cert20 : Ranked rows20 := by
    rw [show rows20 = rowss20x0 by decide +kernel]
    exact ranked anchor20 vs20x0
  have hs21x0_1 : testR ds21 631112503 380000 1 180302245 51798 s21x0 = true := by decide +kernel
  have hs21x0_5 : testR ds21 631112503 380000 5 180302245 51459 s21x0 = true := by decide +kernel
  have hs21x1_1 : testR ds21 631492503 380000 1 180405502 51617 s21x1 = true := by decide +kernel
  have hs21x1_5 : testR ds21 631492503 380000 5 180405502 51661 s21x1 = true := by decide +kernel
  have hs21x2_1 : testR ds21 631872503 380000 1 180508780 51521 s21x2 = true := by decide +kernel
  have hs21x2_5 : testR ds21 631872503 380000 5 180508780 51823 s21x2 = true := by decide +kernel
  have hs21x3_1 : testR ds21 632252503 380000 1 180612124 51684 s21x3 = true := by decide +kernel
  have hs21x3_5 : testR ds21 632252503 380000 5 180612124 51772 s21x3 = true := by decide +kernel
  have hs21x4_1 : testR ds21 632632503 380000 1 180715580 51851 s21x4 = true := by decide +kernel
  have hs21x4_5 : testR ds21 632632503 380000 5 180715580 51699 s21x4 = true := by decide +kernel
  have hs21x5_1 : testR ds21 633012503 380000 1 180819130 51672 s21x5 = true := by decide +kernel
  have hs21x5_5 : testR ds21 633012503 380000 5 180819130 51547 s21x5 = true := by decide +kernel
  have hs21x6_1 : testR ds21 633392503 380000 1 180922349 51722 s21x6 = true := by decide +kernel
  have hs21x6_5 : testR ds21 633392503 380000 5 180922349 51745 s21x6 = true := by decide +kernel
  have hs21x7_1 : testR ds21 633772503 380000 1 181025816 51765 s21x7 = true := by decide +kernel
  have hs21x7_5 : testR ds21 633772503 380000 5 181025816 51640 s21x7 = true := by decide +kernel
  have hs21x8_1 : testR ds21 634152503 380000 1 181129221 51613 s21x8 = true := by decide +kernel
  have hs21x8_5 : testR ds21 634152503 380000 5 181129221 51794 s21x8 = true := by decide +kernel
  have hs21x9_1 : testR ds21 634532503 289864 1 181232628 39379 s21x9 = true := by decide +kernel
  have hs21x9_5 : testR ds21 634532503 289864 5 181232628 39400 s21x9 = true := by decide +kernel
  have vs21x10 : Valid 3808934202 181311407 rowss21x10 := finish
  have vs21x9 : Valid 3807195018 181232628 rowss21x9 := exactJoin wf21 hs21x9_1 hs21x9_5 vs21x10 (by decide) (by decide)
  have vs21x8 : Valid 3804915018 181129221 rowss21x8 := exactJoin wf21 hs21x8_1 hs21x8_5 vs21x9 (by decide) (by decide)
  have vs21x7 : Valid 3802635018 181025816 rowss21x7 := exactJoin wf21 hs21x7_1 hs21x7_5 vs21x8 (by decide) (by decide)
  have vs21x6 : Valid 3800355018 180922349 rowss21x6 := exactJoin wf21 hs21x6_1 hs21x6_5 vs21x7 (by decide) (by decide)
  have vs21x5 : Valid 3798075018 180819130 rowss21x5 := exactJoin wf21 hs21x5_1 hs21x5_5 vs21x6 (by decide) (by decide)
  have vs21x4 : Valid 3795795018 180715580 rowss21x4 := exactJoin wf21 hs21x4_1 hs21x4_5 vs21x5 (by decide) (by decide)
  have vs21x3 : Valid 3793515018 180612124 rowss21x3 := exactJoin wf21 hs21x3_1 hs21x3_5 vs21x4 (by decide) (by decide)
  have vs21x2 : Valid 3791235018 180508780 rowss21x2 := exactJoin wf21 hs21x2_1 hs21x2_5 vs21x3 (by decide) (by decide)
  have vs21x1 : Valid 3788955018 180405502 rowss21x1 := exactJoin wf21 hs21x1_1 hs21x1_5 vs21x2 (by decide) (by decide)
  have vs21x0 : Valid 3786675018 180302245 rowss21x0 := exactJoin wf21 hs21x0_1 hs21x0_5 vs21x1 (by decide) (by decide)
  have cert21 : Ranked rows21 := by
    rw [show rows21 = rowss21x0 by decide +kernel]
    exact ranked anchor21 vs21x0
  have hs22x0_1 : testR ds22 1710633665 253000 1 466501109 32867 s22x0 = true := by decide +kernel
  have hs22x0_5 : testR ds22 1710633665 253000 5 466501109 32958 s22x0 = true := by decide +kernel
  have hs22x1_1 : testR ds22 1710886665 253000 1 466566934 33130 s22x1 = true := by decide +kernel
  have hs22x1_5 : testR ds22 1710886665 253000 5 466566934 32979 s22x1 = true := by decide +kernel
  have hs22x2_1 : testR ds22 1711139665 253000 1 466633043 32911 s22x2 = true := by decide +kernel
  have hs22x2_5 : testR ds22 1711139665 253000 5 466633043 32770 s22x2 = true := by decide +kernel
  have hs22x3_1 : testR ds22 1711392665 253000 1 466698724 32695 s22x3 = true := by decide +kernel
  have hs22x3_5 : testR ds22 1711392665 253000 5 466698724 32749 s22x3 = true := by decide +kernel
  have hs22x4_1 : testR ds22 1711645665 253000 1 466764168 32884 s22x4 = true := by decide +kernel
  have hs22x4_5 : testR ds22 1711645665 253000 5 466764168 32759 s22x4 = true := by decide +kernel
  have hs22x5_1 : testR ds22 1711898665 253000 1 466829811 32990 s22x5 = true := by decide +kernel
  have hs22x5_5 : testR ds22 1711898665 253000 5 466829811 32953 s22x5 = true := by decide +kernel
  have hs22x6_1 : testR ds22 1712151665 253000 1 466895754 33046 s22x6 = true := by decide +kernel
  have hs22x6_5 : testR ds22 1712151665 253000 5 466895754 32966 s22x6 = true := by decide +kernel
  have hs22x7_1 : testR ds22 1712404665 253000 1 466961766 33121 s22x7 = true := by decide +kernel
  have hs22x7_5 : testR ds22 1712404665 253000 5 466961766 32934 s22x7 = true := by decide +kernel
  have hs22x8_1 : testR ds22 1712657665 253000 1 467027821 32940 s22x8 = true := by decide +kernel
  have hs22x8_5 : testR ds22 1712657665 253000 5 467027821 32898 s22x8 = true := by decide +kernel
  have hs22x9_1 : testR ds22 1712910665 253000 1 467093659 33077 s22x9 = true := by decide +kernel
  have hs22x9_5 : testR ds22 1712910665 253000 5 467093659 33013 s22x9 = true := by decide +kernel
  have hs22x10_1 : testR ds22 1713163665 253000 1 467159749 33005 s22x10 = true := by decide +kernel
  have hs22x10_5 : testR ds22 1713163665 253000 5 467159749 32664 s22x10 = true := by decide +kernel
  have hs22x11_1 : testR ds22 1713416665 253000 1 467225418 33031 s22x11 = true := by decide +kernel
  have hs22x11_5 : testR ds22 1713416665 253000 5 467225418 32961 s22x11 = true := by decide +kernel
  have hs22x12_1 : testR ds22 1713669665 170802 1 467291410 22346 s22x12 = true := by decide +kernel
  have hs22x12_5 : testR ds22 1713669665 170802 5 467291410 22249 s22x12 = true := by decide +kernel
  have vs22x13 : Valid 10283042802 467336005 rowss22x13 := finish
  have vs22x12 : Valid 10282017990 467291410 rowss22x12 := exactJoin wf22 hs22x12_1 hs22x12_5 vs22x13 (by decide) (by decide)
  have vs22x11 : Valid 10280499990 467225418 rowss22x11 := exactJoin wf22 hs22x11_1 hs22x11_5 vs22x12 (by decide) (by decide)
  have vs22x10 : Valid 10278981990 467159749 rowss22x10 := exactJoin wf22 hs22x10_1 hs22x10_5 vs22x11 (by decide) (by decide)
  have vs22x9 : Valid 10277463990 467093659 rowss22x9 := exactJoin wf22 hs22x9_1 hs22x9_5 vs22x10 (by decide) (by decide)
  have vs22x8 : Valid 10275945990 467027821 rowss22x8 := exactJoin wf22 hs22x8_1 hs22x8_5 vs22x9 (by decide) (by decide)
  have vs22x7 : Valid 10274427990 466961766 rowss22x7 := exactJoin wf22 hs22x7_1 hs22x7_5 vs22x8 (by decide) (by decide)
  have vs22x6 : Valid 10272909990 466895754 rowss22x6 := exactJoin wf22 hs22x6_1 hs22x6_5 vs22x7 (by decide) (by decide)
  have vs22x5 : Valid 10271391990 466829811 rowss22x5 := exactJoin wf22 hs22x5_1 hs22x5_5 vs22x6 (by decide) (by decide)
  have vs22x4 : Valid 10269873990 466764168 rowss22x4 := exactJoin wf22 hs22x4_1 hs22x4_5 vs22x5 (by decide) (by decide)
  have vs22x3 : Valid 10268355990 466698724 rowss22x3 := exactJoin wf22 hs22x3_1 hs22x3_5 vs22x4 (by decide) (by decide)
  have vs22x2 : Valid 10266837990 466633043 rowss22x2 := exactJoin wf22 hs22x2_1 hs22x2_5 vs22x3 (by decide) (by decide)
  have vs22x1 : Valid 10265319990 466566934 rowss22x1 := exactJoin wf22 hs22x1_1 hs22x1_5 vs22x2 (by decide) (by decide)
  have vs22x0 : Valid 10263801990 466501109 rowss22x0 := exactJoin wf22 hs22x0_1 hs22x0_5 vs22x1 (by decide) (by decide)
  have cert22 : Ranked rows22 := by
    rw [show rows22 = rowss22x0 by decide +kernel]
    exact ranked anchor22 vs22x0
  have hs23x0_1 : testR ds23 4636532791 159000 1 1209471696 19754 s23x0 = true := by decide +kernel
  have hs23x0_5 : testR ds23 4636532791 159000 5 1209471696 19873 s23x0 = true := by decide +kernel
  have hs23x1_1 : testR ds23 4636691791 159000 1 1209511323 19683 s23x1 = true := by decide +kernel
  have hs23x1_5 : testR ds23 4636691791 159000 5 1209511323 19910 s23x1 = true := by decide +kernel
  have hs23x2_1 : testR ds23 4636850791 159000 1 1209550916 19790 s23x2 = true := by decide +kernel
  have hs23x2_5 : testR ds23 4636850791 159000 5 1209550916 19712 s23x2 = true := by decide +kernel
  have hs23x3_1 : testR ds23 4637009791 159000 1 1209590418 19821 s23x3 = true := by decide +kernel
  have hs23x3_5 : testR ds23 4637009791 159000 5 1209590418 19806 s23x3 = true := by decide +kernel
  have hs23x4_1 : testR ds23 4637168791 159000 1 1209630045 19879 s23x4 = true := by decide +kernel
  have hs23x4_5 : testR ds23 4637168791 159000 5 1209630045 19889 s23x4 = true := by decide +kernel
  have hs23x5_1 : testR ds23 4637327791 159000 1 1209669813 19823 s23x5 = true := by decide +kernel
  have hs23x5_5 : testR ds23 4637327791 159000 5 1209669813 19850 s23x5 = true := by decide +kernel
  have hs23x6_1 : testR ds23 4637486791 159000 1 1209709486 19851 s23x6 = true := by decide +kernel
  have hs23x6_5 : testR ds23 4637486791 159000 5 1209709486 19706 s23x6 = true := by decide +kernel
  have hs23x7_1 : testR ds23 4637645791 159000 1 1209749043 19813 s23x7 = true := by decide +kernel
  have hs23x7_5 : testR ds23 4637645791 159000 5 1209749043 19812 s23x7 = true := by decide +kernel
  have hs23x8_1 : testR ds23 4637804791 159000 1 1209788668 19859 s23x8 = true := by decide +kernel
  have hs23x8_5 : testR ds23 4637804791 159000 5 1209788668 19854 s23x8 = true := by decide +kernel
  have hs23x9_1 : testR ds23 4637963791 159000 1 1209828381 19930 s23x9 = true := by decide +kernel
  have hs23x9_5 : testR ds23 4637963791 159000 5 1209828381 19979 s23x9 = true := by decide +kernel
  have hs23x10_1 : testR ds23 4638122791 159000 1 1209868290 19747 s23x10 = true := by decide +kernel
  have hs23x10_5 : testR ds23 4638122791 159000 5 1209868290 19784 s23x10 = true := by decide +kernel
  have hs23x11_1 : testR ds23 4638281791 110686 1 1209907821 13646 s23x11 = true := by decide +kernel
  have hs23x11_5 : testR ds23 4638281791 110686 5 1209907821 13766 s23x11 = true := by decide +kernel
  have vs23x12 : Valid 27830354862 1209935233 rowss23x12 := finish
  have vs23x11 : Valid 27829690746 1209907821 rowss23x11 := exactJoin wf23 hs23x11_1 hs23x11_5 vs23x12 (by decide) (by decide)
  have vs23x10 : Valid 27828736746 1209868290 rowss23x10 := exactJoin wf23 hs23x10_1 hs23x10_5 vs23x11 (by decide) (by decide)
  have vs23x9 : Valid 27827782746 1209828381 rowss23x9 := exactJoin wf23 hs23x9_1 hs23x9_5 vs23x10 (by decide) (by decide)
  have vs23x8 : Valid 27826828746 1209788668 rowss23x8 := exactJoin wf23 hs23x8_1 hs23x8_5 vs23x9 (by decide) (by decide)
  have vs23x7 : Valid 27825874746 1209749043 rowss23x7 := exactJoin wf23 hs23x7_1 hs23x7_5 vs23x8 (by decide) (by decide)
  have vs23x6 : Valid 27824920746 1209709486 rowss23x6 := exactJoin wf23 hs23x6_1 hs23x6_5 vs23x7 (by decide) (by decide)
  have vs23x5 : Valid 27823966746 1209669813 rowss23x5 := exactJoin wf23 hs23x5_1 hs23x5_5 vs23x6 (by decide) (by decide)
  have vs23x4 : Valid 27823012746 1209630045 rowss23x4 := exactJoin wf23 hs23x4_1 hs23x4_5 vs23x5 (by decide) (by decide)
  have vs23x3 : Valid 27822058746 1209590418 rowss23x3 := exactJoin wf23 hs23x3_1 hs23x3_5 vs23x4 (by decide) (by decide)
  have vs23x2 : Valid 27821104746 1209550916 rowss23x2 := exactJoin wf23 hs23x2_1 hs23x2_5 vs23x3 (by decide) (by decide)
  have vs23x1 : Valid 27820150746 1209511323 rowss23x1 := exactJoin wf23 hs23x1_1 hs23x1_5 vs23x2 (by decide) (by decide)
  have vs23x0 : Valid 27819196746 1209471696 rowss23x0 := exactJoin wf23 hs23x0_1 hs23x0_5 vs23x1 (by decide) (by decide)
  have cert23 : Ranked rows23 := by
    rw [show rows23 = rowss23x0 by decide +kernel]
    exact ranked anchor23 vs23x0
  have hs24x0_1 : testR ds24 12565274234 103000 1 3141281383 12403 s24x0 = true := by decide +kernel
  have hs24x0_5 : testR ds24 12565274234 103000 5 3141281383 12317 s24x0 = true := by decide +kernel
  have hs24x1_1 : testR ds24 12565377234 103000 1 3141306103 12214 s24x1 = true := by decide +kernel
  have hs24x1_5 : testR ds24 12565377234 103000 5 3141306103 12409 s24x1 = true := by decide +kernel
  have hs24x2_1 : testR ds24 12565480234 103000 1 3141330726 12382 s24x2 = true := by decide +kernel
  have hs24x2_5 : testR ds24 12565480234 103000 5 3141330726 12383 s24x2 = true := by decide +kernel
  have hs24x3_1 : testR ds24 12565583234 103000 1 3141355491 12396 s24x3 = true := by decide +kernel
  have hs24x3_5 : testR ds24 12565583234 103000 5 3141355491 12360 s24x3 = true := by decide +kernel
  have hs24x4_1 : testR ds24 12565686234 103000 1 3141380247 12174 s24x4 = true := by decide +kernel
  have hs24x4_5 : testR ds24 12565686234 103000 5 3141380247 12240 s24x4 = true := by decide +kernel
  have hs24x5_1 : testR ds24 12565789234 103000 1 3141404661 12345 s24x5 = true := by decide +kernel
  have hs24x5_5 : testR ds24 12565789234 103000 5 3141404661 12377 s24x5 = true := by decide +kernel
  have hs24x6_1 : testR ds24 12565892234 103000 1 3141429383 12400 s24x6 = true := by decide +kernel
  have hs24x6_5 : testR ds24 12565892234 103000 5 3141429383 12398 s24x6 = true := by decide +kernel
  have hs24x7_1 : testR ds24 12565995234 103000 1 3141454181 12370 s24x7 = true := by decide +kernel
  have hs24x7_5 : testR ds24 12565995234 103000 5 3141454181 12511 s24x7 = true := by decide +kernel
  have hs24x8_1 : testR ds24 12566098234 103000 1 3141479062 12312 s24x8 = true := by decide +kernel
  have hs24x8_5 : testR ds24 12566098234 103000 5 3141479062 12299 s24x8 = true := by decide +kernel
  have hs24x9_1 : testR ds24 12566201234 6972 1 3141503673 789 s24x9 = true := by decide +kernel
  have hs24x9_5 : testR ds24 12566201234 6972 5 3141503673 832 s24x9 = true := by decide +kernel
  have vs24x10 : Valid 75397249236 3141505294 rowss24x10 := finish
  have vs24x9 : Valid 75397207404 3141503673 rowss24x9 := exactJoin wf24 hs24x9_1 hs24x9_5 vs24x10 (by decide) (by decide)
  have vs24x8 : Valid 75396589404 3141479062 rowss24x8 := exactJoin wf24 hs24x8_1 hs24x8_5 vs24x9 (by decide) (by decide)
  have vs24x7 : Valid 75395971404 3141454181 rowss24x7 := exactJoin wf24 hs24x7_1 hs24x7_5 vs24x8 (by decide) (by decide)
  have vs24x6 : Valid 75395353404 3141429383 rowss24x6 := exactJoin wf24 hs24x6_1 hs24x6_5 vs24x7 (by decide) (by decide)
  have vs24x5 : Valid 75394735404 3141404661 rowss24x5 := exactJoin wf24 hs24x5_1 hs24x5_5 vs24x6 (by decide) (by decide)
  have vs24x4 : Valid 75394117404 3141380247 rowss24x4 := exactJoin wf24 hs24x4_1 hs24x4_5 vs24x5 (by decide) (by decide)
  have vs24x3 : Valid 75393499404 3141355491 rowss24x3 := exactJoin wf24 hs24x3_1 hs24x3_5 vs24x4 (by decide) (by decide)
  have vs24x2 : Valid 75392881404 3141330726 rowss24x2 := exactJoin wf24 hs24x2_1 hs24x2_5 vs24x3 (by decide) (by decide)
  have vs24x1 : Valid 75392263404 3141306103 rowss24x1 := exactJoin wf24 hs24x1_1 hs24x1_5 vs24x2 (by decide) (by decide)
  have vs24x0 : Valid 75391645404 3141281383 rowss24x0 := exactJoin wf24 hs24x0_1 hs24x0_5 vs24x1 (by decide) (by decide)
  have cert24 : Ranked rows24 := by
    rw [show rows24 = rowss24x0 by decide +kernel]
    exact ranked anchor24 vs24x0
  exact ⟨cert19,cert20,cert21,cert22,cert23,cert24⟩

private def rows := rows20 ++ (rows21 ++ (rows22 ++ (rows23 ++ rows24)))

private def partners : List ℕ := [2174591,2175223,2178377,2181463,2181551,2192089,2197387,2197973,2219849,2221379,2221567,2221741,2224559,2257733,2294489,2298481,2299337,2321531,2323213,2323229,2326853,2338169,2344267,2364767,2380607,2380613,2380627,2392009,2392127,2392139,2392193,2392303,2392307,2393137,2398061,2398111,2402501,2408507,2411581,2459491,2459767,2508559,2510309,2510653,2510707,2511101,2512093,2521681,2530013,2540771,2553547,2561921,2570431,2570921,2571773,2571911,2571953,2580953,2582837,2613503,2614691,2651867,2657513,2702893,2708261,2710249,2710777,2710861,2735869,2736571,2736737,2738899,2740039,2740061,2740189,2741731,2742013,2751253,427727,672127,696413,734329,750521,793967,837847,876329,966863,978239,990259,1001081,1058597,1058747,1184797,1185589,1199663,1253911,1396687,1622287,1662307,1767523,1767569,1767691,1783361,1798211,1905697,1916833,1918859,1954097,1980101,2047937,2129321,2224379,2266709,2280899,2280977,2283451,2391119,2483179,2508223,2538509,2617379,1086247,1232351,1470577,1609549,1767641,1830533,1906087,2079199,2110123,2129779,2175161,2175323,2385919,2393291,2442949,2614211,2751733,1867799,2508689,2740207,1010431,1331153]
private def code (j : Fin 143) := Nat.land (Nat.shiftRight 0x18f4e002135ac00030aa7269acd700b9a221dcbc30dae73c2e967a376bbf9a8ceaee0ae8eacd85dc674e1572e74d7874e68aa7b52636279025b162e262c63000217f50eda06c73d8ddbd7b5b1b5d2bae973f3d6c54aef362aea494deed55e612acd5353b2c6aa685eae584b8691bc369e912332d6911e29568d462d4681dc634268856c1a52b9555a40532f823975409a2ff32e522f634d922c4d1dc20f1c190e0b17124a06ca138606c310b606bf15f1ea3107cddf4b63fda17248dd79d82f556af03af966fe393166c92a2543382ea5432b000132f400d92fe00d3d2c950969295b459d0fb6377d04ad3f38f8114ec4eb725e9ce6e04b68dbde7310d4c77c888c8c60770d8e5ac70b276ceb0b11600f0aa6607b0a9f5d6b0a9c60730a4b56ef09be562309b457cb09885267030352b702fe523702de57e302524f9300e44c42f4f8527af36e2eeee98c2aeee9312386e12c233ae0a51c6ede2a1d52de271d22de201d52dde81a22ddc110dadb88167ad94f158ed5f521d6d3232456d0d2193ece5818eece0f1882cdf4193ecdf11856cdd91a56cd67332ac082301ac06f3da2b3ac3fdab2e045feb14d33aeb02333e6b01f3372aed8364eaea1337eaea0359aae9b36beae9636e6ae95344aae8f2e8eab722f02ab6f2ffeab6e36daa7482f02a1d632a2a03a49a29d32488e9c414a729c404b3e9bd25e7295f7591695bd5e5a94b057768ad6603281e85ed681255fae811a6022810e60ce80ae70d27af072aa7ac761f6795c662a769366d2768d5ee275bd6a3674db66ce74b2 (32*j.val)) 4294967295
private def parameters (j : Fin 143) : ℕ × ℕ × ℕ :=
  if j.val<78 then (20,955,69707472) else if j.val<121 then (21,973,179982752)
  else if j.val<138 then (22,980,465743206) else if j.val<141 then (23,957,1208211420)
  else (24,997,3140412708)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem codes : ∀ j : Fin 143,
    checks rows19 rows (parameters j).1 (parameters j).2.1 (parameters j).2.2
      (Nat.land (code j) 262143) (partners[j.val]?.getD 0) (code j/262144) = true := by
  decide +kernel

private theorem partners_ok (h : Ranked rows19 ∧ Ranked rows20 ∧ Ranked rows21 ∧
    Ranked rows22 ∧ Ranked rows23 ∧ Ranked rows24) : OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  obtain ⟨small,r,t,u,v,w⟩ := h
  have full : Ranked rows := mergeRows r (mergeRows t (mergeRows u (mergeRows v w)))
  intro j
  exact derive small full _ _ _ _ _ _ (codes j)

end RankBands

open RankBands

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1.H4 := partners_ok ranks
