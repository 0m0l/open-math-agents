import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Tactic

/- Start with subset sums of divisors of 2079, then lift the interval
through the seven remaining prime powers. Only excess 6 needs separate
treatment. At most one of the last four primes can repeat, so the last
three divisor sums together contribute a factor of four. This forces the
product of the last three powers into a single residue class with modulus
larger than the size bound. Its first prime p must divide the product,
and either p² divides the product or p+1 divides the divisor sum. -/

namespace OMA.OddWeird2079At313767
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

-- The inverse is used only to find witnesses. The modular equalities are checked below.
private def inv (a b : ℕ) : ℕ :=
  if h : 1 < a then b - (inv (b%a) a * b - 1) / a else 1
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private def obstruction (x y : ℕ) : Prop :=
  ∀ p ∈ Ico 197 3200, p ∣ x → ¬ p^2 ∣ x ∧ ¬ p+1 ∣ y

private instance (x y : ℕ) : Decidable (obstruction x y) := by
  unfold obstruction; infer_instance

private def clears (a b : ℕ) : Prop :=
  let c := inv (a%b) b
  a.gcd b ≠ 1 ∨ (a*c%b = 1 ∧ c < b ∧ 10^21 ≤ 3*a*b ∧
    (10^21 ≤ 3*a*(b-c) ∨ obstruction (b-c) (4*((a*(b-c)+1)/b))))

private instance (a b : ℕ) : Decidable (clears a b) := by
  unfold clears; dsimp only; infer_instance

private def mass (a b c : ℕ) := 693*31^(a+1)*37^(b+1)*67^(c+1)
private def coeff (a b c : ℕ) := 2560*geom 31 (a+1)*geom 37 (b+1)*geom 67 (c+1)

private def safe (a b c : ℕ) : Prop :=
  let m := mass a b c
  let g := coeff a b c
  m.gcd g ≠ 1 ∨ ∀ h ∈ range 2, ∀ r ∈ Ico 195 1600,
    clears (m*r^(h+1)) (g*geom r (h+1))

private instance (a b c : ℕ) : Decidable (safe a b c) := by
  unfold safe; dsimp only; infer_instance

set_option maxRecDepth 8192 in
private theorem cert : ∀ a ∈ range 3, ∀ b ∈ range 3, ∀ c ∈ range 3, safe a b c := by
  decide +kernel

private theorem cop {a b x y : ℕ} (he : b*y = a*x+1) : a.gcd b = 1 := by
  have d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) x
  have e := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) y
  rw [he] at e
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right d).mp e)

private theorem exhaust {a b x y : ℕ} (hc : clears a b) (lt : 3*a*x < 10^21)
    (he : b*y = a*x+1) : obstruction x (4*y) := by
  let c := inv (a%b) b
  obtain ⟨hi,cb,lo,hs⟩ := hc.resolve_left (fun h => h (cop he))
  change a*c%b = 1 at hi
  change c < b at cb
  have xb : x < b := by
    by_contra! h
    exact lt.not_ge (lo.trans (Nat.mul_le_mul_left _ h))
  have mod : b ∣ x+c := by
    have h : b ∣ a*x+1 := he ▸ dvd_mul_right _ _
    have h' := dvd_mul_of_dvd_left h c
    rw [Nat.dvd_iff_mod_eq_zero,add_mul,one_mul,mul_right_comm a x c,
      Nat.add_mod,Nat.mul_mod (a*c),hi,one_mul,Nat.mod_mod,← Nat.add_mod] at h'
    exact Nat.dvd_iff_mod_eq_zero.mpr h'
  have cp : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero,Nat.zero_mod] at hi; contradiction)
  obtain ⟨j,hj⟩ := mod
  have j1 : j = 1 := by
    by_contra! h
    rcases lt_or_gt_of_ne h with h | h
    · rw [show j=0 by omega,mul_zero] at hj; omega
    · have := Nat.mul_le_mul_left b (by omega : 2 ≤ j); omega
  rw [j1,mul_one] at hj
  have xx : b-c = x := by omega
  change 10^21 ≤ 3*a*(b-c) ∨ obstruction (b-c) (4*((a*(b-c)+1)/b)) at hs
  rw [xx,← he,Nat.mul_div_cancel_left _ (by omega : 0 < b)] at hs
  exact hs.resolve_left lt.not_ge

private theorem bounds {r p q w a b c h i j l : ℕ}
    (rl : 195 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) :
    r < 1600 ∧ p < 3200 ∧ q < 13000 ∧ w < 820000 ∧
      a < 3 ∧ b < 3 ∧ c < 3 ∧ h < 2 ∧ i+j+l < 2 := by
  have big : 159769071*r*p*q*w*(31^a*37^b*67^c*r^h*p^i*q^j*w^l) < 10^21 := by
    convert hs using 1; ring
  have low : 159769071*r*p*q*w ≤ 159769071*r*p*q*w*(31^a*37^b*67^c*r^h*p^i*q^j*w^l) := by
    have rr : 0 < r := by omega
    have pp : 0 < p := by omega
    have qq : 0 < q := by omega
    have ww : 0 < w := by omega
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have base := low.trans_lt big
  have sz : 31^a*37^b*67^c*195^(h+i+j+l) ≤ 4073 := by
    have bl : 159769071*195*197*199*201 ≤ 159769071*r*p*q*w :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ rl) (by omega)) (by omega)) (by omega)
    have kl : 31^a*37^b*67^c*195^(h+i+j+l) ≤ 31^a*37^b*67^c*r^h*p^i*q^j*w^l := by
      simp only [pow_add,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left rl h)) (Nat.pow_le_pow_left (by omega : 195 ≤ p) i))
        (Nat.pow_le_pow_left (by omega : 195 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 195 ≤ w) l)
    have := (Nat.mul_le_mul bl kl).trans_lt big
    omega
  have ha : a < 3 := by
    by_contra! he
    exact (by decide : ¬31^3 ≤ 4073) ((Nat.pow_le_pow_right (by decide : 0 < 31) he).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 37^b)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 67^c)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans sz))))
  have hb : b < 3 := by
    by_contra! he
    exact (by decide : ¬37^3 ≤ 4073) ((Nat.pow_le_pow_right (by decide : 0 < 37) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 31^a)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 67^c)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans sz))))
  have hc : c < 3 := by
    by_contra! he
    exact (by decide : ¬67^3 ≤ 4073) ((Nat.pow_le_pow_right (by decide : 0 < 67) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 31^a*37^b)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans sz)))
  have ht : h+i+j+l < 2 := by
    by_contra! he
    exact (by decide : ¬195^2 ≤ 4073) ((Nat.pow_le_pow_right (by decide : 0 < 195) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans sz))
  refine ⟨?_,?_,?_,?_,ha,hb,hc,by omega,by omega⟩
  · by_contra! high
    exact base.not_ge (le_trans (by decide : 10^21 ≤ 159769071*1600*1600*1600*1600)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 159769071) (by omega : 1600 ≤ r)) (by omega : 1600 ≤ p)) (by omega : 1600 ≤ q)) (by omega : 1600 ≤ w)))
  · by_contra! high
    exact base.not_ge (le_trans (by decide : 10^21 ≤ 159769071*195*3200*3200*3200)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 159769071) (by omega : 195 ≤ r)) (by omega : 3200 ≤ p)) (by omega : 3200 ≤ q)) (by omega : 3200 ≤ w)))
  · by_contra! high
    exact base.not_ge (le_trans (by decide : 10^21 ≤ 159769071*195*197*13000*13000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 159769071) (by omega : 195 ≤ r)) (by omega : 197 ≤ p)) (by omega : 13000 ≤ q)) (by omega : 13000 ≤ w)))
  · by_contra! high
    exact base.not_ge (le_trans (by decide : 10^21 ≤ 159769071*195*197*199*820000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 159769071) (by omega : 195 ≤ r)) (by omega : 197 ≤ p)) (by omega : 199 ≤ q)) (by omega : 820000 ≤ w)))

private theorem twice {p : ℕ} (odd : Odd p) : 2 ∣ geom p (0+1) := by
  obtain ⟨v,hv⟩ := odd
  exact ⟨v+1,by rw [show geom p (0+1) = p+1 by simp [geom,add_comm],hv];omega⟩

private theorem no_six {r p q w a b c h i j l : ℕ}
    (po : Odd p) (qo : Odd q) (wo : Odd w)
    (rl : 195 ≤ r) (rp : r+2 ≤ p) (ru : r < 1600) (pu : p < 3200)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hh : h < 2) (ht : i+j+l < 2)
    (hs : 2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (he : 3840*geom 31 (a+1)*geom 37 (b+1)*geom 67 (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) =
       2*(2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1))+6) : False := by
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have dy : 4 ∣ geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    rcases (by omega : i=0 ∧ j=0 ∨ i=0 ∧ l=0 ∨ j=0 ∧ l=0) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dvd_mul_of_dvd_left (mul_dvd_mul (twice po) (twice qo)) _
    · exact mul_dvd_mul (dvd_mul_of_dvd_left (twice po) _) (twice wo)
    · exact mul_dvd_mul (dvd_mul_of_dvd_right (twice qo) _) (twice wo)
  obtain ⟨y,hy⟩ := dy
  have eq : coeff a b c*geom r (h+1)*y = mass a b c*r^(h+1)*x+1 := by
    rw [show 3840*geom 31 (a+1)*geom 37 (b+1)*geom 67 (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) =
      3840*geom 31 (a+1)*geom 37 (b+1)*geom 67 (c+1)*geom r (h+1)*(geom p (i+1)*geom q (j+1)*geom w (l+1)) by ring, hy] at he
    unfold coeff mass x
    linarith only [he]
  have lo : 3*(mass a b c*r^(h+1))*x < 10^21 := by
    unfold mass x; convert hs using 1; ring
  have cp : (mass a b c).gcd (coeff a b c) = 1 := by
    rw [mul_assoc,mul_assoc (mass a b c)] at eq
    exact cop eq
  have hc' := cert a (mem_range.mpr ha) b (mem_range.mpr hb) c (mem_range.mpr hc)
  have block := (hc'.resolve_left (fun h => h cp)) h (mem_range.mpr hh) r (mem_Ico.mpr ⟨rl,ru⟩)
  have dv : p ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  obtain ⟨sq,plus⟩ := exhaust block lo eq p (mem_Ico.mpr ⟨by omega,pu⟩) dv
  by_cases hi : i=0
  · apply plus
    rw [← hy, hi, show geom p (0+1) = p+1 by simp [geom,add_comm]]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact sq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i+1)) _) _)

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 26 ∧ z ≠ 59

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 59 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+59 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-60)/p
    let y := 4*(b/4)
    have yt : y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      have br : b%4 + y = b := Nat.mod_add_div b 4
      have by4 : y%4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; omega
    have bh : b*p ≤ z-60 := Nat.div_mul_le_self _ _
    have bl : z-60 < b*p+p := Nat.lt_div_mul_add (a := z-60) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 3*p = p+p+p by ring] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,7,9,11,21,33,63,77,99,231]

private theorem first : Covers (2079:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private theorem base_sum : ∑ x ∈ (2079:ℕ).divisors, x = 3840 := by
  decide +kernel

private theorem base_cop {r : ℕ} (hr : r.Prime) (rl : 31 ≤ r) : Nat.Coprime 2079 r := by
  change Nat.Coprime (3^3*7*11) r
  have u (p : ℕ) (hp : p.Prime) (l : p < 31) : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr (fun h => (l.trans_le rl).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
  exact (((u 3 (by decide) (by decide)).pow_left 3).mul_left
    (u 7 (by decide) (by decide))).mul_left (u 11 (by decide) (by decide))

set_option maxHeartbeats 1000000 in
private theorem not_weird {a b c h i j l r p q w : ℕ}
    (hr : r.Prime) (rl : 195 ≤ r) (hp : p.Prime) (rp : r+2 ≤ p) (po : Odd p)
    (hq : q.Prime) (pq : p+2 ≤ q) (qo : Odd q) (hw₀ : w.Prime) (qw : q+2 ≤ w) (wo : Odd w)
    (hs : 2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors,
      x.Deficient) : False := by
  let n := 2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  obtain ⟨ru,pu,qu,wu,ha,hb,hc,hh,ht'⟩ := bounds rl rp pq qw hs
  have hu : Nat.Prime 31 := by decide
  have ht : Nat.Prime 37 := by decide
  have hs₀ : Nat.Prime 67 := by decide
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have cu := (base_cop hu (by omega))
  have ct := (coprime_step hu ht (by omega) (base_cop ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (base_cop hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (base_cop hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (base_cop hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (base_cop hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (base_cop hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      3840*geom 31 (a+1)*geom 37 (b+1)*geom 67 (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀,base_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have h1 := lift first hu cu (by decide) (a+1)
  have lm1 := Nat.mul_le_mul_left 480 (first_power (i:=a) hu)
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 (first_power (i:=b) ht)
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 (first_power (i:=c) hs₀)
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 (rl.trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 197 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 199 ≤ q).trans (first_power (i:=j) hq))
  have cov := lift h6 hw₀ cw (by omega) (l+1)
  have bound : z+1 ≤ 480*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < 2079*31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by positivity
    refine (upper pos hw₀ cw hd excess).trans ?_
    calc
      _ = (2*2079)*(31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(31^(a+1)*37^(b+1)*67^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok : allowed (z+1) := by
    have ds : 3 ∣ ∑ x ∈ n.divisors, x := by
      rw [fact]; repeat' apply dvd_mul_of_dvd_left
      decide
    have dn : 3 ∣ n := by
      unfold n; repeat' apply dvd_mul_of_dvd_left
      decide
    rw [excess] at ds
    by_cases h : z+1 = 6
    · rw [h] at excess
      exact (no_six po qo wo rl rp ru pu ha hb hc hh ht' hs (fact.symm.trans excess)).elim
    unfold allowed; omega
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird2079At313767

open OMA.OddWeird2079At313767

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  change closes [(3,3,true),(7,1,true),(11,1,true),(31,1,false),(37,1,false),(67,1,false)] 195 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨rl, _, hr, _, hh, rp, _, hp, po, hi, pq, _, hq, qo, hj, qw, _, hw₀, wo, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨_, rfl, hx₃⟩ := fixed_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain ⟨c,_,rfl,hx₆⟩ := free_slot hx₅
  obtain rfl := List.forall₂_nil_left_iff.mp hx₆
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hr rl hp rp po hq pq qo hw₀ qw wo (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) hs hw hd
