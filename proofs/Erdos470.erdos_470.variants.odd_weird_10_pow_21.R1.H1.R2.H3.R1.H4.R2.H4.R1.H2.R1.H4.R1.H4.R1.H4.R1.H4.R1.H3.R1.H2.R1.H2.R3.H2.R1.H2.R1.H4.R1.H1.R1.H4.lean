import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/- AM–GM at the deficient prefix through the third large prime bounds
   the extra factors. The three surviving prefixes all share a divisor
   greater than six with their divisor sum. A single subset-sum interval
   from the minimal prefix therefore represents every possible excess. -/
namespace Eleven61
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private def initial : List ℕ := [1,3,7,9,11,19,21]

private def Window (b u : ℕ) : Prop := ∀ t, 7 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 26505171 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 21 64 := by
  have cert : ∀ t : Fin 65, 7 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 26505171 ∧ i ≤ 21 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 26505171 ∧ 26000000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 26505171 ∧ d + 6 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 26505171 26000000 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(hs i hi).1,lt_of_le_of_lt (hs i hi).2 h.1⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma regular : Covers 26505171 26000000 := by
  exact extend (ds := [27,33,57,61,63,77,99,121,133,171,183,189,209,231,
    297,363,399,427,513,549,627,671,693,847,1089,1159,1197,1281,
    1463,1647,1881,2013,2079,2299,2541,3267,3477,3591,3843,4389,4697,5643,
    6039,6897,7381,7623,8113,10431,11529,12749,13167,14091,16093,18117,20691,22143,
    22869,24339,31293,38247,39501,42273,48279,51667,62073,66429,73017,89243,114741,126819,
    140239,144837,155001,199287,219051,267729,344223,420717,434511,465003,803187,981673,1262151,1395009,
    2409561,2945019,3786453,8835057])
    start (by decide +kernel)

/-- A subset and a scaled subset are disjoint because the scale does not divide the base. -/
private lemma attach {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = a)
    (hb : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = b) :
    ∃ s ⊆ (n*p).properDivisors, ∑ i ∈ s, i = a + b*p := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (Nat.mem_properDivisors.mp (hs hi)).1)
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hd.trans (Nat.dvd_mul_right _ _),lt_of_lt_of_le hl (Nat.le_mul_of_pos_right n hp)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (ht hj)
      exact ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma lift {n p u : ℕ} (h : Covers n u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 7*p + 7 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 7 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-7*p) (by omega) (by omega)) (h 7 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 7*p ≤ t)] at ht'
    | succ k hk ih =>
      intro hku t lo hi
      by_cases ht : t ≤ u+k*p
      · exact ih (by omega) t lo ht
      · rw [Nat.succ_mul] at hi
        have ht' := attach hp fresh (h (t-(k+1)*p) (by rw [Nat.succ_mul]; omega)
          (by rw [Nat.succ_mul]; omega)) (h (k+1) (by omega) hku)
        rwa [Nat.sub_add_cancel (by rw [Nat.succ_mul]; omega : (k+1)*p ≤ t)] at ht'
  rw [mul_add,mul_one,add_comm]
  exact step u (by omega) le_rfl

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma cube {q r s L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : L*(q*r+q*s+r*s) < 3*(q*r*s)) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := hd
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma volume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) :
    L^4 ≤ a*b*c*d := by
  have prod : L*(a*b+a*c+b*c) < 3*(a*b*c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    have lo : S*(a*b*c+(a*b+a*c+b*c)) < 2*F*(a*b*c) := by
      nlinarith only [sub,Nat.zero_le S,Nat.zero_le (S*a),Nat.zero_le (S*b),Nat.zero_le (S*c)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left lo lp,Nat.mul_le_mul_right (a*b*c) coeff]
  have cub := cube pa.pos pb.pos pc.pos prod
  have dd : L ≤ d := by
    have up := Nat.mul_le_mul (Nat.mul_le_mul (ab.trans (bc.trans cd)).le (bc.trans cd).le) cd.le
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    rw [show d^3 = d*d*d by ring] at hl
    exact hl.not_ge (cub.trans up)
  rw [pow_succ]
  exact Nat.mul_le_mul cub dd

private lemma excessVolume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (fit : F*a*b*c*d < 10^21)
    (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) (limit : 10^21 ≤ F*L^4) : False := by
  have low := volume pa pb pc ab bc cd sub lp coeff
  apply not_le_of_gt fit
  simpa only [mul_assoc] using limit.trans (Nat.mul_le_mul_left F low)

private lemma sigma_three {F a b c : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (fa : ¬ a ∣ F) (fb : ¬ b ∣ F) (fc : ¬ c ∣ F) :
    sigma 1 (F*a*b*c) = sigma 1 F*(a+1)*(b+1)*(c+1) := by
  have h₁ : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro fb (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have h₂ : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro fc (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc)))
      (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  rw [append_prime pc h₂,append_prime pb h₁,append_prime pa fa]

private lemma fresh {p i j : ℕ} (hp : p.Prime) (h : 399 ≤ p) : ¬ p ∣ 189*11^i*19*61^j := by
  change ¬ p ∣ 27*7*11^i*19*61^j
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 27) (by omega) a
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 7) (by omega) a
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 11) (by omega) (hp.dvd_of_dvd_pow a)
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 19) (by omega) a
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 61) (by omega) (hp.dvd_of_dvd_pow a)

private lemma sig (i j : ℕ) : sigma 1 (189*11^i*19*61^j) =
    320*(∑ k ∈ range (i+1), 11^k)*20*(∑ k ∈ range (j+1), 61^k) := by
  have base : sigma 1 189 = 320 := by
    rw [show 189 = 3^3*7 by decide,append_prime (p := 7) (by decide) (by decide),
      sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have cop : ¬ 19 ∣ 189*11^i := by
    rw [(by decide : Nat.Prime 19).dvd_mul]
    exact not_or_intro (by decide) (fun h => (by decide : ¬ 19 ∣ 11)
      ((by decide : Nat.Prime 19).dvd_of_dvd_pow h))
  have prime : Nat.Coprime (189*11^i*19) (61^j) := by
    apply Nat.Coprime.pow_right
    exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left i (by decide))) (by decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime prime.gcd_eq_one, append_prime (by decide : Nat.Prime 19) cop,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 189 11).pow_right i).gcd_eq_one,base,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]

private lemma deficientTriple {n a b c d i j : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (prim : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 189*11^i*19*61^j*a*b*c*d ∣ n) :
    320*(∑ k ∈ range (i+1), 11^k)*20*(∑ k ∈ range (j+1), 61^k)*(a+1)*(b+1)*(c+1) <
      2*(189*11^i*19*61^j)*a*b*c := by
  have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) pa.pos)
    pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [sigma_three pa pb pc ab bc (fresh pa ha) (fresh pb (by omega)) (fresh pc (by omega)),sig] at h
  simpa only [mul_assoc] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
private lemma finish {a b c d i j F S g : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (fac : F = 189*11^i*19*61^j) (dv : 26505171 ∣ F) (positive : 0 < F)
    (sm : S = 320*(∑ k ∈ range (i+1), 11^k)*20*(∑ k ∈ range (j+1), 61^k))
    (large : 7 ≤ g) (gs : g ∣ S) (gf : g ∣ 2*F)
    (cap : S*400^4 ≤ (2*F+26000000)*399^4)
    (bound : F*a*b*c*d < 10^21) (hw : Nat.Weird (F*a*b*c*d)) : False := by
  have free {p : ℕ} (pp : p.Prime) (hp : 399 ≤ p) : ¬p ∣ F := fac.symm ▸ fresh pp hp
  have fa := free pa ha
  have fb : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (free pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (free pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ F*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (free pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 594000 := by
    have lo := Nat.le_of_dvd positive dv
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lo ha) (ha.trans ab.le)) (ha.trans (ab.trans bc).le))) bound
    omega
  have free' {p : ℕ} (pp : p.Prime) (hp : 399 ≤ p) : ¬p ∣ 26505171 := fun h => free pp hp (h.trans dv)
  have va := lift regular pa.pos (free' pa ha) (by omega)
  have vb := lift va pb.pos (fun h => fb (h.trans (mul_dvd_mul_right dv _))) (by omega)
  have xa := Nat.le_mul_of_pos_right 26000000 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (26000000*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (26000000*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos (fun h => fc (h.trans (mul_dvd_mul_right (mul_dvd_mul_right dv _) _))) (by omega)
  have vd := lift vc pd.pos (fun h => fd (h.trans (mul_dvd_mul_right (mul_dvd_mul_right
    (mul_dvd_mul_right dv _) _) _))) (by omega)
  have sg : sigma 1 F = S := by rw [fac,sig,sm]
  have total : (∑ i ∈ (F*a*b*c*d).properDivisors, i) + F*a*b*c*d = S*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sg]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : S*(a+1)*(b+1)*(c+1)*(d+1) = 2*(F*a*b*c*d)+t := by omega
  have mult : g ∣ t := by
    have gh : g ∣ 2*(F*a*b*c*d) := by
      simp only [← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gf _) _) _) _
    apply (Nat.dvd_add_right gh).mp
    rw [← eq]
    repeat apply dvd_mul_of_dvd_left
    exact gs
  have low : 7 ≤ t := large.trans (Nat.le_of_dvd (by omega) mult)
  have aux (x : ℕ) (hx : 399 ≤ x) : 399*(x+1) ≤ 400*x := by omega
  have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
    (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le))) (aux d (ha.trans (ab.trans (bc.trans cd)).le))
  have top : t ≤ 26000000*a*b*c*d := by
    nlinarith only [Nat.mul_le_mul_left S est,Nat.mul_le_mul_right (a*b*c*d) cap,eq]
  have up : t ≤ 26000000*(a+1)*(b+1)*(c+1)*(d+1) :=
    top.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega)) (by omega)) (by omega))
  obtain ⟨s,hs,hsum⟩ := vd t low up
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos positive pa.pos) pb.pos) pc.pos) pd.pos
  have sub : s ⊆ (F*a*b*c*d).properDivisors := by
    have ref := mul_dvd_mul_right (mul_dvd_mul_right (mul_dvd_mul_right (mul_dvd_mul_right dv a) b) c) d
    intro i hi
    obtain ⟨di,li⟩ := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr ⟨di.trans ref,li.trans_le (Nat.le_of_dvd pos ref)⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨pos,(F*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩

private lemma powers {a b c d i j k l : ℕ} (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : 671^4 ≤ a*b*c*d) (bound : 26505171*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : 399 ≤ p) (he : 0 < e) : p*399^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 26505171 (base ha hi)) (base (by omega : 399 ≤ b) hj))
    (base (by omega : 399 ≤ c) hk)) (base (by omega : 399 ≤ d) hl)) bound
  have eq : 26505171*(a*399^(i-1))*(b*399^(j-1))*(c*399^(k-1))*(d*399^(l-1)) =
      26505171*(a*b*c*d)*399^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 26505171 vol)
      (Nat.pow_le_pow_right (by decide : 0 < 399) hlower)) h
    norm_num at h'
  omega

end Eleven61

open Eleven61 in
set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,hy,_⟩,⟨⟨z,ez⟩,_,⟨_,rfl,_,hz⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 3 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  change 2 ≤ ey at hy
  obtain rfl : 1 = ez := hz trivial
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  have a0 := pa.pos
  have b0 := pb.pos
  have c0 := pc.pos
  have d0 := pd.pos
  have pos : 0 < 189*11^ey*19*61^ev*a^i*b^j*c^k*d^l := by positivity
  have dv {u v : ℕ} (hu : u ≤ ey) (hv : v ≤ ev) :
      189*11^u*19*61^v*a*b*c*d ∣ 189*11^ey*19*61^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (mul_dvd_mul_right (Nat.mul_dvd_mul (dvd_refl _)
        (Nat.pow_dvd_pow 11 hu)) 19) (Nat.pow_dvd_pow 61 hv)) (one hi)) (one hj)) (one hk)) (one hl)
  have fit {u v : ℕ} (hu : u ≤ ey) (hv : v ≤ ev) := lt_of_le_of_lt (Nat.le_of_dvd pos (dv hu hv)) bound
  have pre {u v : ℕ} (hu : u ≤ ey) (hv : v ≤ ev) :=
    deficientTriple pa pb pc ha ab bc cd pos primitive (dv hu hv)
  have vol := volume (S := 52774400) (F := 26505171) (L := 671) pa pb pc ab bc cd (pre hy hv)
    (by decide) (by decide)
  have small : 26505171*a^i*b^j*c^k*d^l < 10^21 := by
    have hh : 26505171 ≤ 189*11^ey*19*61^ev :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_left 189
        (Nat.pow_le_pow_right (by decide : 0 < 11) hy))) (Nat.pow_le_pow_right (by decide : 0 < 61) hv)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)))) bound
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers ha ab bc cd hi hj hk hl vol small
  simp only [pow_one] at bound hw
  have y : ey < 4 := by
    by_contra! hy'
    exact excessVolume (F := 3207125691) (S := 6390464000) (L := 805) pa pb pc ab bc cd
      (pre hy' hv) (fit hy' hv) (by decide) (by decide) (by decide)
  have v : ev < 3 := by
    by_contra! hv'
    have h : 98625741291*a*b*c*d < 10^21 := fit hy hv'
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 98625741291 ha) (ha.trans ab.le)) (ha.trans (ab.trans bc).le))
      (ha.trans (ab.trans (bc.trans cd)).le)) h
    norm_num at h'
  rcases (show ey = 2 ∨ ey = 3 by omega) with rfl|rfl
  · rcases (show ev = 1 ∨ ev = 2 by omega) with rfl|rfl
    · exact finish (i := 2) (j := 1) (F := 26505171) (S := 52774400) (g := 7) pa pb pc pd ha ab bc cd
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bound hw
    · exact finish (i := 2) (j := 2) (F := 1616815431) (S := 3220089600) (g := 7) pa pb pc pd ha ab bc cd
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bound hw
  rcases (show ev = 1 ∨ ev = 2 by omega) with rfl|rfl
  · exact finish (i := 3) (j := 1) (F := 291556881) (S := 580915200) (g := 61) pa pb pc pd ha ab bc cd
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bound hw
  exact excessVolume (F := 17784969741) (S := 35445196800) (L := 852) pa pb pc ab bc cd
    (pre le_rfl le_rfl) (fit le_rfl le_rfl) (by decide) (by decide) (by decide)
