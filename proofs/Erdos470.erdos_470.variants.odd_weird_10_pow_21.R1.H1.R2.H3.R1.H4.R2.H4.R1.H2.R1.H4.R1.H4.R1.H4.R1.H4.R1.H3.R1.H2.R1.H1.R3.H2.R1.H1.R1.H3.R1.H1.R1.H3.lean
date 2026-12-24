import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/-! A divisor-sum interval from 19 covers the excess, except possibly 18.
   Deficiency of the penultimate prefix and AM–GM exclude cubes of 23 or 37.
   A square of either makes the excess a multiple of 42. With both to the
   first power there is at most one extra large-prime factor, and reducing
   the excess equation modulo 27 excludes that possibility. A factor sieve
   on the last two primes handles the squarefree tail. -/
namespace Pair37
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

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

private lemma join {n m p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (dv : n ∣ m) (ha : Rep n a) (hb : Rep m b) : Rep (m*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (dv.trans (Nat.dvd_mul_right _ _))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private def Span (L n : ℕ) : Prop := ∀ t, L ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (L n b u : ℕ) : Prop := ∀ t, L ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (L n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + (L-1) ≤ u) && certificate L n ds d (u+d)

private lemma extend {ds : List ℕ} {L n b u : ℕ} (w : Window L n b u)
    (h : certificate L n ds b u = true) : Span L n := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (by omega)
    exact ⟨s,fun i hi => (hs i hi).1,he⟩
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

private lemma seed : Span 19 7371 := by
  let ds : List ℕ := [1,3,7,9,13,21,27,39]
  have cert : ∀ t : Fin 102, 19 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 7371 ∧ i ≤ 39 := by decide
  apply extend (ds := [63,81,91,117,189,273,351,567,819,1053,2457]) (b := 39) (u := 101) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma low {B y : ℕ} (dv : 7371 ∣ B) (hy : y < 19) :
    ∃ k ≤ 2, k ≤ y ∧ Rep B (y-k) := by
  let ds : List ℕ := [1,3,7,9,13]
  have cert : ∀ y : Fin 19, ∃ k : Fin 3, k.val ≤ y.val ∧ reachable ds (y.val-k.val) = true := by
    decide +kernel
  obtain ⟨k,he,hr⟩ := cert ⟨y,hy⟩
  have sound : ∀ i ∈ ds, i ∣ 7371 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨k.val,by omega,he,s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private lemma digit (t : ℕ) : ∃ d ≤ 31, d%13 = t%13 ∧ Rep 567 d := by
  let ds : List ℕ := [1,3,7,9,21,27]
  have cert : ∀ i : Fin 13, ∃ v : Fin 32, v.val%13 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 567 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+31) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 31, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 5*t ≤ 4*(m*p^i)
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp i)))
    obtain ⟨d,hd,he,rep⟩ := digit t
    have le : d ≤ t := by omega
    have dl : p ∣ t-d := (Nat.modEq_iff_dvd' le).mp he
    have lower : L ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {B p : ℕ} (seed : Span 19 B) (dv : 7371 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(3*p+19) ≤ 4*B) (i : ℕ) : Span 19 (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-19) hp
    have hu : 5*((t-19)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 19+(t-19)%p+(t-19)/p*p = t := by
      rw [add_assoc,mul_comm ((t-19)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    obtain ⟨k,hk,hq,h⟩ : ∃ k ≤ 2, k ≤ (t-19)/p ∧ Rep (B*p^i) ((t-19)/p-k) := by
      by_cases big : 19 ≤ (t-19)/p
      · exact ⟨0,by decide,Nat.zero_le _,ih _ big hu⟩
      exact low (dv.trans d) (by omega)
    have kp := Nat.mul_le_mul_right p hk
    have lower := Nat.mul_le_mul_right p hq
    have eq' : 19+(t-19)%p+k*p+((t-19)/p-k)*p = t := by
      rw [Nat.sub_mul]
      omega
    exact eq' ▸ join hp fresh d (seed (19+(t-19)%p+k*p) (by omega) (by omega)) h

private def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight p i + p^(i+1)

private lemma expansion (p i : ℕ) : weight p i = ∑ j ∈ range (i+1), p^j := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [sum_range_succ,weight,ih]

private lemma sigma_step {n p : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (i : ℕ) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp,expansion]

private lemma exact_ratio (p i : ℕ) : weight p i*p+1 = weight p i+p*p^i := by
  induction i with
  | zero => simp [weight,add_comm]
  | succ i ih =>
    rw [weight,add_mul,add_right_comm,ih,mul_comm p (p^i),← pow_succ,mul_comm p (p^(i+1))]

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    have eq := exact_ratio p i
    rw [Nat.mul_sub,mul_one]; omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma sig13 : sigma 1 (3^4*7*13^2) = 177144 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*7) (13^2)),
    append_prime (p := 7) (by decide) (by decide), sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow Nat.prime_three]
  decide

private lemma sig23 : sigma 1 2203929 = 4251456 := by
  have s : sigma 1 23 = 24 := by
    rw [sigma_one_apply 23,(by decide : Nat.Prime 23).divisors]
    decide
  exact sigma_mul sig13 s (by decide) (by decide) (by decide)

private lemma sig37 : sigma 1 37 = 38 := by
  rw [sigma_one_apply 37,(by decide : Nat.Prime 37).divisors]
  decide

private lemma sum81545373 : sigma 1 81545373 = 161555328 :=
  sigma_mul sig23 sig37 (by decide) (by decide) (by decide)

private lemma cube23 : sigma 1 43137502317 = 85624323840 := by
  have s : sigma 1 (23^3) = 12720 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
  have h : sigma 1 1165878441 = 2253271680 := sigma_mul sig13 s (by decide) (by decide) (by decide)
  exact sigma_mul h sig37 (by decide) (by decide) (by decide)

private lemma cube37 : sigma 1 111635615637 = 221330799360 := by
  have s : sigma 1 (37^3) = 52060 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    decide
  exact sigma_mul sig23 s (by decide) (by decide) (by decide)

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 111 ≤ p) : ¬ p ∣ 81545373 := by
  change ¬ p ∣ 3^4*7*13^2*23*37
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow a)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 13 < p) (hp.dvd_of_dvd_pow a)
  all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma lower {n a b c d : ℕ} (pa : a.Prime) (pb : b.Prime)
    (ha : 111 ≤ a) (ab : a < b) (bc : b < c)
    (dv : 81545373*a*b*c*d ∣ n) (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    211 ≤ b := by
  have fb : ¬ b ∣ 81545373*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have k := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (show 0 < 81545373 by decide) pa.pos) pb.pos)
    (show 1 < c by omega) ((Nat.dvd_mul_right _ d).trans dv)
  rw [append_prime pb fb,append_prime pa (fresh pa ha),sum81545373] at k
  by_contra! small
  have r := Nat.mul_le_mul (show 211*a ≤ 210*(a+1) by omega) (show 211*b ≤ 210*(b+1) by omega)
  nlinarith only [r,k,Nat.zero_le (a*b)]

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

private lemma volume {n F a b c d S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 111 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (factor : ∃ e : ℕ, 0 < e ∧ (e = 1 ∨ e = 23^2 ∨ e = 37^2) ∧ F = 81545373*e) (dv : F*a*b*c*d ∣ n)
    (sm : sigma 1 F = S) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) : L^4 ≤ a*b*c*d := by
  obtain ⟨e,ep,eh,eq⟩ := factor
  have free {p : ℕ} (pp : p.Prime) (h : 111 ≤ p) : ¬ p ∣ F := by
    rw [eq,pp.dvd_mul]
    apply not_or_intro (fresh pp h)
    rcases eh with rfl|rfl|rfl
    · exact Nat.not_dvd_of_pos_of_lt ep (by omega)
    all_goals exact fun he => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow he)
  have fp : 0 < F := eq.symm ▸ Nat.mul_pos (by decide) ep
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega)),sm] at sub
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

private lemma powers {a b c d i j k l : ℕ} (ha : 111 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : 315^4 ≤ a*b*c*d) (bound : 81545373*a^i*b^j*c^k*d^l < 10^21) :
    i+j+k+l ≤ 5 := by
  have base {p e : ℕ} (hp : 111 ≤ p) (he : 0 < e) : p*111^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 81545373 (base ha hi)) (base (by omega : 111 ≤ b) hj))
    (base (by omega : 111 ≤ c) hk)) (base (by omega : 111 ≤ d) hl)) bound
  have eq : 81545373*(a*111^(i-1))*(b*111^(j-1))*(c*111^(k-1))*(d*111^(l-1)) =
      81545373*(a*b*c*d)*111^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 2 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 81545373 vol)
      (Nat.pow_le_pow_right (by decide : 0 < 111) hlower)) h
    norm_num at h'
  omega

private lemma residue {p i : ℕ} (pp : p.Prime) (ph : 3 < p) (hi : 0 < i) (h : i ≤ 2) (ok : ¬3 ∣ weight p i) :
    weight p i % 3 = 3-i := by
  have ht := Nat.mod_lt p (show 0 < 3 by decide)
  have hp : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
  rw [Nat.dvd_iff_mod_eq_zero] at ok
  obtain rfl|rfl : i = 1 ∨ i = 2 := by omega
  · simp only [weight,Nat.reduceAdd,pow_one] at ok ⊢
    omega
  · simp only [weight,Nat.reduceAdd,pow_one,pow_two] at ok ⊢
    rw [Nat.add_mod,Nat.add_mod 1 p,Nat.mul_mod] at ok ⊢
    rcases (show p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 by omega) with e|e|e <;> simp [e] at ok ⊢

private lemma no_square {a b c d i j k l : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 3 < a) (hb : 3 < b) (hc : 3 < c) (hd : 3 < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (limit : i+j+k+l ≤ 5)
    (eq : 161555328*weight a i*weight b j*weight c k*weight d l =
      2*(81545373*a^i*b^j*c^k*d^l)+18) : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  let T := 17950592*weight a i*weight b j*weight c k*weight d l
  have e : T = 2*(9060597*a^i*b^j*c^k*d^l)+2 := by
    unfold T
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    convert eq using 1 <;> ring
  have m : T % 3 = 2 := by
    rw [e]
    have h : 3 ∣ 2*(9060597*a^i*b^j*c^k*d^l) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    omega
  have n : ¬ 3 ∣ T := by omega
  simp only [T,Nat.prime_three.dvd_mul,not_or] at n
  unfold T at m
  rw [Nat.mul_mod,Nat.mul_mod _ (weight c k),Nat.mul_mod _ (weight b j),Nat.mul_mod 17950592,
    residue pa ha hi (by omega) n.1.1.1.2,residue pb hb hj (by omega) n.1.1.2,residue pc hc hk (by omega) n.1.2,
    residue pd hd hl (by omega) n.2] at m
  by_cases h : i+j+k+l ≤ 4
  · omega
  have vals : (i = 2 ∧ j = 1 ∧ k = 1 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 1 ∧ l = 1) ∨
      (i = 1 ∧ j = 1 ∧ k = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 2) := by omega
  rcases vals with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> norm_num at m

private lemma final_digit {F t o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (hk : 18 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (exclude : K = 18 → 2*(F*t^o)+18 = sigma 1 F*weight t o → False)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have gap : sigma 1 F + 18 ≤ 2*F := by
    have gd : K ∣ 2*F-sigma 1 F := Nat.dvd_sub two multiple
    have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
    omega
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have sig := sigma_step tp fresh o
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he] at sig
  have eq : 2*F*t^o+x = sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have ab : 2*F*t^o < sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have frac : (2*F*t^o+x)*(t-1) ≤ sigma 1 F*(t*t^o) := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (single_ratio tp.pos le_rfl)
  have carry : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  have g : K ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_left two (t^o))).mp
    (eq.symm ▸ dvd_mul_of_dvd_left multiple (weight t o))
  by_cases hx : 19 ≤ x
  · exact contradict_weird hw pos he (by omega) (grow seed dv tp.pos fresh carry o x hx cap)
  have ge := Nat.le_of_dvd (by omega : 0 < x) g
  apply exclude (by omega)
  rw [← mul_assoc,← show x = 18 by omega]
  exact eq

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 4341519 ≤ F) (hk₀ : 18 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 111 ≤ q) (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (exclude : K = 18 → sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+18 → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 447000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 35 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 447000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
    norm_num at z
  have fq' : ¬ r ∣ F*q^k := prime_step rp fr qp.pos (by omega)
  have fs' : ¬ s ∣ F*q^k*r^l := prime_step sp (prime_step sp fs qp.pos (by omega)) rp.pos (by omega)
  have ft' : ¬ t ∣ F*q^k*r^l*s^m := prime_step tp
    (prime_step tp (prime_step tp ft qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have d₁ := dvd_mul_of_dvd_left dv (q^k)
  have d₂ := dvd_mul_of_dvd_left d₁ (r^l)
  have d₃ := dvd_mul_of_dvd_left d₂ (s^m)
  have a := Nat.le_mul_of_pos_right F (pow_pos qp.pos k)
  have b := Nat.le_mul_of_pos_right (F*q^k) (pow_pos rp.pos l)
  have c := Nat.le_mul_of_pos_right (F*q^k*r^l) (pow_pos sp.pos m)
  have wq := grow seed dv qp.pos fq (by omega) k
  have wr := grow wq d₁ rp.pos fq' (by omega) l
  have ws := grow wr d₂ sp.pos fs' (by omega) m
  refine final_digit ws d₃ (by omega) hk₀ ?_ ?_ tp ft' (by omega) ho ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun e h => exclude e h.symm

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 100) == 1 && Nat.gcd (a+1) 77441 == 1

private def candidates : List ℕ :=
  [127,151,157,163,193,199,211,241,271,277,283,313,331,373,
    379,397,409,421,439,457,463,487,499,523,541,547,577,607,
    613,619,631,661,673,691,709,733,751,757,787,823,829,859,
    877,907,967,991,997,1009,1033,1051,1069,1087,1093,1123,1129,1153,
    1171,1201,1213,1237,1249,1279,1291,1297,1303,1321,1327,1381,1423,1447,
    1453,1459,1489,1531,1543,1549,1579,1597,1621,1657,1669,1699,1723,1753,
    1759,1783,1789,1801,1831,1867,1873,1879,1933,1951,1993,1999,2011,2017,
    2083,2089,2137,2143,2179,2203,2221,2251,2269,2311,2341,2347,2371,2377,
    2383,2389,2467,2473,2503,2539,2551,2557,2593,2647,2671,2683,2689,2707,
    2719,2731,2749,2767,2791,2797,2803,2857,2887,2917,2971,3001,3019,3049,
    3061,3109,3169,3187,3217,3229,3253,3259,3271,3307,3313,3319,3343,3361,
    3391,3433,3463,3469,3511,3517,3529,3547,3559,3571,3607,3631,3637,3643,
    3673,3697,3727,3733,3739,3823,3853,3889,3907,3931,3943,3967,4021,4027,
    4051,4057,4099,4111,4153,4177,4201,4219,4243,4261,4273,4327,4357,4363,
    4441,4447,4483,4519,4561,4567,4597,4603,4621,4639,4651,4657,4663,4723,
    4729,4789,4813,4831,4903,4909,4933,4951,4987,4993,4999,5023,5077,5101,
    5107,5113,5119,5167,5209,5227,5233,5281,5323,5413,5419,5437,5443,5449,
    5479,5503,5521,5527,5569,5581,5647,5653,5659,5689,5701,5737,5743,5779,
    5791,5821,5827,5839,5857,5869,5881,5923,6007,6037,6043,6073,6079,6091,
    6121,6133,6151,6199,6211,6217,6247,6277,6337,6361,6367,6373,6379,6427,
    6451,6469,6529,6547,6553,6571,6619,6637,6661,6673,6679,6703,6709,6763,
    6781,6793,6823,6829,6841,6871,6883,6907,6949,6961,6997,7039,7057,7159,
    7207,7213,7219,7243,7297,7309,7333,7351,7369,7393,7411,7417,7459,7477,
    7507,7537,7549,7561,7603,7639,7687,7717,7723,7753,7759,7789,7873,7879,
    7927,7933,7963,8011,8017,8053,8089,8101,8167,8179,8191,8209,8221,8263,
    8269,8311,8317,8353,8377,8389,8419,8431,8443,8461,8467,8521,8563,8599,
    8629,8641,8677,8689,8713,8719,8737,8779,8803,8821,8863,8887,8893,8929,
    8941,8971,9007,9013,9049,9067,9091,9103,9109,9133,9157,9181,9187,9241,
    9277,9283,9319,9343,9349,9391,9403,9433,9439,9511,9601,9643,9649,9661,
    9679,9721,9733,9739,9769,9781,9787,9811,9817,9829,9859,9871,9901,9907,
    9949,9973,10039,10069,10099,10111,10141,10159,10201,10267,10273,10333,10357,10369,
    10453,10459,10501,10531,10567,10609,10627,10651,10657,10663,10687,10753,10771,10831,
    10837,10861,10903,10909,10939,10957,10987,11047,11071,11083,11113,11119,11149,11161,
    11197,11239,11251,11287,11299,11317,11329,11383,11443,11449,11467,11497,11503,11527,
    11551,11587,11593,11677,11701,11719,11743,11779,11827,11833,11863,11887,11923,11953,
    11971,12007,12043,12049,12073,12091,12157,12163,12211,12241,12253,12289,12301,12343,
    12379,12391,12409,12421,12433,12451,12457,12517,12541,12547,12553,12577,12589,12601,
    12619,12637,12703,12721,12757,12763,12769,12799,12829,12841,12853,12889,12919,12967,
    12979,13003,13009,13081,13093,13099,13147,13177,13183,13219,13231,13249,13267,13291,
    13297,13309,13381,13399,13417,13513,13567,13591,13627,13633,13669,13681,13687,13693,
    13711,13723,13729,13759,13807,13843,13879,13903,13921,13933,13963,14011,14017,14071,
    14107,14149,14173,14197,14317,14323,14341,14347,14389,14401,14407,14431,14437,14449,
    14479,14551,14557,14563,14593,14653,14659,14683,14731,14737,14779,14803,14821,14827,
    14851,14869,14887,14929,14983,15013,15031,15061,15073,15121,15139,15151,15187,15193,
    15199,15241,15277,15289,15307,15319,15331,15349,15361,15373,15439,15451,15481,15493,
    15541,15559,15583,15601,15607,15619,15643,15649,15661,15667,15727,15733,15739,15787,
    15817,15877,15901,15907,15913,15919,15943,15991,16033,16063,16069,16087,16111,16129,
    16189,16231,16273,16333,16339,16363,16369,16381,16411,16417,16447,16453,16459,16567,
    16573,16633,16657,16693,16699,16741,16747,16759,16831,16837,16843,16867,16879,16903,
    16921,16963,16987,16993,17011,17041,17047,17053,17077,17113,17137,17161,17209,17239,
    17257,17293,17299,17377,17383,17431,17449,17467,17473,17491,17509,17539,17551,17581,
    17599,17623,17659,17683,17707,17713,17749,17761,17767,17791,17827,17839,17851,17869,
    17881,17911,17923,17929,17959,17971,17977,18013,18049,18061,18079,18097,18127,18133,
    18181,18211,18217,18223,18229,18253,18289,18301,18313,18379,18397,18427,18439,18457,
    18481,18517,18523,18541,18553,18637,18643,18679,18691,18757,18769,18793,18919,18973,
    19009,19051,19069,19087,19141,19153,19177,19183,19219,19231,19237,19267,19309,19321,
    19381,19423,19429,19441,19471,19477,19483,19489,19507,19519,19531,19597,19699,19717,
    19729,19777,19801,19813,19819,19843,19861,19867,19891,19897,19927,19939,20011,20023,
    20029,20107,20113,20143,20161,20233,20269,20287,20323,20347,20353,20359,20389,20407,
    20413,20431,20437,20443,20479,20521,20533,20563,20599,20611,20641,20701,20707,20731,
    20743,20749,20809,20857,20899,20947,20959,20983,20989,21001,21019,21031,21037,21061,
    21079,21121,21157,21169,21187,21193,21211,21247,21277,21283,21313,21379,21487,21493,
    21499,21523,21529,21577,21583,21589,21613,21649,21661,21673,21691,21733,21739,21751,
    21799,21817,21823,21841,21859,21871,21877,21961,21991,21997,22003,22027,22039,22093,
    22111,22123,22129,22153,22159,22201,22261,22279,22291,22303,22369,22381,22453,22501,
    22531,22543,22549,22573,22621,22639,22657,22663,22669,22699,22741,22783,22807]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma candidates_eq :
    candidates = (List.range' 115 3795 6).filter allowed := by decide +kernel

/- The two smaller primes a,b determine T=σ(Bab), A=2Bab−T and C=T²+A(T−18).
The ordered pair c<d makes Ac<2T and (Ac−T)(Ad−T)=C. -/
private def testThird (A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c) || (C % (A*c-T) != 0 && testThird A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 161555328*(a+1)*(b+1)
    let A := 163090746*a*b-T
    decide (10^21 ≤ 81545373*a*b^3) ||
      ((decide (b ≤ a) || testThird A T (T*T+A*(T-18)) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (6*z+1) || testSecond (6*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 6)

private lemma candidate {a : ℕ} (ha : 111 ≤ a) (hu : a < 22884)
    (res : a = 6*(a/6)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/6-19,by omega,by omega⟩,ok⟩

private lemma third_sound {A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : 81545373*a*b^3 < 10^21) (tdef : T = 161555328*(a+1)*(b+1))
    (adef : A = 163090746*a*b-T) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ T*T+A*(T-18) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (81545373*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {k z w : ℕ} (ok : first k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed (6*w+1) = true) : testSecond (6*w+1) candidates = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 2500000 in
private lemma exception_test {a b c d : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 111 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 81545373*a*b*c*d < 10^21) (hb : 211 ≤ b)
    (h₀ : 161555328*(a+1)*(b+1)*(c+1)*(d+1) = 2*(81545373*a*b*c*d)+18)
    (cert : first 9 19 = true) : False := by
  have eq : 17950592*(a+1)*(b+1)*(c+1)*(d+1) = 2*(9060597*a*b*c*d)+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    convert h₀ using 1 <;> ring
  let M := 17950592*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(9060597*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 111 ≤ p) (div : p+1 ∣ M) :
      p = 6*(p/6)+1 := by
    have odd := pp.eq_two_or_odd
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    have ne : ¬3 ∣ p+1 := by
      intro h
      have h' := h.trans div
      unfold M at h'
      omega
    have cases : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by omega
    rcases cases with h|h|h <;> omega
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hd' : d+1 ∣ M := Nat.dvd_mul_left _ _
  have ra := mod3 pa ha ha'
  have rb := mod3 pb (by omega) hb'
  have rc := mod3 pc (by omega) hc'
  have rd := mod3 pd (by omega) hd'
  have good {p : ℕ} (pp : p.Prime) (ph : 111 ≤ p) (div : p+1 ∣ M) : allowed p = true := by
    have hp : Nat.gcd p (Nat.factorial 100) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 77441
    have h₁ := (Nat.gcd_dvd_left (p+1) 77441).trans div
    have h₂ : 77441 ∣ 2*(9060597*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    unfold M at h₁
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 77441 ∣ 1 := Nat.dvd_gcd hd h₁
    simp [allowed,hp,Nat.eq_one_of_dvd_one h₃]
  have ah : a < 1872 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 81545373 low) (low.trans ab.le)) (by omega : 1872 ≤ c))
      (by omega : 1872 ≤ d)) bound
    norm_num at h
  have ch : c < 22884 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 81545373 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 81545373*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have ga := good pa ha ha'
  have mb := candidate (by omega : 111 ≤ b) (by omega) rb (good pb (by omega) hb')
  have mc := candidate (by omega : 111 ≤ c) ch rc (good pc (by omega) hc')
  have ok := first_sound (w := a/6) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 161555328*(a+1)*(b+1)
  let A := 163090746*a*b-T
  have hT : 18 < T := by
    unfold T
    nlinarith only [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 163090746*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + 18 = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi
  refine ⟨A*d-T,?_⟩
  have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
  have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
  have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
  have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
  nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]

private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows19 : first 1 19 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows21 : first 0 21 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows22 : first 0 22 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows23 : first 1 23 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows25 : first 0 25 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows26 : first 0 26 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows27 : first 2 27 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows31 : first 2 31 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows35 : first 4 35 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows51 : first 5 51 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows83 : first 6 83 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows147 : first 6 147 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows211 : first 6 211 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows275 : first 6 275 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows339 : first 6 339 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows403 : first 6 403 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private lemma rows467 : first 6 467 = true := by decide +kernel

private lemma all_rows : first 9 19 = true :=
  (combine (combine (combine (combine (combine (combine (combine (combine rows19
    (combine rows21 rows22))
    (combine rows23
    (combine rows25 rows26)))
    (combine rows27 rows31)) rows35) rows51) rows83)
    (combine rows147 rows211))
    (combine (combine rows275 rows339)
    (combine rows403 rows467)))

private lemma carry (v w : ℕ) :
    Span 19 (3^4*7*13^2*23^v*37^w) := by
  have s := start (i := 2) (by decide)
  have g : ¬37 ∣ 567*13^2*23^v := prime_step (by decide) (by decide) (by decide) (by decide)
  have dv : 7371 ∣ 567*13^2 := by decide
  have f := grow s dv (p := 23) (by decide) (by decide) (by decide) v
  have le := Nat.le_mul_of_pos_right (567*13^2) (pow_pos (show 0 < 23 by decide) v)
  exact grow f (dvd_mul_of_dvd_left dv _) (by decide) g (by omega) w

private lemma divisibility {v w : ℕ} (hv : 1 ≤ v) (hw : 1 ≤ w) (cv : v ≤ 2) (cw : w ≤ 2) :
    ∃ K : ℕ, 18 ≤ K ∧ K ∣ 2*(3^4*7*13^2*23^v*37^w) ∧ K ∣ sigma 1 (3^4*7*13^2*23^v*37^w) ∧
      (K = 18 → v = 1 ∧ w = 1) := by
  have g : ¬37 ∣ 3^4*7*13^2*23^v := prime_step (by decide) (by decide) (by decide) (by decide)
  rw [sigma_step (by decide : Nat.Prime 37) g,sigma_step (by decide : Nat.Prime 23) (by decide),sig13]
  obtain rfl|rfl : v = 1 ∨ v = 2 := by omega
  all_goals obtain rfl|rfl : w = 1 ∨ w = 2 := by omega
  · exact ⟨18,by decide⟩
  all_goals exact ⟨42,by decide⟩

end Pair37

open Pair37 ArithmeticFunction in
set_option maxHeartbeats 2800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,hz,_⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  obtain rfl : 2 = ey := hy trivial
  change 1 ≤ ez at hz
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have div {v w : ℕ} (g : v ≤ ez) (h : w ≤ ev) :
      3^4*7*13^2*23^v*37^w*a*b*c*d ∣ 3^4*7*13^2*23^ez*37^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 23 g))
        (Nat.pow_dvd_pow 37 h)) (one hi)) (one hj)) (one hk)) (one hl)
  have pos : 0 < 3^4*7*13^2*23^ez*37^ev*a^i*b^j*c^k*d^l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos
      (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  have h23 : ez ≤ 2 := by
    by_contra! h
    have vol := volume (L := 394) pa pb pc ha ab bc cd pos primitive
      ⟨23^2,by decide,by decide,by decide⟩ (div (by omega : 3 ≤ ez) hv) cube23 (by decide) (by decide)
    have fit : 43137502317*a*b*c*d < 10^21 :=
      lt_of_le_of_lt (Nat.le_of_dvd pos (div (by omega : 3 ≤ ez) hv)) bound
    simp only [mul_assoc] at vol fit
    omega
  have h37 : ev ≤ 2 := by
    by_contra! h
    have vol := volume (L := 342) pa pb pc ha ab bc cd pos primitive
      ⟨37^2,by decide,by decide,by decide⟩ (div hz (by omega : 3 ≤ ev)) cube37 (by decide) (by decide)
    have fit : 111635615637*a*b*c*d < 10^21 :=
      lt_of_le_of_lt (Nat.le_of_dvd pos (div hz (by omega : 3 ≤ ev))) bound
    simp only [mul_assoc] at vol fit
    omega
  have free {p : ℕ} (pp : p.Prime) (h : 111 ≤ p) : ¬p ∣ 3^4*7*13^2*23^ez*37^ev := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    rw [pp.dvd_mul]
    exact not_or_intro (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3^4 < p))
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 7 < p))
  have dv : 7371 ∣ 3^4*7*13^2*23^ez*37^ev :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have big : 4341519 ≤ 3^4*7*13^2*23^ez*37^ev :=
    le_trans (show 4341519 ≤ 3^4*7*13^2*23*37 by decide) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : ez ≠ 0) _)) (Nat.le_self_pow (by omega : ev ≠ 0) _))
  obtain ⟨K,lo,dm,ds,eq⟩ := divisibility hz hv h23 h37
  refine regular (carry ez ev) dv big lo dm ds pa pb pc pd (free pa ha) (free pb (by omega))
    (free pc (by omega)) (free pd (by omega)) ha ab bc cd hi hj hk hl ?_ bound hw primitive
  intro ke he
  obtain ⟨rfl,rfl⟩ := eq ke
  have bl := lower pa pb ha ab bc (d := d) (div le_rfl le_rfl) pos primitive
  have vol := volume (L := 315) pa pb pc ha ab bc cd pos primitive
    ⟨1,by decide,by decide,by decide⟩ (div le_rfl le_rfl) sum81545373 (by decide) (by decide)
  have lim := powers ha ab bc cd hi hj hk hl vol bound
  change sigma 1 81545373 * weight a i * weight b j * weight c k * weight d l =
    2*(81545373*a^i*b^j*c^k*d^l)+18 at he
  rw [sum81545373] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := no_square pa pb pc pd (by omega) (by omega) (by omega) (by omega) hi hj hk hl lim he
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at he
  simp only [pow_one] at bound
  exact exception_test pa pb pc pd ha ab bc cd bound bl he all_rows
