import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1
-- Credit: @para1lel

/-! Apply the six slot hypotheses, leaving the cases with first prime 23.
For a single factor 5, the next prime is at most 41 and every possible
excess is a multiple of six. Construct a divisor-sum interval from 45pq.
For higher powers of 5, use the interval from 225p. Only 2 and 22 can be
missing. Exclude them by bounding the fourth prime, filtering by common
divisors and testing the equation for the final prime power. -/
namespace Odd19i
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

private lemma seed23 : Span 23 (225*23) := by
  let ds : List ℕ := [1,3,5,9,15,23,25,45,69,75]
  have cert : ∀ t : Fin 179, 23 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225*23 ∧ i ≤ 75 := by decide
  apply extend (ds := [115,207,225,345,575,1035,1725]) (b := 75) (u := 178) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma first_digits {p : ℕ} (hp : p = 23) (t : ℕ) :
    ∃ d ≤ 83, d%p = t%p ∧ Rep 225 d := by
  let ds : List ℕ := [1,3,5,9,15,25,45,75]
  have cert : ∀ i : Fin 23, i.val < p →
      reachable ds i.val = true ∨ (i.val+p ≤ 83 ∧ reachable ds (i.val+p) = true) := by
    subst p; decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep 225 u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => sound i (hs i hi),he⟩
  have lt := Nat.mod_lt t (by omega : 0 < p)
  rcases cert ⟨t%p,by omega⟩ lt with h|⟨h,k⟩
  · exact ⟨_,by omega,Nat.mod_eq_of_lt lt,rep h⟩
  · exact ⟨_,h,by change (t%p+p)%p = t%p; simp,rep k⟩

private lemma five_digit (t : ℕ) : ∃ d ≤ 12, d%5 = t%5 ∧ Rep 9 d := by
  have cert : ∀ i : Fin 5, ∃ v : Fin 13, v.val%5 = i.val ∧ reachable [1,3,9] v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ([1,3,9] : List ℕ), i ∣ 9 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := [1,3,9]) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

/-- For a repeated prime, reserve a set of digits free of that prime. -/
private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+83) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 83, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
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

private lemma first {p : ℕ} (hp : p = 23) (a i : ℕ) :
    Span 23 (9*5^(a+2)*p^(i+1)) := by
  have base : Span 23 (225*p) := by
    exact hp ▸ seed23
  have fresh : ¬ p ∣ 225 := by subst p; decide
  have h := repeat_power base (by omega) fresh (Nat.dvd_mul_right _ _) (by omega) (first_digits hp) i
  have digits : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  have wide : 5*(23*5+83) ≤ 4*(225*p*p^i) := by
    have := Nat.le_mul_of_pos_right (225*p) (pow_pos (by omega : 0 < p) i)
    omega
  have d : 9 ∣ 225*p*p^i := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  rw [show 9*5^(a+2)*p^(i+1) = 225*p*p^i*5^a by rw [pow_add,pow_succ p]; ring]
  exact repeat_power h (by decide) (by decide) d wide digits a

/-- Any missing coefficient below 23 is preceded by an attainable one. -/
private lemma adjacent {n y : ℕ} (dv : 225 ∣ n) (h : y < 23) :
    Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 23, reachable ds t.val = true ∨
      (0 < t.val ∧ reachable ds (t.val-1) = true) := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩
  rcases cert ⟨y,by omega⟩ with k|⟨g,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨g,rep k⟩

private lemma grow {L B p : ℕ} (seed : Span L B)
    (low : ∀ y, y < L → Rep B y ∨ (0 < y ∧ Rep B (y-1))) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(2*p+L) ≤ 4*B) (i : ℕ) : Span L (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-L) hp
    have hu : 5*((t-L)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : L+(t-L)%p+(t-L)/p*p = t := by
      rw [add_assoc,mul_comm ((t-L)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    have near : Rep (B*p^i) ((t-L)/p) ∨ (0 < (t-L)/p ∧ Rep (B*p^i) ((t-L)/p-1)) := by
      by_cases big : L ≤ (t-L)/p
      · exact Or.inl (ih _ big hu)
      rcases low _ (by omega : (t-L)/p < L) with h|⟨h,k⟩
      · exact Or.inl (enlarge h d)
      exact Or.inr ⟨h,enlarge k d⟩
    rcases near with k|⟨g,k⟩
    · exact eq ▸ join hp fresh d (seed (L+(t-L)%p) (by omega) (by omega)) k
    · have eq' : L+(t-L)%p+p+((t-L)/p-1)*p = t := by
        rw [Nat.sub_mul,one_mul]
        have := Nat.le_mul_of_pos_left p g
        omega
      exact eq' ▸ join hp fresh d (seed (L+(t-L)%p+p) (by omega) (by omega)) k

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

private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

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

private lemma scale {p a i T M B C : ℕ} (h : T*B ≤ C*M) (pp : 0 < p) (hp : a ≤ p) :
    (T*weight p i)*(B*(a-1)) ≤ (C*a)*(M*p^i) := by
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul h (single_ratio (i := i) pp hp)

private lemma parity {p : ℕ} (pp : p.Prime) (lo : 23 ≤ p) : 2 ∣ weight p 1 := by
  have h := pp.eq_two_or_odd.resolve_left (by omega)
  simp [weight]
  omega

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 23 ≤ p) : ¬p ∣ 9*5^e := by
  rw [pp.dvd_mul]
  exact not_or_intro (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
    sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  have fp : ¬ p ∣ 9*5^e :=
    avoids e pp (by omega)
  have fq : ¬ q ∣ 9*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  rw [sigma_step up fu o,
      sigma_step tp ft m,
      sigma_step sp fs l,
      sigma_step rp fr k,
      sigma_step qp fq j,
      sigma_step pp fp i,
      sigma_step (show Nat.Prime 5 by decide) (by decide : ¬5 ∣ 9) e]
  have h : sigma 1 9 = 13 := by
    rw [sigma_one_apply]; decide +kernel
  rw [h]

private lemma gap {p a b : ℕ} (pp : p.Prime) (h : a ≤ p)
    (test : ∀ t : Fin b, a ≤ t.val → ¬t.val.Prime) : b ≤ p := by
  by_contra! bad
  exact test ⟨p,bad⟩ h pp

private lemma transport {T M A B C D : ℕ} (hp : 0 < A) (h : T*A ≤ B*M) (hc : B*C ≤ D*A) :
    T*C ≤ D*M := by
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm T,mul_right_comm D]
  apply le_trans (Nat.mul_le_mul_right C h)
  rw [mul_right_comm B]
  exact Nat.mul_le_mul_right _ hc

private lemma upper {e p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 47 ≤ t) (hu : 53 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 53) (i := o) (scale (a := 47) (i := m) (scale (a := 43) (i := l) (scale (a := 41) (i := k) (scale (a := 37) (i := j) (scale (a := 23) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*12730798080 ≤ 242923179395*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 12730798080) g (by decide)

private lemma too_late {e p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 525 ≤ s) (ht : 525 ≤ t) (hu : 525 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 525) (i := o) (scale (a := 525) (i := m) (scale (a := 525) (i := l) (scale (a := 41) (i := k) (scale (a := 37) (i := j) (scale (a := 23) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*18232197857280 ≤ 328174387734375*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 18232197857280) g (by decide)

private lemma bounds {e p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 47 ≤ t) (hu : 53 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    e ≤ 15 ∧ i ≤ 7 ∧ j ≤ 7 ∧ k ≤ 7 ∧ l ≤ 7 ∧ m ≤ 7 ∧ o ≤ 7 ∧ (i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 ∨ o = 1) := by
  have base := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := hp.trans (Nat.le_self_pow (by omega : i ≠ 0) p)
  have gq := hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q)
  have gr := hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r)
  have gs := hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s)
  have gt := ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t)
  have gu := hu.trans (Nat.le_self_pow (by omega : o ≠ 0) u)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 16 ≤ e))) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬9*5^16*23*37*41*43*47*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 23^8 ≤ p^i from (Nat.pow_le_pow_left hp 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*23^8*37*41*43*47*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (show 37^8 ≤ q^j from (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*23*37^8*41*43*47*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (show 41^8 ≤ r^k from (Nat.pow_le_pow_left hr 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gs)) (gt)) (gu)
    exact (show ¬225*23*37*41^8*43*47*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (show 43^8 ≤ s^l from (Nat.pow_le_pow_left hs 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gt)) (gu)
    exact (show ¬225*23*37*41*43^8*47*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (show 47^8 ≤ t^m from (Nat.pow_le_pow_left ht 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gu)
    exact (show ¬225*23*37*41*43*47^8*53 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (gt)) (show 53^8 ≤ u^o from (Nat.pow_le_pow_left hu 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬225*23*37*41*43*47*53^8 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 23^2 ≤ p^i from (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 37^2 ≤ q^j from (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 41^2 ≤ r^k from (Nat.pow_le_pow_left hr 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 43^2 ≤ s^l from (Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 47^2 ≤ t^m from (Nat.pow_le_pow_left ht 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 53^2 ≤ u^o from (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬225*23^2*37^2*41^2*43^2*47^2*53^2 < 10^21 by decide) (h.trans_lt size)

private lemma width {T B u o : ℕ} (hu : 1 < u) (b : 1000 ≤ B)
    (gap : 6 ∣ T) (dv : 3 ∣ B) (defic : T < 2*B)
    (ab : 2*(B*u^o) < T*weight u o) : 5*(2*u+35) ≤ 4*B := by
  have dm : 6 ∣ 2*B := Nat.mul_dvd_mul (dvd_refl 2) dv
  have d : T+6 ≤ 2*B := by omega
  have k := Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < u-1)
  rw [← mul_assoc 2 B, mul_assoc T] at k
  have lt := k.trans_le (Nat.mul_le_mul_left T (single_ratio (i := o) (by omega : 0 < u) (le_refl u)))
  rw [mul_assoc (2*B), mul_comm (u^o), ← mul_assoc, ← mul_assoc] at lt
  have core := lt_of_mul_lt_mul_right lt (Nat.zero_le _)
  rw [Nat.mul_sub,mul_one] at core
  have h := Nat.mul_le_mul_right u d
  rw [add_mul] at h
  omega

private lemma cover {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 47 ≤ t) (hu : 53 ≤ u)
    (hp' : p = 23) (small : s < 525) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ab : 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (sig : sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) : Span 23 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have fq : ¬ q ∣ 9*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 : Span 23 (9*5^e*p^i) := by
    obtain ⟨a,ha⟩ : ∃ a, e = a+2 := ⟨e-2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, i = b+1 := ⟨i-1,by omega⟩
    rw [ha,hb]
    exact first hp' a b
  have g0 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have d0 : 225 ∣ 9*5^e := Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)
  have g1 := Nat.mul_le_mul g0 (hp.trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have d1 := dvd_mul_of_dvd_left d0 (p^i)
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have d2 := dvd_mul_of_dvd_left d1 (q^j)
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have wide : 5*(2*u+23) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) := by
    by_cases simple : i = 1
    · suffices 5*(2*u+35) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) by omega
      refine width (T := 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ ?_ ?_ ab
      · iterate 4 apply dvd_mul_of_dvd_left
        rw [simple,hp']
        exact dvd_mul_of_dvd_right (by decide : 6 ∣ weight 23 1) _
      · exact dvd_trans (by decide : 3 ∣ 225) d5
      · have h := prim (9*5^e*p^i*q^j*r^k*s^l*t^m) (Nat.mem_properDivisors.mpr ⟨Nat.dvd_mul_right _ _,by
          have grow := hu.trans (Nat.le_self_pow (by omega : o ≠ 0) u)
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < u^o) (by omega : 0 < 9*5^e*p^i*q^j*r^k*s^l*t^m)⟩)
        rw [sigma_step up fu o] at sig
        have eq := Nat.eq_of_mul_eq_mul_right (positive u o) sig
        rw [← eq,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
        unfold Nat.Deficient at h
        omega
    have more := Nat.mul_le_mul g0 ((Nat.pow_le_pow_left hp 2).trans
      (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ i)))
    have more' := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul more
      (hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q)))
      (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))) (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s)))
      (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
    have ug := (Nat.mul_le_mul more' (Nat.le_self_pow (by omega : o ≠ 0) u)).trans_lt size
    omega
  have ut : t < 2000000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 2000000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬225*23*37*41*43*2000000*2000000 < 10^21 by decide) (g.trans_lt size)
  have c2 := grow c1 (fun _ h => adjacent d1 h) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ h => adjacent d2 h) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ h => adjacent d3 h) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ h => adjacent d4 h) tp.pos ft (by omega) m
  have c6 := grow c5 (fun _ h => adjacent d5 h) up.pos fu wide o
  exact c6

private lemma div_data {e p q r s t u i j k l m o : ℕ}
    (he : 2 ≤ e) (hp : p = 23) (hi : 0 < i) :
    3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ 5 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧
    23 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
  refine ⟨?_,?_,?_⟩
  · iterate 7 apply dvd_mul_of_dvd_left
    decide
  · iterate 6 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  · iterate 5 apply dvd_mul_of_dvd_left
    subst p
    exact dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 6).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+22)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 22)
    (hh : 22 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 7)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at chk
  obtain ⟨⟨a,b⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl
    · exact a hr
    · exact b hr
  have pos : 0 < M-T := by omega
  have lo : T/(M-T) < u := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [show 2+j = j+2 by omega] at eq
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^(j+1)))
    rw [mul_assoc (M-T),mul_comm u,← pow_succ,Nat.sub_mul]
    rw [weight,weight,mul_add,mul_add] at eq
    rw [show j+1+1 = j+2 by omega] at *
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  have ub : u ≤ T/(M-T)+1 := by
    have h : M*(u-1) ≤ T*u := by
      apply le_of_mul_le_mul_right _ (pow_pos hu i)
      rw [mul_right_comm M,mul_assoc T]
      exact (Nat.mul_le_mul_right _ (show M*u^i ≤ T*weight u i by omega)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio hu (le_refl u)))
    have hh' : (M-T)*(u-1) ≤ T := by
      rw [Nat.sub_mul,Nat.mul_sub T,mul_one]
      omega
    have h' := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact hh' : (u-1)*(M-T) ≤ T)
    omega
  have et : T/(M-T)+1 = u := by omega
  rw [et] at d
  have sz := (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hu (by omega : 2 ≤ i))).trans_lt size
  have mem : i ∈ List.range' 2 6 := by simp; omega
  obtain ⟨a',b'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl
  · exact a' eq
  · exact b' eq

private def viable (T : ℕ) : Bool := T%3 != 0 && T%5 != 0 && T%23 != 0

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 22)
    (eq : W = M+x) (m3 : 3 ∣ M) (m5 : 5 ∣ M) (m23 : 23 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> have := dvd_trans (Nat.dvd_of_mod_eq_zero h) div <;> omega

private def powers (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 7).filter fun i => viable (weight p i)).map fun i => (p,i)

private def pairs : List (ℕ × ℕ) :=
  ((List.range' 41 (525-41)).filter (fun p => decide (Nat.Prime p))).flatMap powers

private lemma member {p i : ℕ} (pp : p.Prime) (lo : 41 ≤ p) (hi : p < 525)
    (ip : 0 < i) (iu : i ≤ 7) (h : viable (weight p i) = true) : (p,i) ∈ pairs := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨by simp; omega,
    decide_eq_true pp⟩,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp; omega,h⟩,rfl⟩⟩

private def useful (T M : ℕ) : Bool := 22 % Nat.gcd T M == 0

private def residues : List ℕ :=
  [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
    103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,191,193,197,199,209]

private def allowed (v T M p : ℕ) : Bool :=
  decide (v+2 ≤ p) && decide (M*p*p < 2*10^21) && decide (M*(p-1)^2 < T*p^2)

private def choices (b k v T M : ℕ) : List (ℕ × ℕ) :=
  if k = 0 then
    if useful T M then
      (List.range (2*M/(M-T)/210+1)).flatMap fun b =>
        if M*(210*b)^2 < 2*10^21 then
          ((residues.map (fun r => 210*b+r)).filter (allowed v T M)).flatMap fun p =>
            (powers p).filter (fun z => decide (M*p^z.2*p < 2*10^21))
        else []
    else []
  else if k = 2 then pairs.filter (fun z => decide (v ≠ 37 ∨ z.1 ≠ 43) && (z.1+3*z.2)%5 == b) else pairs

private def walk (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (2*10^21 ≤ M*(v+2)) || !viable T || last T M
  | k+1, v, T, M =>
    !viable T || decide (T*(v+2)^(k+2) ≤ M*(v+1)^(k+2)) || decide (2*10^21 ≤ M*(v+2)^(k+2)) ||
      (choices b k v T M).all fun (p,i) => decide (p < v+2) || walk b k p (T*weight p i) (M*p^i)

private def heads := ((List.range' 37 6).filter (fun p => decide (Nat.Prime p))).flatMap powers

private def verify (b : ℕ) : Bool :=
  (List.range' 2 14).all fun e => (List.range' 1 7).all fun i =>
    let T := 13*weight 5 e*weight 23 i
    let M := 18*5^e*23^i
    !viable T || heads.all fun (q,j) => walk b 3 q (T*weight q j) (M*q^j)

-- Partition by the third prime power so each kernel check remains small.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private lemma row0 : verify 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private lemma row1 : verify 1 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private lemma row2 : verify 2 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private lemma row3 : verify 3 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private lemma row4 : verify 4 = true := by decide +kernel

private lemma checked (b : ℕ) (h : b < 5) : verify b = true := by
  interval_cases b
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4

private lemma advance {b k v p i T M W N : ℕ} (h : walk b (k+1) v T M = true)
    (ok : viable T = true) (gap : v+2 ≤ p) (mem : (p,i) ∈ choices b k v T M)
    (ab : M*N < T*W) (sz : M*N < 2*10^21)
    (ratio : W*(v+1)^(k+2) ≤ (v+2)^(k+2)*N) (low : (v+2)^(k+2) ≤ N) :
    walk b k p (T*weight p i) (M*p^i) = true := by
  simp only [walk,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have strict : M*(v+1)^(k+2) < T*(v+2)^(k+2) := by
    have h' := Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.succ_pos v) (k+2))
    have g := (show M*N*(v+1)^(k+2) < T*((v+2)^(k+2)*N) by
      rw [mul_assoc T] at h'
      exact h'.trans_le (Nat.mul_le_mul_left _ ratio))
    rw [mul_right_comm M,← mul_assoc T] at g
    exact lt_of_mul_lt_mul_right g (Nat.zero_le N)
  exact ((h.resolve_left (not_or_intro strict.not_ge ((Nat.mul_le_mul_left _ low).trans_lt sz).not_ge))
    (p,i) mem).resolve_left gap.not_gt

private lemma top_member {b T M s t m u o x : ℕ} (tp : t.Prime) (ht : 43 ≤ t)
    (st : s+2 ≤ t) (tu : t+2 ≤ u) (hm : 0 < m) (ho : 0 < o) (um : m ≤ 7)
    (hx : x = 2 ∨ x = 22) (hh : 22 < T)
    (size : M*t^m*u^o < 2*10^21)
    (eq : T*weight t m*weight u o = M*t^m*u^o+x) (ok : viable (weight t m) = true) :
    (t,m) ∈ choices b 0 s T M := by
  have gt {a b : ℕ} (hb : 0 < b) : a^b < weight a b := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [weight]; exact Nat.lt_add_of_pos_left (positive a b)
  have low : T < M := by
    by_contra! bad
    have k' := Nat.mul_le_mul_left (T*weight t m) (show u^o+1 ≤ weight u o from gt ho)
    have k'' := Nat.mul_le_mul_right (u^o) (Nat.mul_le_mul bad (gt (a := t) hm).le)
    rw [mul_add,mul_one] at k'
    have h := Nat.le_mul_of_pos_right T (positive t m)
    omega
  have a : M*(t-1)^2 < T*t^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^m*u^o))
    have b : M*(t^m*u^o) < T*(weight t m*weight u o) := by
      rw [← mul_assoc,← mul_assoc,eq];omega
    have c := Nat.mul_lt_mul_of_pos_right b (pow_pos (by omega : 0 < t-1) 2 : 0 < (t-1)^2)
    have d := Nat.mul_le_mul (single_ratio (i := m) tp.pos (le_refl t))
      (single_ratio (i := o) (by omega : 0 < u) (by omega : t ≤ u))
    rw [mul_right_comm M]
    refine c.trans_le ?_
    rw [mul_assoc T, mul_assoc T]
    apply Nat.mul_le_mul_left
    simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using d
  have bound : t ≤ 2*M/(M-T) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M-T)).mpr
    apply le_of_mul_le_mul_right _ tp.pos
    have k : M*(t-1)^2 + M*t*2 = M*t^2 + M := by
      have h : (t-1)^2+t*2 = t^2+1 := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne_zero
        rw [hj,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
      simpa only [mul_add,← mul_assoc,mul_one] using congrArg (M*·) h
    rw [Nat.mul_sub,Nat.sub_mul,mul_right_comm t M,mul_right_comm t T,← pow_two,mul_comm _ M,mul_comm _ T,
      mul_assoc 2]
    omega
  have cop := tp.coprime_iff_not_dvd.mpr (show ¬t ∣ 210 from by
    intro h
    have z := Nat.le_of_dvd (by decide : 0 < 210) h
    have cert : ∀ k : Fin 211, 43 ≤ k.val → k.val.Prime → ¬k.val ∣ 210 := by decide +kernel
    exact cert ⟨t,by omega⟩ ht tp h)
  have res : t%210 ∈ residues := by
    have cert : ∀ k : Fin 210, Nat.gcd k.val 210 = 1 → k.val ∈ residues := by decide +kernel
    apply cert ⟨t%210,Nat.mod_lt t (by decide)⟩
    change Nat.gcd (t%210) 210 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact cop
  have useful' : useful T M = true := by
    have a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left T M) (weight t m)) (weight u o)
    have b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right T M) (t^m)) (u^o)
    rw [eq] at a
    have dx := (Nat.dvd_add_right b).mp a
    simp only [useful,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    rcases hx with rfl | rfl
    · exact dvd_trans dx (by decide)
    · exact dx
  have sz := (Nat.mul_le_mul_left (M*t^m) ((by omega : t ≤ u).trans (Nat.le_self_pow ho.ne' u))).trans_lt size
  have sh := (Nat.mul_le_mul_right t (Nat.mul_le_mul_left M (Nat.le_self_pow hm.ne' t))).trans_lt sz
  let b := t/210
  have hb : 210*b ≤ t := by dsimp [b]; omega
  have short : M*(210*b)^2 < 2*10^21 := by
    apply (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hb 2)).trans_lt
    rw [pow_two,← mul_assoc]; exact sh
  have accept : allowed s T M t = true := by
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨st,sh⟩,a⟩
  simp only [choices,useful',if_true]
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right bound)),?_⟩
  rw [if_pos short]
  refine List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t%210,res,by dsimp [b]; omega⟩,accept⟩,?_⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨by simp;omega,ok⟩,rfl⟩,decide_eq_true sz⟩

set_option maxHeartbeats 3600000 in
private lemma exceptions {e p q r s t u i j k l m o : ℕ} {x : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 37 ≤ q) (hr : 41 ≤ r) (ht : 47 ≤ t)
    (pclass : p = 23) (qs : q < 43) (skip : q ≠ 37 ∨ r ≠ 43) (small : s < 525) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ue : e ≤ 15) (ui : i ≤ 7) (uj : j ≤ 7) (uk : k ≤ 7) (ul : l ≤ 7) (um : m ≤ 7) (uo : o ≤ 7)
    (hx : x = 2 ∨ x = 22)
    (size : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 2*10^21)
    (eq : 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o = 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o+x) : False := by
  obtain ⟨m3,m5,m23⟩ := div_data (q := q) (r := r) (s := s) (t := t) (u := u) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) he pclass hi
  have good : ∀ T, T ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o → viable T = true := fun _ => viable_of_dvd hx eq m3 m5 m23
  have memq : (q,j) ∈ heads := by
    have v : viable (weight q j) = true := by
      apply good
      iterate 4 apply dvd_mul_of_dvd_left
      exact Nat.dvd_mul_left _ _
    exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨by simp; omega,
      decide_eq_true qp⟩,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp; omega,v⟩,rfl⟩⟩
  have memr : (r,k) ∈ pairs := by
    apply member rp (by omega) (by omega) hk uk (good _ ?_)
    iterate 3 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have mems : (s,l) ∈ pairs := by
    apply member sp (by omega) (by omega) hl ul (good _ ?_)
    iterate 2 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have hh0 : 22 < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l := by
    have h5 : 22 < 13*weight 5 e := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      have h := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 1 ≤ z+1)
      rw [Nat.succ_eq_add_one,weight]; omega
    apply h5.trans_le
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (positive _ _))
    exact le_rfl
  have memt : (t,m) ∈ choices ((r+3*k)%5) 0 s (13*weight 5 e*weight p i*weight q j*weight r k*weight s l) (18*5^e*p^i*q^j*r^k*s^l) := by
    apply top_member tp (by omega) st tu hm ho um hx hh0 size eq (good _ ?_)
    iterate 1 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have row2 : walk ((r+3*k)%5) 3 q (13*weight 5 e*weight p i*weight q j) (18*5^e*p^i*q^j) = true := by
    have alive : viable (13*weight 5 e*weight p i) = true := by
      apply good
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    rw [pclass] at alive ⊢
    have row := checked ((r+3*k)%5) (by omega)
    simp only [verify,List.all_eq_true] at row
    have test := row e (by simp;omega) i (by simp;omega)
    simp only [alive,Bool.not_true,Bool.false_or,List.all_eq_true] at test
    exact test (q,j) memq
  have row3 : walk ((r+3*k)%5) 2 r (13*weight 5 e*weight p i*weight q j*weight r k) (18*5^e*p^i*q^j*r^k) = true := by
    have ab : (18*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < (13*weight 5 e*weight p i*weight q j)*(weight r k*weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row2 (good _ ?_) qr ?_ ab sz ?_ ?_
    · iterate 4 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · exact List.mem_filter.mpr ⟨memr,by simp [skip]⟩
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := k) rp.pos (by omega : q+2 ≤ r))) (single_ratio (i := l) sp.pos (by omega : q+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : q+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : q+2 ≤ u))
      simpa only [show q+2-1 = q+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show q+2 ≤ r by omega).trans (Nat.le_self_pow (by omega : k ≠ 0) r))) ((show q+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show q+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show q+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row4 : walk ((r+3*k)%5) 1 s (13*weight 5 e*weight p i*weight q j*weight r k*weight s l) (18*5^e*p^i*q^j*r^k*s^l) = true := by
    have ab : (18*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < (13*weight 5 e*weight p i*weight q j*weight r k)*(weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row3 (good _ ?_) rs mems ab sz ?_ ?_
    · iterate 3 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := l) sp.pos (by omega : r+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : r+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : r+2 ≤ u))
      simpa only [show r+2-1 = r+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show r+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show r+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show r+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row5 : walk ((r+3*k)%5) 0 t (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (18*5^e*p^i*q^j*r^k*s^l*t^m) = true := by
    have ab : (18*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < (13*weight 5 e*weight p i*weight q j*weight r k*weight s l)*(weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row4 (good _ ?_) st memt ab sz ?_ ?_
    · iterate 2 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := m) tp.pos (by omega : s+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : s+2 ≤ u))
      simpa only [show s+2-1 = s+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show s+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show s+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have hh := hh0.trans_le (Nat.le_mul_of_pos_right _ (positive t m))
  have ok : viable (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) = true := good _ (Nat.dvd_mul_right _ _)
  have sz : 18*5^e*p^i*q^j*r^k*s^l*t^m*(t+2) < 2*10^21 :=
    (Nat.mul_le_mul_left _ (tu.trans (Nat.le_self_pow (by omega : o ≠ 0) u))).trans_lt size
  simp only [walk,ok,sz.not_ge,decide_false,Bool.false_or,Bool.not_true] at row5
  exact terminal hx hh (by omega : 0 < u) ho uo size eq row5

private lemma even {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 47 ≤ t) (hu : 53 ≤ u)
    (one : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 ∨ o = 1) :
    2 ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl
  · iterate 5 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (parity pp (by omega)) _
  · iterate 4 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (parity qp (by omega)) _
  · iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (parity rp (by omega)) _
  · iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (parity sp (by omega)) _
  · iterate 1 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (parity tp (by omega)) _
  · exact dvd_mul_of_dvd_right (parity up (by omega)) _

private lemma low {n x : ℕ} (dv : 225 ∣ n) (small : x < 23) (even : 2 ∣ x)
    (ok : ¬ (x = 2 ∨ x = 22)) : Rep n x := by
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 23, 2 ∣ t.val → (¬(t.val = 2 ∨ t.val = 22)) →
      reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨x,small⟩ even ok)
  exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 225 ∣ n) (seed : Span 23 n)
    (even : 2 ∣ sigma 1 n) (eq : sigma 1 n = 2*n+x) (bound : sigma 1 n * 3 ≤ 8*n)
    (ok : ¬ (x = 2 ∨ x = 22)) (pos : 0 < x) : False := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at bound even
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 23
  · exact low dv h (by omega) ok
  exact seed x (by omega) (by omega)

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma close {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (pclass : p = 23) (lo : 37 ≤ q) (qs : q < 43) (skip : q ≠ 37 ∨ r ≠ 43) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hp : 23 ≤ p := pclass.ge
  have hq := lo
  have hr := gap (a := 39) (b := 41) rp (by omega) (by decide +kernel)
  have hs : 43 ≤ s := by omega
  have ht := gap (a := 45) (b := 47) tp (by omega) (by decide +kernel)
  have hu := gap (a := 49) (b := 53) up (by omega) (by decide +kernel)
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have ab : 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by rw [eq']; exact Nat.lt_add_of_pos_right hx
  have tsmall : s < 525 := by
    by_contra! bad
    exact ab.not_ge (by simpa only [mul_one] using too_late (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp hq hr bad (by omega) (by omega))
  obtain ⟨ue,ui,uj,uk,ul,um,uo,simple⟩ := bounds hp hq hr hs ht hu he hi hj hk hl hm ho size
  have d : 225 ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    iterate 6 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)
  refine finish hw d (cover pp qp rp sp tp up hp hq hr hs ht hu pclass tsmall qr rs st tu he hi hj hk hl hm ho ab sig prim size)
    (sig.symm ▸ even (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp hq hr hs ht hu simple) eq ?_ ?_ hx
  · rw [sig]; exact upper hp hq hr hs ht hu
  · intro bad
    have sz := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
    simp only [← mul_assoc] at eq' sz
    exact exceptions qp rp sp tp hq hr ht pclass qs skip tsmall qr rs st tu he hi hj hk hl hm ho ue ui uj uk ul um uo bad sz eq'

private def Pair (p q : ℕ) : Prop :=
  (p = 23 ∧ q = 29) ∨ (p = 23 ∧ q = 31) ∨ (p = 23 ∧ q = 37) ∨ (p = 23 ∧ q = 41)

private def pool (p q : ℕ) : List ℕ := [1,3,5,9,15,p,q,45,3*p,3*q,5*p]

private lemma pair_sound {p q : ℕ} (pq : Pair p q) :
    ∀ t ∈ pool p q, t ∣ 45*p*q ∧ t ≤ 123 := by
  rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

private lemma pair_rep {p q t : ℕ} (pq : Pair p q)
    (h : reachable (pool p q) t = true) : Rep (45*p*q) t := by
  have nd : (pool p q).Nodup := by
    rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨s,hs,he⟩ := reachable_sound nd h
  exact ⟨s,fun i hi => (pair_sound pq i (hs i hi)).1,he⟩

private lemma pair_span {p q : ℕ} (pq : Pair p q) : Span 35 (45*p*q) := by
  have nd : (pool p q).Nodup := by
    rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have cert : ∀ t : Fin 246, 35 ≤ t.val → reachable (pool p q) t.val = true := by
    rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  apply extend (ds := [5*q,9*p,min (9*q) (15*p),max (9*q) (15*p),15*q,p*q,45*p,45*q,3*p*q,5*p*q,9*p*q,15*p*q])
    (b := 123) (u := 245) _ (by rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound nd (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => pair_sound pq i (hs i hi),he⟩

private lemma pair_low {p q t : ℕ} (pq : Pair p q) (h : t < 35) :
    (Rep (45*p*q) t ∨ (0 < t ∧ Rep (45*p*q) (t-1))) ∧
    (6 ∣ t → Rep (45*p*q) t) := by
  have cert : ∀ y : Fin 35, reachable (pool p q) y.val = true ∨
      ((0 < y.val ∧ reachable (pool p q) (y.val-1) = true) ∧
       (¬6 ∣ y.val)) := by
    rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rcases cert ⟨t,h⟩ with ok|⟨⟨pos,prev⟩,bad⟩
  · exact ⟨Or.inl (pair_rep pq ok), fun _ => pair_rep pq ok⟩
  exact ⟨Or.inr ⟨pos,pair_rep pq prev⟩, fun d => (bad d).elim⟩

private lemma pair_digits {p q : ℕ} (ok : Pair p q ∨ Pair q p) (t : ℕ) :
    ∃ d ≤ 83, d%p = t%p ∧ Rep (45*q) d := by
  let ds := [1,3,5,9,15,45,q]
  have cert : ∀ i : Fin p, ∃ d : Fin 84, d.val%p = i.val ∧ reachable ds d.val = true := by
    unfold Pair at ok
    rcases ok with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel
  have proper : 0 < p ∧ ds.Nodup ∧ ∀ i ∈ ds, i ∣ 45*q := by
    unfold Pair at ok
    rcases ok with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel
  obtain ⟨d,hd,r⟩ := cert ⟨t%p,Nat.mod_lt t proper.1⟩
  obtain ⟨s,hs,he⟩ := reachable_sound proper.2.1 r
  exact ⟨d.val,by omega,hd,s,fun i hi => proper.2.2 i (hs i hi),he⟩

private lemma linear_start {p q : ℕ} (pq : Pair p q) (a b : ℕ) :
    Span 35 (45*p^(a+1)*q^(b+1)) := by
  have h : 0 < p ∧ 0 < q ∧ ¬p ∣ 45*q ∧ ¬q ∣ 45*p ∧ 5*(35*p+83) ≤ 4*(45*p*q) ∧
      5*(35*q+83) ≤ 4*(45*p*q) := by
    rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨hp,hq,fp,fq,w1,w2⟩ := h
  have d1 : 45*q ∣ 45*p*q := by rw [mul_right_comm]; exact Nat.dvd_mul_right _ _
  have d2 : 45*p ∣ 45*p*q*p^a := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have first := repeat_power (pair_span pq) hp fp d1 w1 (pair_digits (Or.inl pq)) a
  have next := repeat_power first hq fq d2 (w2.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (pow_pos hp a)))) (pair_digits (Or.inr pq)) b
  rw [show 45*p^(a+1)*q^(b+1) = 45*p*q*p^a*q^b by rw [pow_succ,pow_succ]; ring]
  exact next

private lemma no_large_second {p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 43 ≤ q) (hr : 47 ≤ r) (hs : 53 ≤ s) (ht : 59 ≤ t) (hu : 61 ≤ u) :
    (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(45*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 61) (i := o) (scale (a := 59) (i := m) (scale (a := 53) (i := l) (scale (a := 47) (i := k) (scale (a := 43) (i := j) (scale (a := 23) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*7691523840 ≤ 691586438478*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 45*p^i*q^j*r^k*s^l*t^m*u^o = 45*(p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 7691523840) g (by decide)

private lemma no_large_fifth {p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 600 ≤ t) (hu : 600 ≤ u) :
    (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(45*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 600) (i := o) (scale (a := 600) (i := m) (scale (a := 37) (i := l) (scale (a := 31) (i := k) (scale (a := 29) (i := j) (scale (a := 23) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*238703129280 ≤ 21482575920000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 45*p^i*q^j*r^k*s^l*t^m*u^o = 45*(p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 238703129280) g (by decide)

private lemma linear_upper {p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u) :
    (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(45*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 43) (i := o) (scale (a := 41) (i := m) (scale (a := 37) (i := l) (scale (a := 31) (i := k) (scale (a := 29) (i := j) (scale (a := 23) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1117670400 ≤ 105204948186*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 45*p^i*q^j*r^k*s^l*t^m*u^o = 45*(p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 1117670400) g (by decide)

set_option maxHeartbeats 2000000 in
private lemma linear_cover {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pair : Pair p q) (small : t < 600) (ab : 2*(45*p^i*q^j*r^k*s^l*t^m*u^o) < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (prim : ∀ d ∈ (45*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    Span 35 (45*p^i*q^j*r^k*s^l*t^m*u^o) ∧ 45*p*q ∣ 45*p^i*q^j*r^k*s^l*t^m*u^o := by
  have fr : ¬ r ∣ 45*p^i*q^j :=
    prime_step rp (prime_step rp (avoids 1 rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 45*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids 1 sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 45*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids 1 tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 45*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids 1 up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c2 : Span 35 (45*p^i*q^j) := by
    obtain ⟨a,ha⟩ : ∃ a, i = a+1 := ⟨i-1,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, j = b+1 := ⟨j-1,by omega⟩
    rw [ha,hb]
    exact linear_start pair a b
  have g1 := Nat.mul_le_mul_left 45 (hp.trans (Nat.le_self_pow hi.ne' p))
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow hj.ne' q))
  have d2 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 45) (dvd_pow_self p hi.ne')) (dvd_pow_self q hj.ne')
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have wide : 5*(2*u+35) ≤ 4*(45*p^i*q^j*r^k*s^l*t^m) := by
    refine width (T := 78*weight p i*weight q j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ ?_ ?_ ab
    · iterate 5 apply dvd_mul_of_dvd_left
      decide
    · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 45) _) _) d5
    · have h := prim (45*p^i*q^j*r^k*s^l*t^m) (Nat.mem_properDivisors.mpr ⟨Nat.dvd_mul_right _ _, by
        have grow := hu.trans (Nat.le_self_pow ho.ne' u)
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < u^o)
          (show 0 < 45*p^i*q^j*r^k*s^l*t^m by omega)⟩)
      have sig := sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := 0)
        pp qp rp sp tp up hp pq qr rs st tu
      simp only [pow_zero,weight,mul_one] at sig
      change sigma 1 (45*p^i*q^j*r^k*s^l*t^m) = 78*weight p i*weight q j*weight r k*weight s l*weight t m at sig
      rw [← sig,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at h
      omega
  have low {n y : ℕ} (d : 45*p*q ∣ n) (h : y < 35) :
      Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
    rcases (pair_low pair h).1 with k|⟨g,k⟩
    · exact Or.inl (enlarge k d)
    exact Or.inr ⟨g,enlarge k d⟩
  have c3 := grow c2 (fun _ => low d2) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ => low d3) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ => low d4) tp.pos ft (by omega) m
  exact ⟨grow c5 (fun _ => low d5) up.pos fu wide o, dvd_mul_of_dvd_left d5 _⟩

private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (pc : 23 = p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (hw : (45*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (45*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hq := gap (a := 25) (b := 29) qp (by omega) (by decide +kernel)
  have hr : 31 ≤ r := by omega
  have hs := gap (a := 33) (b := 37) sp (by omega) (by decide +kernel)
  have ht := gap (a := 39) (b := 41) tp (by omega) (by decide +kernel)
  have hu : 43 ≤ u := by omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig : sigma 1 (45*p^i*q^j*r^k*s^l*t^m*u^o) = 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o :=
    sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o)
      pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have ab : 2*(45*p^i*q^j*r^k*s^l*t^m*u^o) < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by rw [eq']; exact Nat.lt_add_of_pos_right hx
  have pair : Pair p q := by
    have lt : q < 43 := by
      by_contra! bad
      have r47 := gap (a := 45) (b := 47) rp (by omega) (by decide +kernel)
      have s53 := gap (a := 49) (b := 53) sp (by omega) (by decide +kernel)
      have t59 := gap (a := 55) (b := 59) tp (by omega) (by decide +kernel)
      have u61 : 61 ≤ u := by omega
      exact ab.not_ge (by simpa only [mul_one] using no_large_second (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp bad r47 s53 t59 u61)
    have cert : ∀ a : Fin 43, 29 ≤ a.val → a.val.Prime →
        a.val = 29 ∨ a.val = 31 ∨ a.val = 37 ∨ a.val = 41 := by decide +kernel
    have q' : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 := cert ⟨q,lt⟩ hq qp
    unfold Pair
    omega
  have small : t < 600 := by
    by_contra! bad
    exact ab.not_ge (by simpa only [mul_one] using no_large_fifth (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp hq hr hs bad (by omega))
  obtain ⟨reach,d⟩ := linear_cover pp qp rp sp tp up hp hq hr hs ht hu pq qr rs st tu
    hi hj hk hl hm ho pair small ab prim
  have ub := linear_upper (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp hq hr hs ht hu
  have dx : 6 ∣ x := by
    have a : 6 ∣ 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    have b : 3 ∣ 45*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    omega
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 35
  · exact enlarge ((pair_low pair h).2 dx) d
  exact reach x (by omega) (by omega)

end Odd19i

open Odd19i in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro he xs ys ⟨hxs,hys,len⟩ ord
  obtain ⟨h19,h25,h29,h31,h43,h3743⟩ := he
  obtain ⟨⟨p,i⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,_,pp,op,hi,pq,_,qp,oq,hj,qr,_,rp,or',hk,rs,_,sp,os,hl,st,_,tp,ot',hm,tu,_,up,ou,ho,_⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨a3,rfl,_,ha⟩,⟨⟨b,e⟩,_,⟨b5,rfl,one,_⟩,rfl,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  change 19 ≤ p at lo
  change 1 ≤ e at one
  by_cases c19 : 19 = p
  · refine h19 [(3,2),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,one,by simp⟩,⟨(p,i),_,⟨pp,c19,hi,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,oq,hj,
        qr,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c25 : 25 ≤ p
  · refine h25 [(3,2),(5,e)] [(p,i),(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,one,by simp⟩,rfl,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,pp,op,hi,
        pq,by omega,qp,oq,hj,
        qr,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  have c23 : 23 = p := by
    have test : ∀ a : Fin 25, 19 ≤ a.val → a.val.Prime → a.val = 19 ∨ a.val = 23 := by decide +kernel
    have : p = 19 ∨ p = 23 := test ⟨p,by omega⟩ lo pp
    omega
  by_cases he : e = 1
  · subst e
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at hw prim
    exact linear pp qp rp sp tp up c23.le c23 pq qr rs st tu hi hj hk hl hm ho hw prim
  have two : 2 ≤ e := by omega
  by_cases c29 : 29 = q
  · refine h29 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,c29,hj,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c31 : 31 = q
  · refine h31 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,c31,hj,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c43 : 43 ≤ q
  · refine h43 [(3,2),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,oq,hj,
        qr,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases cs : 37 = q ∧ 43 = r
  · refine h3743 [(3,2),(5,e),(p,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,2),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,cs.1,hj,by simp⟩,⟨(r,k),_,⟨rp,cs.2,hk,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  have hq : 37 ≤ q := by
    have test : ∀ a : Fin 37, 25 ≤ a.val → a.val.Prime → a.val = 29 ∨ a.val = 31 := by decide +kernel
    by_contra! bad
    have : q = 29 ∨ q = 31 := test ⟨q,bad⟩ (by omega : 25 ≤ q) qp
    omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  exact close pp qp rp sp tp up c23.symm hq (by omega) (by omega) pq qr rs st tu two hi hj hk hl hm ho size hw prim
