import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel

/-! Apply the six closures to their corresponding prime slots. For 23 with 5
occurring once, lift the interval from the divisors of 405·23 and use the
prefix deficiency, a positive multiple of six. With higher powers of 5,
lift instead from 2025. Any small missing excess forces 23 to occur twice
or more, putting the next prime after q below 2400 by size. Then use
strict deficiency, geometric bounds and the final-prime quotient. -/
namespace Odd19Fourth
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

private lemma seed : Span 23 2025 := by
  let ds : List ℕ := [1,3,5,9,15,25,27,45]
  have cert : ∀ t : Fin 106, 23 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2025 ∧ i ≤ 45 := by decide
  apply extend (ds := [75,81,135,225,405,675]) (b := 45) (u := 105) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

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

private lemma first (a : ℕ) : Span 23 (81*5^(a+2)) := by
  have digits : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  rw [show 81*5^(a+2) = 2025*5^a by rw [pow_add]; ring]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digits a

private lemma adjacent {n y : ℕ} (dv : 2025 ∣ n) (h : y < 23) :
    Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 23, reachable ds t.val = true ∨
      (0 < t.val ∧ reachable ds (t.val-1) = true) := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2025 := by decide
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

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 23 ≤ p) : ¬p ∣ 81*5^e := by
  rw [pp.dvd_mul]
  have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : ¬p ∣ 3^4 := fun d => h (pp.dvd_of_dvd_pow d)
  exact not_or_intro hd
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
    sigma 1 (81*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  have fp : ¬ p ∣ 81*5^e :=
    avoids e pp (by omega)
  have fq : ¬ q ∣ 81*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 81*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 81*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 81*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 81*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  rw [sigma_step up fu o,
      sigma_step tp ft m,
      sigma_step sp fs l,
      sigma_step rp fr k,
      sigma_step qp fq j,
      sigma_step pp fp i,
      sigma_step (show Nat.Prime 5 by decide) (by decide : ¬5 ∣ 81) e]
  have h : sigma 1 81 = 121 := by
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
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u) :
    (121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(81*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 43) (i := o) (scale (a := 41) (i := m) (scale (a := 37) (i := l) (scale (a := 31) (i := k) (scale (a := 29) (i := j) (scale (a := 23) (i := i) (scale (a := 5) (i := e) (show 121*1 ≤ 121*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*4470681600 ≤ 816012739135*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 81*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 81*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 4470681600) g (by decide)

private lemma bounds {e p q r s t u i j k l m o : ℕ}
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    e ≤ 14 ∧ i ≤ 7 ∧ j ≤ 6 ∧ k ≤ 6 ∧ l ≤ 6 ∧ m ≤ 6 ∧ o ≤ 6 := by
  have base := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := hp.trans (Nat.le_self_pow (by omega : i ≠ 0) p)
  have gq := hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q)
  have gr := hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r)
  have gs := hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s)
  have gt := ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t)
  have gu := hu.trans (Nat.le_self_pow (by omega : o ≠ 0) u)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 15 ≤ e))) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬81*5^15*23*29*31*37*41*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 23^8 ≤ p^i from (Nat.pow_le_pow_left hp 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬2025*23^8*29*31*37*41*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (show 29^7 ≤ q^j from (Nat.pow_le_pow_left hq 7).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gr)) (gs)) (gt)) (gu)
    exact (show ¬2025*23*29^7*31*37*41*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (show 31^7 ≤ r^k from (Nat.pow_le_pow_left hr 7).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gs)) (gt)) (gu)
    exact (show ¬2025*23*29*31^7*37*41*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (show 37^7 ≤ s^l from (Nat.pow_le_pow_left hs 7).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gt)) (gu)
    exact (show ¬2025*23*29*31*37^7*41*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (show 41^7 ≤ t^m from (Nat.pow_le_pow_left ht 7).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gu)
    exact (show ¬2025*23*29*31*37*41^7*43 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (gt)) (show 43^7 ≤ u^o from (Nat.pow_le_pow_left hu 7).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬2025*23*29*31*37*41*43^7 < 10^21 by decide) (h.trans_lt size)

private lemma fourth {r s t u k l m o F L d : ℕ} (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (preBound : L ≤ F)
    (size : F*r^k*s^l*t^m*u^o < 2*10^21) (test : 2*10^21 ≤ L*d*d*d*d) : r < d := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul preBound
    (bad.trans (Nat.le_self_pow hk.ne' r))) ((by omega : d ≤ s).trans (Nat.le_self_pow hl.ne' s)))
    ((by omega : d ≤ t).trans (Nat.le_self_pow hm.ne' t))) ((by omega : d ≤ u).trans (Nat.le_self_pow ho.ne' u))
  exact test.not_gt (h.trans_lt size)

private lemma cover {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u)
    (hp' : p = 23) (qs : q ≤ 43) (small : r < 6000) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) : Span 23 (81*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have fq : ¬ q ∣ 81*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 81*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 81*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 81*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 81*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c0 : Span 23 (81*5^e) := by
    obtain ⟨a,ha⟩ : ∃ a, e = a+2 := ⟨e-2,by omega⟩
    rw [ha]
    exact first a
  have g0 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have d0 : 2025 ∣ 81*5^e := Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 he)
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
  have wide : 5*(2*u+23) ≤ 4*(81*5^e*p^i*q^j*r^k*s^l*t^m) := by
    have ug := (Nat.mul_le_mul g5 (Nat.le_self_pow (by omega : o ≠ 0) u)).trans_lt size
    omega
  have us : s < 60000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow (by omega : l ≠ 0) s)))
      ((by omega : 60000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 60000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬2025*23*29*31*60000*60000*60000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 2500000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 2500000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬2025*23*29*31*37*2500000*2500000 < 10^21 by decide) (g.trans_lt size)
  have c1 := grow c0 (fun _ h => adjacent d0 h) pp.pos (avoids e pp hp) (by omega) i
  have c2 := grow c1 (fun _ h => adjacent d1 h) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ h => adjacent d2 h) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ h => adjacent d3 h) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ h => adjacent d4 h) tp.pos ft (by omega) m
  have c6 := grow c5 (fun _ h => adjacent d5 h) up.pos fu wide o
  exact c6

private lemma div_data {e p q r s t u i j k l m o : ℕ}
    (he : 2 ≤ e) (hp : p = 23) (hi : 0 < i) :
    3 ∣ 162*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ 5 ∣ 162*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧
    23 ∣ 162*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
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
    (T%(M-T) != 2%(M-T) && T%(M-T) != 7%(M-T) && T%(M-T) != 11%(M-T) && T%(M-T) != 22%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 5).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+7 && a != b+11 && a != b+22)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (hh : 22 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 6)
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
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,f⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl|rfl|rfl
    · exact a hr
    · exact b hr
    · exact c hr
    · exact f hr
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
  have mem : i ∈ List.range' 2 5 := by simp; omega
  obtain ⟨⟨⟨a',b'⟩,c'⟩,f'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl|rfl|rfl
  · exact a' eq
  · exact b' eq
  · exact c' eq
  · exact f' eq

private def viable (T : ℕ) : Bool := T%3 != 0 && T%5 != 0 && T%23 != 0

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (eq : W = M+x) (m3 : 3 ∣ M) (m5 : 5 ∣ M) (m23 : 23 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> have := dvd_trans (Nat.dvd_of_mod_eq_zero h) div <;> omega

private def powers (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 6).filter fun i => viable (weight p i)).map fun i => (p,i)

private def pairs (hi : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 31 (hi-31)).filter (fun p => p.gcd (Nat.factorial 30) == 1)).flatMap powers

private lemma member {p i cap : ℕ} (pp : p.Prime) (lo : 31 ≤ p) (hi : p < cap)
    (ip : 0 < i) (iu : i ≤ 6) (h : viable (weight p i) = true) : (p,i) ∈ pairs cap := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨by simp; omega,
    beq_iff_eq.mpr (pp.coprime_factorial_of_lt (by omega : 30 < p)).gcd_eq_one⟩,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp; omega,h⟩,rfl⟩⟩

private def useful (T M : ℕ) : Bool := 22 % Nat.gcd T M == 0 || 7 % Nat.gcd T M == 0

private def residues : List ℕ :=
  [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
    103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,191,193,197,199,209]

private def simple : List ℕ :=
  [1,13,31,37,43,61,67,73,97,103,121,127,151,157,163,181,187,193]

private def allowed (k v T M p : ℕ) : Bool :=
  decide (v+2 ≤ p) && decide (M*p^(k+2) < 2*10^21) &&
    decide (M*(p-1)^(k+2) < T*p^(k+2)) && p.gcd (Nat.factorial 36) == 1

private def visit (b k v T M : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  if k = 2 then
    (pairs 2400).all fun (p,i) => (p+3*i)%5 != b/8 ||
      (v == 37 && decide (195 ≤ p) && M%125 != 0) || f p i
  else
    decide (M ≤ T) || !useful T M ||
    let cap := min ((k+2)*M/(M-T)) (Nat.sqrt (2*10^21/M))
    let lo := max (v+2) (T/(M-T)+1)
    decide (2*10^21 ≤ M*lo^(k+2)) ||
    let off := lo / 210
    (List.range' off (cap/210+1-off)).all fun block =>
      let rs := if 2*10^21 ≤ M*(210*block)^2*(210*block)^(k+1) then simple else residues
      rs.all fun r =>
        let p := 210*block+r
        (k == 1 && p/10%8 != b%8) || !allowed k v T M p ||
        if 2*10^21 ≤ M*p^2*p^(k+1) then !viable (weight p 1) || f p 1
        else (powers p).all fun (_,i) => decide (2*10^21 ≤ M*p^i*p^(k+1)) || f p i

private def walk (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (2*10^21 ≤ M*(v+2)) || !viable T || last T M
  | k+1, v, T, M =>
    !viable T || decide (T*(v+2)^(k+2) ≤ M*(v+1)^(k+2)) || decide (2*10^21 ≤ M*(v+2)^(k+2)) ||
      visit b k v T M fun p i => decide (p < v+2) || walk b k p (T*weight p i) (M*p^i)

private def heads := ([29,31,37,43]).flatMap powers

private def verify (b : ℕ) : Bool :=
  (List.range' 2 13).all fun e => (List.range' 1 7).all fun i =>
    let T := 121*weight 5 e*weight 23 i
    let M := 162*5^e*23^i
    !viable T || heads.all fun (q,j) =>
      (q+2*e+i+j)%3 != b/40 || walk (b%40) 3 q (T*weight q j) (M*q^j)

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 8000 in
private theorem checked (b : ℕ) (h : b < 120) : verify b = true := by
  have block0 : verify 0 = true := by decide +kernel
  have block1 : verify 1 = true := by decide +kernel
  have block2 : verify 2 = true := by decide +kernel
  have block3 : verify 3 = true := by decide +kernel
  have block4 : verify 4 = true := by decide +kernel
  have block5 : verify 5 = true := by decide +kernel
  have block6 : verify 6 = true := by decide +kernel
  have block7 : verify 7 = true := by decide +kernel
  have block8 : verify 8 = true := by decide +kernel
  have block9 : verify 9 = true := by decide +kernel
  have block10 : verify 10 = true := by decide +kernel
  have block11 : verify 11 = true := by decide +kernel
  have block12 : verify 12 = true := by decide +kernel
  have block13 : verify 13 = true := by decide +kernel
  have block14 : verify 14 = true := by decide +kernel
  have block15 : verify 15 = true := by decide +kernel
  have block16 : verify 16 = true := by decide +kernel
  have block17 : verify 17 = true := by decide +kernel
  have block18 : verify 18 = true := by decide +kernel
  have block19 : verify 19 = true := by decide +kernel
  have block20 : verify 20 = true := by decide +kernel
  have block21 : verify 21 = true := by decide +kernel
  have block22 : verify 22 = true := by decide +kernel
  have block23 : verify 23 = true := by decide +kernel
  have block24 : verify 24 = true := by decide +kernel
  have block25 : verify 25 = true := by decide +kernel
  have block26 : verify 26 = true := by decide +kernel
  have block27 : verify 27 = true := by decide +kernel
  have block28 : verify 28 = true := by decide +kernel
  have block29 : verify 29 = true := by decide +kernel
  have block30 : verify 30 = true := by decide +kernel
  have block31 : verify 31 = true := by decide +kernel
  have block32 : verify 32 = true := by decide +kernel
  have block33 : verify 33 = true := by decide +kernel
  have block34 : verify 34 = true := by decide +kernel
  have block35 : verify 35 = true := by decide +kernel
  have block36 : verify 36 = true := by decide +kernel
  have block37 : verify 37 = true := by decide +kernel
  have block38 : verify 38 = true := by decide +kernel
  have block39 : verify 39 = true := by decide +kernel
  have block40 : verify 40 = true := by decide +kernel
  have block41 : verify 41 = true := by decide +kernel
  have block42 : verify 42 = true := by decide +kernel
  have block43 : verify 43 = true := by decide +kernel
  have block44 : verify 44 = true := by decide +kernel
  have block45 : verify 45 = true := by decide +kernel
  have block46 : verify 46 = true := by decide +kernel
  have block47 : verify 47 = true := by decide +kernel
  have block48 : verify 48 = true := by decide +kernel
  have block49 : verify 49 = true := by decide +kernel
  have block50 : verify 50 = true := by decide +kernel
  have block51 : verify 51 = true := by decide +kernel
  have block52 : verify 52 = true := by decide +kernel
  have block53 : verify 53 = true := by decide +kernel
  have block54 : verify 54 = true := by decide +kernel
  have block55 : verify 55 = true := by decide +kernel
  have block56 : verify 56 = true := by decide +kernel
  have block57 : verify 57 = true := by decide +kernel
  have block58 : verify 58 = true := by decide +kernel
  have block59 : verify 59 = true := by decide +kernel
  have block60 : verify 60 = true := by decide +kernel
  have block61 : verify 61 = true := by decide +kernel
  have block62 : verify 62 = true := by decide +kernel
  have block63 : verify 63 = true := by decide +kernel
  have block64 : verify 64 = true := by decide +kernel
  have block65 : verify 65 = true := by decide +kernel
  have block66 : verify 66 = true := by decide +kernel
  have block67 : verify 67 = true := by decide +kernel
  have block68 : verify 68 = true := by decide +kernel
  have block69 : verify 69 = true := by decide +kernel
  have block70 : verify 70 = true := by decide +kernel
  have block71 : verify 71 = true := by decide +kernel
  have block72 : verify 72 = true := by decide +kernel
  have block73 : verify 73 = true := by decide +kernel
  have block74 : verify 74 = true := by decide +kernel
  have block75 : verify 75 = true := by decide +kernel
  have block76 : verify 76 = true := by decide +kernel
  have block77 : verify 77 = true := by decide +kernel
  have block78 : verify 78 = true := by decide +kernel
  have block79 : verify 79 = true := by decide +kernel
  have block80 : verify 80 = true := by decide +kernel
  have block81 : verify 81 = true := by decide +kernel
  have block82 : verify 82 = true := by decide +kernel
  have block83 : verify 83 = true := by decide +kernel
  have block84 : verify 84 = true := by decide +kernel
  have block85 : verify 85 = true := by decide +kernel
  have block86 : verify 86 = true := by decide +kernel
  have block87 : verify 87 = true := by decide +kernel
  have block88 : verify 88 = true := by decide +kernel
  have block89 : verify 89 = true := by decide +kernel
  have block90 : verify 90 = true := by decide +kernel
  have block91 : verify 91 = true := by decide +kernel
  have block92 : verify 92 = true := by decide +kernel
  have block93 : verify 93 = true := by decide +kernel
  have block94 : verify 94 = true := by decide +kernel
  have block95 : verify 95 = true := by decide +kernel
  have block96 : verify 96 = true := by decide +kernel
  have block97 : verify 97 = true := by decide +kernel
  have block98 : verify 98 = true := by decide +kernel
  have block99 : verify 99 = true := by decide +kernel
  have block100 : verify 100 = true := by decide +kernel
  have block101 : verify 101 = true := by decide +kernel
  have block102 : verify 102 = true := by decide +kernel
  have block103 : verify 103 = true := by decide +kernel
  have block104 : verify 104 = true := by decide +kernel
  have block105 : verify 105 = true := by decide +kernel
  have block106 : verify 106 = true := by decide +kernel
  have block107 : verify 107 = true := by decide +kernel
  have block108 : verify 108 = true := by decide +kernel
  have block109 : verify 109 = true := by decide +kernel
  have block110 : verify 110 = true := by decide +kernel
  have block111 : verify 111 = true := by decide +kernel
  have block112 : verify 112 = true := by decide +kernel
  have block113 : verify 113 = true := by decide +kernel
  have block114 : verify 114 = true := by decide +kernel
  have block115 : verify 115 = true := by decide +kernel
  have block116 : verify 116 = true := by decide +kernel
  have block117 : verify 117 = true := by decide +kernel
  have block118 : verify 118 = true := by decide +kernel
  have block119 : verify 119 = true := by decide +kernel
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119

private lemma advance {b k v p i T M W N : ℕ} (h : walk b (k+1) v T M = true)
    (ok : viable T = true) (gap : v+2 ≤ p) (mem : ∀ f, visit b k v T M f = true → f p i = true)
    (ab : M*N < T*W) (sz : M*N < 2*10^21)
    (ratio : W*(v+1)^(k+2) ≤ (v+2)^(k+2)*N) (low : (v+2)^(k+2) ≤ N) :
    walk b k p (T*weight p i) (M*p^i) = true := by
  simp only [walk,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at h
  have strict : M*(v+1)^(k+2) < T*(v+2)^(k+2) := by
    have h' := Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.succ_pos v) (k+2))
    have g := (show M*N*(v+1)^(k+2) < T*((v+2)^(k+2)*N) by
      rw [mul_assoc T] at h'
      exact h'.trans_le (Nat.mul_le_mul_left _ ratio))
    rw [mul_right_comm M,← mul_assoc T] at g
    exact lt_of_mul_lt_mul_right g (Nat.zero_le N)
  have go := h.resolve_left (not_or_intro strict.not_ge ((Nat.mul_le_mul_left _ low).trans_lt sz).not_ge)
  simpa only [gap.not_gt,decide_false,Bool.false_or] using mem _ go

private lemma larger {p i : ℕ} (hi : 0 < i) : p^i < weight p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [weight]
  exact Nat.lt_add_of_pos_left (positive p i)

private lemma estimate {k p M T : ℕ} (hk : k ≤ 1) (pos : 0 < p) (lt : T < M)
    (h : M*(p-1)^(k+2) < T*p^(k+2)) : p ≤ (k+2)*M/(M-T) := by
  have bin : p^(k+2) ≤ (p-1)^(k+2) + (k+2)*p^(k+1) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    interval_cases k <;> simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] <;> ring_nf <;> omega
  have b := Nat.mul_le_mul_left M bin
  rw [mul_add,← mul_assoc M (k+2),mul_comm M (k+2)] at b
  apply (Nat.le_div_iff_mul_le (by omega : 0 < M-T)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos pos (k+1))
  rw [mul_comm p (M-T),mul_assoc,mul_comm p,← pow_succ,show k+1+1 = k+2 by omega,Nat.sub_mul]
  omega

set_option maxHeartbeats 1300000 in
private lemma wheel_member {b k T M s t m W N x : ℕ} (hk : k ≤ 1) (group : k = 1 → t/10%8 = b%8) (tp : t.Prime) (ht : 37 ≤ t)
    (st : s+2 ≤ t) (hm : 0 < m) (um : m ≤ 6)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22) (hh : 22 < T)
    (lt : N < W) (floor : t^(k+1) ≤ N) (ratio : W*(t-1)^(k+1) ≤ t^(k+1)*N)
    (size : M*t^m*N < 2*10^21)
    (eq : T*weight t m*W = M*t^m*N+x) (ok : viable (weight t m) = true) :
    ∀ f, visit b k s T M f = true → f t m = true := by
  have strict : T*weight t m < M*t^m := by
    by_contra! bad
    have k' := Nat.mul_le_mul_left (T*weight t m) (show N+1 ≤ W from lt)
    have k'' := Nat.mul_le_mul_right N bad
    rw [mul_add,mul_one] at k'
    have h := Nat.le_mul_of_pos_right T (positive t m)
    omega
  have low : T < M := lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left T
    (larger (p := t) hm).le).trans_lt strict) (Nat.zero_le _)
  have lower : T/(M-T) < t := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M-T)).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [weight,mul_add] at strict
    have pre : t^j ≤ weight t j := by
      by_cases z : j = 0
      · subst j; exact le_rfl
      exact (larger (by omega)).le
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^j))
    rw [mul_assoc,mul_comm t,← pow_succ,Nat.sub_mul]
    exact Nat.lt_sub_of_add_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left T pre) _).trans_lt strict)
  have a : M*(t-1)^(k+2) < T*t^(k+2) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^m*N))
    have ab : M*(t^m*N) < T*(weight t m*W) := by
      rw [← mul_assoc,← mul_assoc,eq];omega
    have c := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega : 0 < t-1) (k+2) : 0 < (t-1)^(k+2))
    have d := Nat.mul_le_mul (single_ratio (i := m) tp.pos (le_refl t)) ratio
    rw [mul_right_comm M]
    refine c.trans_le ?_
    rw [mul_assoc T, mul_assoc T]
    apply Nat.mul_le_mul_left
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using d
  have bound := estimate hk tp.pos low a
  have cop := tp.coprime_iff_not_dvd.mpr (show ¬t ∣ 210 from by
    intro h
    have z := Nat.le_of_dvd (by decide : 0 < 210) h
    have cert : ∀ k : Fin 211, 37 ≤ k.val → k.val.Prime → ¬k.val ∣ 210 := by decide +kernel
    exact cert ⟨t,by omega⟩ ht tp h)
  have res : t%210 ∈ residues := by
    have cert : ∀ k : Fin 210, Nat.gcd k.val 210 = 1 → k.val ∈ residues := by decide +kernel
    apply cert ⟨t%210,Nat.mod_lt t (by decide)⟩
    change Nat.gcd (t%210) 210 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact cop
  have useful' : useful T M = true := by
    have a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left T M) (weight t m)) W
    have b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right T M) (t^m)) N
    rw [eq] at a
    have dx := (Nat.dvd_add_right b).mp a
    simp only [useful,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (dvd_trans dx (by decide))
    · exact Or.inr dx
    · exact Or.inl (dvd_trans dx (by decide))
    · exact Or.inl dx
  have sz := (Nat.mul_le_mul_left (M*t^m) floor).trans_lt size
  have sh : M*t^(k+2) < 2*10^21 := by
    have h := (Nat.mul_le_mul_right (t^(k+1)) (Nat.mul_le_mul_left M (Nat.le_self_pow hm.ne' t))).trans_lt sz
    rwa [mul_assoc,mul_comm t,← pow_succ] at h
  have short : t ≤ (2*10^21/M).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp.pos (by omega : 2 ≤ k+2))).trans sh.le
  have accept : allowed k s T M t = true := by
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
    exact ⟨⟨⟨st,sh⟩,a⟩,(tp.coprime_factorial_of_lt (by omega : 36 < t)).gcd_eq_one⟩
  have ne : k ≠ 2 := by omega
  have off : max (s+2) (T/(M-T)+1) / 210 ≤ t/210 :=
    Nat.div_le_div_right (max_le st lower)
  have endpt := Nat.div_le_div_right (c := 210) (le_min bound short)
  have lop : M*(max (s+2) (T/(M-T)+1))^(k+2) < 2*10^21 :=
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (max_le st lower) (k+2))).trans_lt sh
  intro f h
  simp only [visit,ne,if_false,low.not_ge,useful',lop.not_ge,decide_false,Bool.not_true,Bool.false_or,List.all_eq_true] at h
  have mem {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) : b ∈ List.range' a (c+1-a) := by
    simp; omega
  have rmem : t%210 ∈ (if 2*10^21 ≤ M*(210*(t/210))^2*(210*(t/210))^(k+1) then simple else residues) := by
    split
    next big =>
      have one : m = 1 := by
        by_contra bad
        have bl : 210*(t/210) ≤ t := by omega
        have left : (210*(t/210))^2 ≤ t^m :=
          (Nat.pow_le_pow_left bl 2).trans (Nat.pow_le_pow_right tp.pos (by omega))
        exact big.not_gt ((Nat.mul_le_mul (Nat.mul_le_mul_left M left)
          (Nat.pow_le_pow_left bl (k+1))).trans_lt sz)
      subst m
      simp only [viable,weight,zero_add,pow_one,Bool.and_eq_true,bne_iff_ne] at ok
      have cert : ∀ a : Fin 210, a.val ∈ residues → (1+a.val)%3 ≠ 0 → (1+a.val)%5 ≠ 0 → a.val ∈ simple := by decide +kernel
      have simplify {p : ℕ} (hp : p ∣ 210) : (1+t%210)%p = (1+t)%p := by
        rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hp,← Nat.add_mod]
      exact cert ⟨t%210,by omega⟩ res
        ((simplify (by decide : 3 ∣ 210)).trans_ne ok.1.1)
        ((simplify (by decide : 5 ∣ 210)).trans_ne ok.1.2)
    next => exact res
  have z := h (t/210) (mem off endpt) (t%210) rmem
  rw [show 210*(t/210)+t%210 = t by omega,accept] at z
  have dead : (k == 1 && t/10%8 != b%8) = false := by
    by_cases he : k = 1
    · simp [he,group he]
    · simp [he]
  simp only [dead,Bool.not_true,Bool.false_or] at z
  split at z
  next big =>
    have one : m = 1 := by
      by_contra bad
      exact big.not_gt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M
        (Nat.pow_le_pow_right tp.pos (by omega : 2 ≤ m)))).trans_lt sz)
    subst m
    simpa only [ok,Bool.not_true,Bool.false_or] using z
  next =>
    rw [List.all_eq_true] at z
    have el := z (t,m) (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨by simp;omega,ok⟩,rfl⟩)
    simpa only [sz.not_ge,decide_false,Bool.false_or] using el

set_option maxHeartbeats 3600000 in
private lemma exceptions {e p q r s t u i j k l m o : ℕ} {x : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t)
    (pclass : p = 23) (kinds : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43) (cut : ¬ (e = 2 ∧ 37 = q ∧ 195 ≤ r)) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ue : e ≤ 14) (ui : i ≤ 7) (uj : j ≤ 6) (uk : k ≤ 6) (ul : l ≤ 6) (um : m ≤ 6) (uo : o ≤ 6)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (size : 162*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 2*10^21)
    (eq : 121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o = 162*5^e*p^i*q^j*r^k*s^l*t^m*u^o+x) : False := by
  obtain ⟨m3,m5,m23⟩ := div_data (q := q) (r := r) (s := s) (t := t) (u := u) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) he pclass hi
  have good : ∀ T, T ∣ 121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o → viable T = true := fun _ => viable_of_dvd hx eq m3 m5 m23
  have vp : viable (weight p i) = true := by
    apply good
    iterate 5 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have vq : viable (weight q j) = true := by
    apply good
    iterate 4 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have ii : 2 ≤ i := by
    by_contra! bad
    obtain rfl : i = 1 := by omega
    rw [pclass] at vp
    exact (by decide : viable (weight 23 1) ≠ true) vp
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 162
    (Nat.pow_le_pow_right (by decide : 0 < 5) he))
    ((Nat.pow_le_pow_left pclass.ge 2).trans (Nat.pow_le_pow_right (by omega) ii)))
    (hq.trans (Nat.le_self_pow hj.ne' q))
  have small : r < 2400 := fourth rs st tu hk hl hm ho g size (by decide)
  have memq : (q,j) ∈ heads := by
    exact List.mem_flatMap.mpr ⟨q,by simp [kinds],List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨by simp; omega,vq⟩,rfl⟩⟩
  have memr : (r,k) ∈ pairs 2400 := by
    apply member rp (by omega) (by omega) hk uk (good _ ?_)
    iterate 3 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have hh3 : 22 < 121*weight 5 e*weight p i*weight q j*weight r k := by
    have h5 : 22 < 121*weight 5 e := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      have h := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 1 ≤ z+1)
      rw [Nat.succ_eq_add_one,weight]; omega
    apply h5.trans_le
    iterate 3 apply le_trans _ (Nat.le_mul_of_pos_right _ (positive _ _))
    exact le_rfl
  have hh0 := hh3.trans_le (Nat.le_mul_of_pos_right _ (positive s l))
  have mems : ∀ f, visit ((r+3*k)%5*8+s/10%8) 1 r (121*weight 5 e*weight p i*weight q j*weight r k) (162*5^e*p^i*q^j*r^k) f = true → f s l = true := by
    refine wheel_member (W := weight t m*weight u o) (N := t^m*u^o) (by decide) (by intro; omega) sp (by omega) rs hl ul hx hh3 ?_ ?_ ?_ ?_ ?_ (good _ ?_)
    · exact Nat.mul_lt_mul_of_lt_of_lt (larger hm) (larger ho)
    · rw [pow_two]
      exact Nat.mul_le_mul ((by omega : s ≤ t).trans (Nat.le_self_pow hm.ne' t))
        ((by omega : s ≤ u).trans (Nat.le_self_pow ho.ne' u))
    · have h := Nat.mul_le_mul (single_ratio (i := m) tp.pos (by omega : s ≤ t))
        (single_ratio (i := o) (by omega : 0 < u) (by omega : s ≤ u))
      simpa only [show 1+1 = (2:ℕ) by decide,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
    · simp only [← mul_assoc]; exact size
    · simp only [← mul_assoc]; exact eq
    · iterate 2 apply dvd_mul_of_dvd_left
      exact Nat.dvd_mul_left _ _
  have memt : ∀ f, visit ((r+3*k)%5*8+s/10%8) 0 s (121*weight 5 e*weight p i*weight q j*weight r k*weight s l) (162*5^e*p^i*q^j*r^k*s^l) f = true → f t m = true := by
    refine wheel_member (by decide) (by omega) tp (by omega) st hm um hx hh0 (larger ho) ?_ ?_ size eq (good _ ?_)
    · rw [pow_one]; exact (by omega : t ≤ u).trans (Nat.le_self_pow ho.ne' u)
    · rw [pow_one,pow_one]; exact single_ratio (by omega) (by omega)
    · exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have row2 : walk ((r+3*k)%5*8+s/10%8) 3 q (121*weight 5 e*weight p i*weight q j) (162*5^e*p^i*q^j) = true := by
    have alive : viable (121*weight 5 e*weight p i) = true := by
      apply good
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    rw [pclass] at alive ⊢
    let b := (q+2*e+i+j)%3*40 + (r+3*k)%5*8 + s/10%8
    have row := checked b (by unfold b; omega)
    simp only [verify,List.all_eq_true] at row
    have test := row e (by simp;omega) i (by simp;omega)
    simp only [alive,Bool.not_true,Bool.false_or,List.all_eq_true] at test
    have key : b/40 = (q+2*e+i+j)%3 := by unfold b; omega
    have part : b%40 = (r+3*k)%5*8+s/10%8 := by unfold b; omega
    simpa [key,part] using test (q,j) memq
  have row3 : walk ((r+3*k)%5*8+s/10%8) 2 r (121*weight 5 e*weight p i*weight q j*weight r k) (162*5^e*p^i*q^j*r^k) = true := by
    have ab : (162*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < (121*weight 5 e*weight p i*weight q j)*(weight r k*weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (162*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row2 (good _ ?_) qr ?_ ab sz ?_ ?_
    · iterate 4 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · intro f hf
      simp only [visit,if_true,List.all_eq_true] at hf
      have split : ((r+3*k)%5*8+s/10%8)/8 = (r+3*k)%5 := by omega
      have uncovered : ¬(q = 37 ∧ 195 ≤ r ∧ 162*5^e*p^i*q^j%125 ≠ 0) := by
        rintro ⟨h,t,m⟩
        have extra : 3 ≤ e := by omega
        apply m
        apply Nat.mod_eq_zero_of_dvd
        iterate 2 apply dvd_mul_of_dvd_left
        exact dvd_mul_of_dvd_right (pow_dvd_pow 5 extra) _
      simpa [split, and_assoc, uncovered] using hf (r,k) memr
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := k) rp.pos (by omega : q+2 ≤ r))) (single_ratio (i := l) sp.pos (by omega : q+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : q+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : q+2 ≤ u))
      simpa only [show q+2-1 = q+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show q+2 ≤ r by omega).trans (Nat.le_self_pow (by omega : k ≠ 0) r))) ((show q+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show q+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show q+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row4 : walk ((r+3*k)%5*8+s/10%8) 1 s (121*weight 5 e*weight p i*weight q j*weight r k*weight s l) (162*5^e*p^i*q^j*r^k*s^l) = true := by
    have ab : (162*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < (121*weight 5 e*weight p i*weight q j*weight r k)*(weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (162*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row3 (good _ ?_) rs mems ab sz ?_ ?_
    · iterate 3 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := l) sp.pos (by omega : r+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : r+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : r+2 ≤ u))
      simpa only [show r+2-1 = r+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show r+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show r+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show r+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row5 : walk ((r+3*k)%5*8+s/10%8) 0 t (121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (162*5^e*p^i*q^j*r^k*s^l*t^m) = true := by
    have ab : (162*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < (121*weight 5 e*weight p i*weight q j*weight r k*weight s l)*(weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (162*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row4 (good _ ?_) st memt ab sz ?_ ?_
    · iterate 2 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := m) tp.pos (by omega : s+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : s+2 ≤ u))
      simpa only [show s+2-1 = s+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show s+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show s+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have hh := hh0.trans_le (Nat.le_mul_of_pos_right _ (positive t m))
  have ok : viable (121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) = true := good _ (Nat.dvd_mul_right _ _)
  have sz : 162*5^e*p^i*q^j*r^k*s^l*t^m*(t+2) < 2*10^21 :=
    (Nat.mul_le_mul_left _ (tu.trans (Nat.le_self_pow (by omega : o ≠ 0) u))).trans_lt size
  simp only [walk,ok,sz.not_ge,decide_false,Bool.false_or,Bool.not_true] at row5
  exact terminal hx hh (by omega : 0 < u) ho uo size eq row5

private lemma low {n x : ℕ} (dv : 2025 ∣ n) (small : x < 23)
    (ok : ¬ (x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)) : Rep n x := by
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 23, (¬(t.val = 2 ∨ t.val = 7 ∨ t.val = 11 ∨ t.val = 22)) →
      reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2025 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨x,small⟩ ok)
  exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 2025 ∣ n) (seed : Span 23 n)
    (eq : sigma 1 n = 2*n+x) (bound : sigma 1 n * 3 ≤ 8*n)
    (ok : ¬ (x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)) (pos : 0 < x) : False := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at bound
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 23
  · exact low dv h ok
  exact seed x (by omega) (by omega)

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma close {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (pclass : p = 23) (kinds : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43) (cut : ¬ (e = 2 ∧ 37 = q ∧ 195 ≤ r)) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (81*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird) : False := by
  have hp : 23 ≤ p := pclass.ge
  have hq : 29 ≤ q := by omega
  have hr : 31 ≤ r := by omega
  have hs := gap (a := 33) (b := 37) sp (by omega) (by decide +kernel)
  have ht := gap (a := 39) (b := 41) tp (by omega) (by decide +kernel)
  have hu : 43 ≤ u := by omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have sz := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at eq' sz
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 162
    (Nat.pow_le_pow_right (by decide : 0 < 5) he))
    (hp.trans (Nat.le_self_pow hi.ne' p))) (hq.trans (Nat.le_self_pow hj.ne' q))
  have rsml : r < 6000 := fourth rs st tu hk hl hm ho g sz (by decide)
  obtain ⟨ue,ui,uj,uk,ul,um,uo⟩ := bounds hp hq hr hs ht hu he hi hj hk hl hm ho size
  have d : 2025 ∣ 81*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    iterate 6 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 he)
  refine finish hw d (cover pp qp rp sp tp up hp hq hr hs ht hu pclass (by omega) rsml qr rs st tu he hi hj hk hl hm ho size)
    eq ?_ ?_ hx
  · rw [sig]; exact upper hp hq hr hs ht hu
  · intro bad
    exact exceptions qp rp sp tp hq hr hs ht pclass kinds cut qr rs st tu he hi hj hk hl hm ho ue ui uj uk ul um uo bad sz eq'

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

private lemma linear_seed : Span 35 9315 := by
  let ds : List ℕ := [1,3,5,9,15,23,27,45,69]
  have cert : ∀ t : Fin 163, 35 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 9315 ∧ i ≤ 69 := by decide
  apply extend (ds := [81,115,135,207,345,405,621,1035,1863,3105]) (b := 69) (u := 162) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma linear_low {n y : ℕ} (d : 405 ∣ n) (h : y < 35) :
    (Rep n y ∨ (0 < y ∧ Rep n (y-1))) ∧ (6 ∣ y → Rep n y) := by
  let ds : List ℕ := [1,3,5,9,15,27]
  have sound : ∀ i ∈ ds, i ∣ 405 := by decide
  have cert : ∀ a : Fin 35, (reachable ds a.val = true ∨
      (0 < a.val ∧ reachable ds (a.val-1) = true)) ∧
      (6 ∣ a.val → reachable ds a.val = true) := by decide +kernel
  have rep {u : ℕ} (hu : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) hu
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans d,he⟩
  obtain ⟨k,g⟩ := cert ⟨y,h⟩
  refine ⟨?_,fun h6 => rep (g h6)⟩
  rcases k with k|⟨a,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨a,rep k⟩

private lemma linear_start {p i : ℕ} (pc : 23 = p) (hi : 0 < i) : Span 35 (405*p^i) := by
  subst p
  have digits : ∀ t, ∃ d ≤ 83, d%23 = t%23 ∧ Rep 405 d := by
    let ds : List ℕ := [1,3,5,9,15,27,45]
    have cert : ∀ i : Fin 23, ∃ v : Fin 58, v.val%23 = i.val ∧ reachable ds v.val = true := by
      decide +kernel
    intro t
    obtain ⟨v,he,hr⟩ := cert ⟨t%23,Nat.mod_lt _ (by decide)⟩
    have sound : ∀ i ∈ ds, i ∣ 405 := by decide
    obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
    exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ',← mul_assoc]
  exact repeat_power linear_seed (by decide) (by decide) (by decide) (by decide) digits j

private lemma linear_cover {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (hq : 29 ≤ q) (hr : 31 ≤ r) (hs : 37 ≤ s) (ht : 41 ≤ t) (hu : 43 ≤ u)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : 23 = p) (size : 405*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (ab : 2*(405*p^i*q^j*r^k*s^l*t^m*u^o) < 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (prim : ∀ d ∈ (405*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    Span 35 (405*p^i*q^j*r^k*s^l*t^m*u^o) ∧ 405 ∣ 405*p^i*q^j*r^k*s^l*t^m*u^o := by
  have fq : ¬ q ∣ 405*p^i := prime_step qp (avoids 1 qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 405*p^i*q^j :=
    prime_step rp (prime_step rp (avoids 1 rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 405*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids 1 sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 405*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids 1 tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 405*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids 1 up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := linear_start pc hi
  have g1 := Nat.mul_le_mul_left 405 (hp.trans (Nat.le_self_pow hi.ne' p))
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow hj.ne' q))
  have d1 := Nat.dvd_mul_right 405 (p^i)
  have d2 := dvd_mul_of_dvd_left d1 (q^j)
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have wide : 5*(2*u+35) ≤ 4*(405*p^i*q^j*r^k*s^l*t^m) := by
    refine width (T := 726*weight p i*weight q j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ ?_ ?_ ab
    · iterate 5 apply dvd_mul_of_dvd_left
      decide
    · exact dvd_trans (by decide : 3 ∣ 405) d5
    · have h := prim (405*p^i*q^j*r^k*s^l*t^m) (Nat.mem_properDivisors.mpr ⟨Nat.dvd_mul_right _ _, by
        have grow := hu.trans (Nat.le_self_pow ho.ne' u)
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < u^o)
          (show 0 < 405*p^i*q^j*r^k*s^l*t^m by omega)⟩)
      have sig := sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := 0)
        pp qp rp sp tp up hp pq qr rs st tu
      simp only [pow_zero,weight,mul_one] at sig
      change sigma 1 (405*p^i*q^j*r^k*s^l*t^m) = 726*weight p i*weight q j*weight r k*weight s l*weight t m at sig
      rw [← sig,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at h
      omega
  have rlim : r < 12000 := fourth rs st tu hk hl hm ho (Nat.mul_le_mul_left 2 g2)
    (by simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) (by decide)
  have qlim : q < 3000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g1
      (z.trans (Nat.le_self_pow hj.ne' q))) ((by omega : 3000 ≤ r).trans (Nat.le_self_pow hk.ne' r)))
      ((by omega : 3000 ≤ s).trans (Nat.le_self_pow hl.ne' s)))
      ((by omega : 3000 ≤ t).trans (Nat.le_self_pow hm.ne' t)))
      ((by omega : 3000 ≤ u).trans (Nat.le_self_pow ho.ne' u))
    exact (show ¬405*23*3000*3000*3000*3000*3000 < 10^21 by decide) (g.trans_lt size)
  have us : s < 60000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow (by omega : l ≠ 0) s)))
      ((by omega : 60000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 60000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬405*23*29*31*60000*60000*60000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 2500000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 2500000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬405*23*29*31*37*2500000*2500000 < 10^21 by decide) (g.trans_lt size)
  have low {n y : ℕ} (d : 405 ∣ n) (h : y < 35) : Rep n y ∨ (0 < y ∧ Rep n (y-1)) := (linear_low d h).1
  have c2 := grow c1 (fun _ => low d1) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ => low d2) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ => low d3) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ => low d4) tp.pos ft (by omega) m
  exact ⟨grow c5 (fun _ => low d5) up.pos fu wide o, dvd_mul_of_dvd_left d5 _⟩

private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 23 ≤ p) (pc : 23 = p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 405*p^i*q^j*r^k*s^l*t^m*u^o < 10^21)
    (hw : (405*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (405*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hq := gap (a := 25) (b := 29) qp (by omega) (by decide +kernel)
  have hr : 31 ≤ r := by omega
  have hs := gap (a := 33) (b := 37) sp (by omega) (by decide +kernel)
  have ht := gap (a := 39) (b := 41) tp (by omega) (by decide +kernel)
  have hu : 43 ≤ u := by omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig : sigma 1 (405*p^i*q^j*r^k*s^l*t^m*u^o) = 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o :=
    sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o)
      pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have ab : 2*(405*p^i*q^j*r^k*s^l*t^m*u^o) < 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by rw [eq']; exact Nat.lt_add_of_pos_right hx
  obtain ⟨reach,d⟩ := linear_cover pp qp rp sp tp up hp hq hr hs ht hu pq qr rs st tu
    hi hj hk hl hm ho pc size ab prim
  have ub : (726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤
      8*(405*p^i*q^j*r^k*s^l*t^m*u^o) :=
    upper (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp hq hr hs ht hu
  have dx : 6 ∣ x := by
    have a : 6 ∣ 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    have b : 3 ∣ 405*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    omega
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 35
  · exact (linear_low d h).2 dx
  exact reach x (by omega) (by omega)

end Odd19Fourth

open Odd19Fourth in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro he xs ys ⟨hxs,hys,len⟩ ord
  obtain ⟨h19,h25,h41,h47,h49,h37⟩ := he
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
  obtain rfl : 4 = ea := ha trivial
  change 19 ≤ p at lo
  change 1 ≤ e at one
  by_cases c19 : 19 = p
  · refine h19 [(3,4),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,one,by simp⟩,⟨(p,i),_,⟨pp,c19,hi,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,oq,hj,
        qr,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c25 : 25 ≤ p
  · refine h25 [(3,4),(5,e)] [(p,i),(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,one,by simp⟩,rfl,rfl⟩,rfl⟩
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
      List.prod_nil,mul_one,← mul_assoc] at size hw prim
    exact linear pp qp rp sp tp up c23.le c23 pq qr rs st tu hi hj hk hl hm ho size hw prim
  have two : 2 ≤ e := by omega
  by_cases c41 : 41 = q
  · refine h41 [(3,4),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,c41,hj,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c47 : 47 = q
  · refine h47 [(3,4),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,c47,hj,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases c49 : 49 ≤ q
  · refine h49 [(3,4),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,by simp⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,oq,hj,
        qr,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  by_cases cs : e = 2 ∧ 37 = q ∧ 195 ≤ r
  · refine h37 [(3,4),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,⟨a3,rfl,le_rfl,fun _ => rfl⟩,⟨(5,e),_,⟨b5,rfl,two,fun _ => cs.1.symm⟩,⟨(p,i),_,⟨pp,c23,hi,by simp⟩,⟨(q,j),_,⟨qp,cs.2.1,hj,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,or',hk,
        rs,by omega,sp,os,hl,
        st,by omega,tp,ot',hm,
        tu,by omega,up,ou,ho,trivial⟩
  have kinds : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43 := by
    have test : ∀ a : Fin 49, 25 ≤ a.val → a.val.Prime →
        a.val = 29 ∨ a.val = 31 ∨ a.val = 37 ∨ a.val = 41 ∨ a.val = 43 ∨ a.val = 47 := by decide +kernel
    have h : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := test ⟨q,by omega⟩ (by omega : 25 ≤ q) qp
    omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw
  exact close pp qp rp sp tp up c23.symm kinds cs pq qr rs st tu two hi hj hk hl hm ho size hw
