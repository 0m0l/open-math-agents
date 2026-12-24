import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel

/-! With 3²·5ᵉ·29ⁱ fixed and five further primes q<r<s<t<u, abundance gives
s < 430. Lift the divisor-sum interval above 36 through each prime power.
When 29 occurs once, the deficiency of the prefix through t is divisible by
ten. When 29 repeats, the size bound alone controls u. For excess 2, 22 or
36, σ cannot be divisible by 5, 12 or 29. Filter the first powers accordingly.
With M twice the prefix through s and T its divisor sum, abundance requires
(M−T)t < 2M. Enumerate this range in blocks, retaining only viable prime
powers, and use the final linear remainder or unique higher-power candidate. -/
namespace Odd29i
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

private def Interval (n : ℕ) : Prop := ∀ t, 37 ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (n b u : ℕ) : Prop := ∀ t, 37 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + 36 ≤ u) && certificate n ds d (u+d)

private lemma extend {ds : List ℕ} {n b u : ℕ} (w : Window n b u)
    (h : certificate n ds b u = true) : Interval n := by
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

private lemma seed29 : Interval (225*29) := by
  let ds : List ℕ := [1,3,5,9,15,25,29,45,75]
  have cert : ∀ t : Fin 171, 37 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225*29 ∧ i ≤ 75 := by decide
  apply extend (ds := [87,145,225,261,435,725,1305,2175]) (b := 75) (u := 170) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma first_digits {p : ℕ} (hp : p = 29) (t : ℕ) :
    ∃ d ≤ 83, d%p = t%p ∧ Rep 225 d := by
  let ds : List ℕ := [1,3,5,9,15,25,45,75]
  subst p
  have cert : ∀ i : Fin 29, ∃ d : Fin 66, d.val%29 = i.val ∧ reachable ds d.val = true := by
    decide +kernel
  obtain ⟨d,hd,r⟩ := cert ⟨t%29,Nat.mod_lt t (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) r
  exact ⟨d.val,by omega,hd,s,fun i hi => sound i (hs i hi),he⟩

private lemma five_digit (t : ℕ) : ∃ d ≤ 12, d%5 = t%5 ∧ Rep 9 d := by
  have cert : ∀ i : Fin 5, ∃ v : Fin 13, v.val%5 = i.val ∧ reachable [1,3,9] v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ([1,3,9] : List ℕ), i ∣ 9 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := [1,3,9]) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

/-- For a repeated prime, reserve a set of digits free of that prime. -/
private lemma repeat_power {n m p : ℕ} (seed : Interval m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(37*p+83) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 83, d%p = t%p ∧ Rep n d) (i : ℕ) : Interval (m*p^i) := by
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
    have lower : 37 ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma first {p : ℕ} (hp : p = 29) (a i : ℕ) :
    Interval (9*5^(a+2)*p^(i+1)) := by
  have base : Interval (225*p) := by
    exact hp ▸ seed29
  have fresh : ¬ p ∣ 225 := by subst p; decide
  have h := repeat_power base (by omega) fresh (Nat.dvd_mul_right _ _) (by omega) (first_digits hp) i
  have digits : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  have wide : 5*(37*5+83) ≤ 4*(225*p*p^i) := by
    have := Nat.le_mul_of_pos_right (225*p) (pow_pos (by omega : 0 < p) i)
    omega
  have d : 9 ∣ 225*p*p^i := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  rw [show 9*5^(a+2)*p^(i+1) = 225*p*p^i*5^a by rw [pow_add,pow_succ p]; ring]
  exact repeat_power h (by decide) (by decide) d wide digits a

/-- Any missing coefficient below 37 is preceded by an attainable one. -/
private lemma adjacent {n y : ℕ} (seed : Interval n) (dv : 225 ∣ n) (small : 5*y ≤ 4*n) :
    Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
  by_cases h : 37 ≤ y
  · exact .inl (seed y h small)
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 37, reachable ds t.val = true ∨
      (0 < t.val ∧ reachable ds (t.val-1) = true) := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩
  rcases cert ⟨y,by omega⟩ with k|⟨g,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨g,rep k⟩

private lemma grow {B p : ℕ} (seed : Interval B) (dv : 225 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(2*p+37) ≤ 4*B) (i : ℕ) : Interval (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-37) hp
    have hu : 5*((t-37)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 37+(t-37)%p+(t-37)/p*p = t := by
      rw [add_assoc,mul_comm ((t-37)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    rcases adjacent ih (dv.trans d) hu with k|⟨g,k⟩
    · exact eq ▸ join hp fresh d (seed (37+(t-37)%p) (by omega) (by omega)) k
    · have eq' : 37+(t-37)%p+p+((t-37)/p-1)*p = t := by
        rw [Nat.sub_mul,one_mul]
        have := Nat.le_mul_of_pos_left p g
        omega
      exact eq' ▸ join hp fresh d (seed (37+(t-37)%p+p) (by omega) (by omega)) k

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

private lemma parity {p : ℕ} (pp : p.Prime) (lo : 29 ≤ p) : 2 ∣ weight p 1 := by
  have h := pp.eq_two_or_odd.resolve_left (by omega)
  simp [weight]
  omega

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 29 ≤ p) : ¬p ∣ 9*5^e := by
  rw [pp.dvd_mul]
  exact not_or_intro (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 29 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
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
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 47) (i := o) (scale (a := 43) (i := m) (scale (a := 41) (i := l) (scale (a := 37) (i := k) (scale (a := 31) (i := j) (scale (a := 29) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*9347788800 ≤ 179153353795*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 9347788800) g (by decide)

private lemma too_late {e p q r s t u i j k l m o : ℕ}
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 430 ≤ s) (ht : 430 ≤ t) (hu : 430 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 430) (i := o) (scale (a := 430) (i := m) (scale (a := 430) (i := l) (scale (a := 37) (i := k) (scale (a := 31) (i := j) (scale (a := 29) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*9550226125440 ≤ 171901687165000*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 9550226125440) g (by decide)

private lemma bounds {e p q r s t u i j k l m o : ℕ}
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u)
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
    exact (show ¬9*5^16*29*31*37*41*43*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 29^8 ≤ p^i from (Nat.pow_le_pow_left hp 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*29^8*31*37*41*43*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (show 31^8 ≤ q^j from (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*29*31^8*37*41*43*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (show 37^8 ≤ r^k from (Nat.pow_le_pow_left hr 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gs)) (gt)) (gu)
    exact (show ¬225*29*31*37^8*41*43*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (show 41^8 ≤ s^l from (Nat.pow_le_pow_left hs 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gt)) (gu)
    exact (show ¬225*29*31*37*41^8*43*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (show 43^8 ≤ t^m from (Nat.pow_le_pow_left ht 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gu)
    exact (show ¬225*29*31*37*41*43^8*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (gt)) (show 47^8 ≤ u^o from (Nat.pow_le_pow_left hu 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬225*29*31*37*41*43*47^8 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 29^2 ≤ p^i from (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 31^2 ≤ q^j from (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 37^2 ≤ r^k from (Nat.pow_le_pow_left hr 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 41^2 ≤ s^l from (Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 43^2 ≤ t^m from (Nat.pow_le_pow_left ht 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (show 47^2 ≤ u^o from (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬225*29^2*31^2*37^2*41^2*43^2*47^2 < 10^21 by decide) (h.trans_lt size)

private lemma width {T B u o : ℕ} (hu : 1 < u) (b : 1000 ≤ B)
    (gap : 10 ∣ T) (dv : 5 ∣ B) (defic : T < 2*B)
    (ab : 2*(B*u^o) < T*weight u o) : 5*(2*u+37) ≤ 4*B := by
  have dm : 10 ∣ 2*B := Nat.mul_dvd_mul (dvd_refl 2) dv
  have d : T+10 ≤ 2*B := by omega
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
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u)
    (hp' : p = 29) (small : s < 430) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ab : 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (sig : sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) : Interval (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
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
  have c1 : Interval (9*5^e*p^i) := by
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
  have wide : 5*(2*u+37) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) := by
    by_cases simple : i = 1
    · refine width (T := 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ ?_ ?_ ab
      · iterate 4 apply dvd_mul_of_dvd_left
        rw [simple,hp']
        exact dvd_mul_of_dvd_right (by decide : 10 ∣ weight 29 1) _
      · exact dvd_trans (by decide : 5 ∣ 225) d5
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
    exact (show ¬225*29*31*37*41*2000000*2000000 < 10^21 by decide) (g.trans_lt size)
  have c2 := grow c1 d1 qp.pos fq (by omega) j
  have c3 := grow c2 d2 rp.pos fr (by omega) k
  have c4 := grow c3 d3 sp.pos fs (by omega) l
  have c5 := grow c4 d4 tp.pos ft (by omega) m
  have c6 := grow c5 d5 up.pos fu wide o
  exact c6

private lemma div_data {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u)
    (he : 2 ≤ e) (hp29 : p = 29) (hi : 0 < i) : 3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ 5 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ 29 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ ¬4 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
  have oddp {a : ℕ} (ap : a.Prime) (lo : 2 < a) : Odd a :=
    Nat.odd_iff.mpr (ap.eq_two_or_odd.resolve_left (by omega))
  have h : Odd (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
    exact Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (by decide : Odd 9) ((by decide : Odd 5).pow)) ((oddp pp (by omega)).pow)) ((oddp qp (by omega)).pow)) ((oddp rp (by omega)).pow)) ((oddp sp (by omega)).pow)) ((oddp tp (by omega)).pow)) ((oddp up (by omega)).pow)
  refine ⟨?_,?_,?_,?_⟩
  · iterate 7 apply dvd_mul_of_dvd_left
    decide
  · iterate 6 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  · iterate 5 apply dvd_mul_of_dvd_left
    subst p
    exact dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _
  · rw [show 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [← mul_assoc]; rfl]
    have := Nat.odd_iff.mp h
    omega

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T) && T%(M-T) != 36%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 6).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+22 && a != b+36)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 22 ∨ x = 36)
    (hh : 36 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 7)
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
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl|rfl
    · exact a hr
    · exact b hr
    exact c hr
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
  obtain ⟨⟨a',b'⟩,c'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl|rfl
  · exact a' eq
  · exact b' eq
  exact c' eq

private def viable (T : ℕ) : Bool := T%12 != 0 && T%5 != 0 && T%29 != 0

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 22 ∨ x = 36)
    (eq : W = M+x) (m3 : 3 ∣ M) (m5 : 5 ∣ M) (m29 : 29 ∣ M) (m4 : ¬4 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> have := dvd_trans (Nat.dvd_of_mod_eq_zero h) div <;> omega

private def powers (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 7).filter fun i => viable (weight p i)).map fun i => (p,i)

private def pairs : List (ℕ × ℕ) :=
  ((List.range' 31 (430-31)).filter (fun p => decide (Nat.Prime p))).flatMap powers

private lemma member {p i : ℕ} (pp : p.Prime) (lo : 31 ≤ p) (hi : p < 430)
    (ip : 0 < i) (iu : i ≤ 7) (h : viable (weight p i) = true) : (p,i) ∈ pairs := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨by simp; omega,
    decide_eq_true pp⟩,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp; omega,h⟩,rfl⟩⟩

private def useful (T M : ℕ) : Bool := 22 % Nat.gcd T M == 0 || 36 % Nat.gcd T M == 0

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
  else if k = 2 then pairs.filter (fun z => (z.1+3*z.2)%5 == b) else pairs

private def walk (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (2*10^21 ≤ M*(v+2)) || !viable T || last T M
  | k+1, v, T, M =>
    !viable T || decide (T*(v+2)^(k+2) ≤ M*(v+1)^(k+2)) || decide (2*10^21 ≤ M*(v+2)^(k+2)) ||
      (choices b k v T M).all fun (p,i) => decide (p < v+2) || walk b k p (T*weight p i) (M*p^i)

-- Group independent q and r rows to keep each kernel computation small.
private def bucket (e i q j : ℕ) := (e*2+i*3+q+j)%13

private def heads := ((List.range' 31 (75-31)).filter (fun p => decide (Nat.Prime p))).flatMap powers

private def verify (b : ℕ) : Bool :=
  (List.range' 2 14).all fun e => (List.range' 1 7).all fun i =>
    let T := 13*weight 5 e*weight 29 i
    let M := 18*5^e*29^i
    !viable T || heads.all fun (q,j) =>
      bucket e i q j != b/5 || walk (b%5) 3 q (T*weight q j) (M*q^j)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row0 : verify 0 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row1 : verify 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row2 : verify 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row3 : verify 3 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row4 : verify 4 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row5 : verify 5 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row6 : verify 6 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row7 : verify 7 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row8 : verify 8 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row9 : verify 9 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row10 : verify 10 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row11 : verify 11 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row12 : verify 12 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row13 : verify 13 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row14 : verify 14 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row15 : verify 15 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row16 : verify 16 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row17 : verify 17 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row18 : verify 18 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row19 : verify 19 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row20 : verify 20 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row21 : verify 21 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row22 : verify 22 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row23 : verify 23 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row24 : verify 24 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row25 : verify 25 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row26 : verify 26 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row27 : verify 27 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row28 : verify 28 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row29 : verify 29 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row30 : verify 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row31 : verify 31 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row32 : verify 32 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row33 : verify 33 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row34 : verify 34 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row35 : verify 35 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row36 : verify 36 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row37 : verify 37 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row38 : verify 38 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row39 : verify 39 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row40 : verify 40 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row41 : verify 41 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row42 : verify 42 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row43 : verify 43 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row44 : verify 44 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row45 : verify 45 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row46 : verify 46 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row47 : verify 47 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row48 : verify 48 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row49 : verify 49 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row50 : verify 50 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row51 : verify 51 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row52 : verify 52 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row53 : verify 53 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row54 : verify 54 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row55 : verify 55 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row56 : verify 56 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row57 : verify 57 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row58 : verify 58 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row59 : verify 59 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row60 : verify 60 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row61 : verify 61 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row62 : verify 62 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row63 : verify 63 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private lemma row64 : verify 64 = true := by decide +kernel


private lemma checked (b : ℕ) (hb : b < 65) : verify b = true := by
  interval_cases b
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64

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
    (hx : x = 2 ∨ x = 22 ∨ x = 36) (hh : 36 < T)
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
    simp only [useful,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (dvd_trans dx (by decide))
    · exact Or.inl dx
    · exact Or.inr dx
  have sz := (Nat.mul_le_mul_left (M*t^m) ((by omega : t ≤ u).trans (Nat.le_self_pow ho.ne' u))).trans_lt size
  have sh := (Nat.mul_le_mul_right t (Nat.mul_le_mul_left M (Nat.le_self_pow hm.ne' t))).trans_lt sz
  let b := t/210
  have hb : 210*b ≤ t := by dsimp [b]; omega
  have short : M*(210*b)^2 < 2*10^21 := by
    apply (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hb 2)).trans_lt
    rw [pow_two,← mul_assoc]; exact sh
  have accept : allowed s T M t = true := by
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨st,sh⟩,a⟩
  simp only [choices,useful',if_true]
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right bound)),?_⟩
  rw [if_pos short]
  refine List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t%210,res,by dsimp [b]; omega⟩,accept⟩,?_⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨by simp;omega,ok⟩,rfl⟩,decide_eq_true sz⟩

private lemma later {e p q r s t u i j k l m o : ℕ}
    (hp : 29 ≤ p) (hq : 75 ≤ q) (hr : 75 ≤ r) (hs : 75 ≤ s) (ht : 75 ≤ t) (hu : 75 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 75) (i := o) (scale (a := 75) (i := m) (scale (a := 75) (i := l) (scale (a := 75) (i := k) (scale (a := 75) (i := j) (scale (a := 29) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*248528741888 ≤ 4473193359375*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 248528741888) g (by decide)

set_option maxHeartbeats 3600000 in
private lemma exceptions {e p q r s t u i j k l m o : ℕ} {x : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u)
    (pclass : p = 29) (small : s < 430) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ue : e ≤ 15) (ui : i ≤ 7) (uj : j ≤ 7) (uk : k ≤ 7) (ul : l ≤ 7) (um : m ≤ 7) (uo : o ≤ 7)
    (hx : x = 2 ∨ x = 22 ∨ x = 36)
    (size : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 2*10^21)
    (eq : 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o = 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o+x) : False := by
  obtain ⟨m3,m5,m29,m4⟩ := div_data (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp hq hr hs ht hu he pclass hi
  have good : ∀ T, T ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o → viable T = true := fun _ => viable_of_dvd hx eq m3 m5 m29 m4
  have qs : q < 75 := by
    by_contra! bad
    have h := later (q := q) (r := r) (s := s) (t := t) (u := u) (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) hp bad (by omega) (by omega) (by omega) (by omega)
    simp only [mul_one,← mul_assoc] at h
    rw [eq] at h
    exact (Nat.lt_add_of_pos_right (by omega : 0 < x)).not_ge h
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
  have hh0 : 36 < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l := by
    have h5 : 36 < 13*weight 5 e := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      have h := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 1 ≤ z+1)
      rw [Nat.succ_eq_add_one,weight]; omega
    apply h5.trans_le
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (positive _ _))
    exact le_rfl
  have memt : (t,m) ∈ choices ((r+3*k)%5) 0 s (13*weight 5 e*weight p i*weight q j*weight r k*weight s l) (18*5^e*p^i*q^j*r^k*s^l) := by
    apply top_member tp ht st tu hm ho um hx hh0 size eq (good _ ?_)
    iterate 1 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have row2 : walk ((r+3*k)%5) 3 q (13*weight 5 e*weight p i*weight q j) (18*5^e*p^i*q^j) = true := by
    have alive : viable (13*weight 5 e*weight p i) = true := by
      apply good
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    rw [pclass] at alive ⊢
    let b := bucket e i q j * 5 + (r+3*k)%5
    have row := checked b (by unfold b bucket;omega)
    simp only [verify,List.all_eq_true] at row
    have test := row e (by simp;omega) i (by simp;omega)
    simp only [alive,Bool.not_true,Bool.false_or,List.all_eq_true] at test
    have key : b/5 = bucket e i q j := by unfold b; omega
    have part : b%5 = (r+3*k)%5 := by unfold b; omega
    simpa [key,part] using test (q,j) memq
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
    · exact List.mem_filter.mpr ⟨memr,by simp⟩
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := k) rp.pos (by omega : q+2 ≤ r))) (single_ratio (i := l) sp.pos (by omega : q+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : q+2 ≤ t))) (single_ratio (i := o) up.pos (by omega : q+2 ≤ u))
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
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := l) sp.pos (by omega : r+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : r+2 ≤ t))) (single_ratio (i := o) up.pos (by omega : r+2 ≤ u))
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
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := m) tp.pos (by omega : s+2 ≤ t))) (single_ratio (i := o) up.pos (by omega : s+2 ≤ u))
      simpa only [show s+2-1 = s+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show s+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show s+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have hh := hh0.trans_le (Nat.le_mul_of_pos_right _ (positive t m))
  have ok : viable (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) = true := good _ (Nat.dvd_mul_right _ _)
  have sz : 18*5^e*p^i*q^j*r^k*s^l*t^m*(t+2) < 2*10^21 :=
    (Nat.mul_le_mul_left _ (tu.trans (Nat.le_self_pow (by omega : o ≠ 0) u))).trans_lt size
  simp only [walk,ok,sz.not_ge,decide_false,Bool.false_or,Bool.not_true] at row5
  exact terminal hx hh up.pos ho uo size eq row5

private lemma even {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 29 ≤ p) (hq : 31 ≤ q) (hr : 37 ≤ r) (hs : 41 ≤ s) (ht : 43 ≤ t) (hu : 47 ≤ u)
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

private lemma low {n x : ℕ} (dv : 225 ∣ n) (small : x < 37) (even : 2 ∣ x)
    (ok : ¬ (x = 2 ∨ x = 22 ∨ x = 36)) : Rep n x := by
  let ds : List ℕ := [1,3,5,9,15,25]
  have cert : ∀ t : Fin 37, 2 ∣ t.val → (¬(t.val = 2 ∨ t.val = 22 ∨ t.val = 36)) →
      reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 225 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨x,small⟩ even ok)
  exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 225 ∣ n) (seed : Interval n)
    (even : 2 ∣ sigma 1 n) (eq : sigma 1 n = 2*n+x) (bound : sigma 1 n * 3 ≤ 8*n)
    (ok : ¬ (x = 2 ∨ x = 22 ∨ x = 36)) (pos : 0 < x) : False := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at bound even
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 37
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
    (pclass : p = 29) (lo : 31 ≤ q) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hp : 29 ≤ p := pclass.ge
  have hq := lo
  have hr := gap (a := 33) (b := 37) rp (by omega) (by decide +kernel)
  have hs := gap (a := 39) (b := 41) sp (by omega) (by decide +kernel)
  have ht : 43 ≤ t := by omega
  have hu := gap (a := 45) (b := 47) up (by omega) (by decide +kernel)
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have ab : 2*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by rw [eq']; exact Nat.lt_add_of_pos_right hx
  have tsmall : s < 430 := by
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
    exact exceptions pp qp rp sp tp up hp hq hr hs ht hu pclass tsmall qr rs st tu he hi hj hk hl hm ho ue ui uj uk ul um uo bad sz eq'

end Odd29i

open Odd29i in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs,hys,len⟩ _
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,tu,_,up,_,ho,_⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,e⟩,_,⟨_,rfl,he,_⟩,
    ⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  change 31 ≤ q at lo
  exact close (p := 29) pp qp rp sp tp up rfl lo lo qr rs st tu he hi hj hk hl hm ho size hw prim
