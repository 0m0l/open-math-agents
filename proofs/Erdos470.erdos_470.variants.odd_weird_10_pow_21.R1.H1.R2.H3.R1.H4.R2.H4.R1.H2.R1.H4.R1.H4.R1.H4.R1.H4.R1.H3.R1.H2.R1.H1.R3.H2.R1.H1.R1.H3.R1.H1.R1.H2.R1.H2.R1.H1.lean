import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! The harmonic mean bound from the last deficient divisor forces the
   power of 7 to equal one. Among the excesses below 19, only 6 and 18
   need arithmetic checks. A congruence modulo 27 eliminates all squares
   in the final four primes. Factor the resulting equation in the final
   pair of primes and check the short lists of possible divisors. -/
namespace Fixed43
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

private lemma final_digit {F t o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (hk : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
      2*(F*t^o)+x = sigma 1 F*weight t o → False)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have gap : sigma 1 F + K ≤ 2*F := by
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
  have aux (gap : sigma 1 F + 14 ≤ 2*F) : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have carry := room.elim (fun _ => aux (by omega)) id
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
  have lift : 7371 ∣ F*t^o := dvd_mul_of_dvd_left dv _
  by_cases h₁ : x = 12
  · apply contradict_weird hw pos he (by omega)
    rw [h₁]
    exact enlarge ⟨{3,9},by decide,by decide⟩ lift
  by_cases h₂ : x = 14
  · apply contradict_weird hw pos he (by omega)
    rw [h₂]
    exact enlarge ⟨{1,13},by decide,by decide⟩ lift
  exact exclude x (by omega) (by omega) g h₁ h₂ (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 4916457 ≤ F) (hk₀ : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 31 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 76 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 500000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 33 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 500000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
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
  refine final_digit ws d₃ (by omega) hk₀ ?_ ?_ tp ft' (by omega) ho ?_ ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rcases room with h|h
    · exact Or.inl h
    right
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 76 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 76 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f h => exclude x b c d e f h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 25 ≤ p) :
    sigma 1 (81*7^f*13^i*23^j*p^u) = 121*weight 7 f*weight 13 i*weight 23 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*23^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f23 : ¬23 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 23)
    (prime_step (by decide : Nat.Prime 23) (by decide : ¬23 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 23) f23,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma pref {n f i j p u a b c d : ℕ} (pp : p.Prime) (hp : 25 ≤ p)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) (qa : 1 < a) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u < 162*7^f*13^i*23^j*p^u := by
  have p0 := pp.pos
  have sub := proper_bound (f := 81*7^f*13^i*23^j*p^u) pos prim (by positivity) qa
    ((Nat.dvd_mul_right _ b).trans ((Nat.dvd_mul_right _ c).trans ((Nat.dvd_mul_right _ d).trans dv)))
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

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

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 25 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*23^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*23^j*p^u
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬d ∣ F := by
    have hn : ¬ d ∣ 81 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
      (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact prime_step dp (prime_step dp (prime_step dp (prime_step dp hn (by decide) (by omega))
      (by decide) (by omega)) (by decide) (by omega)) pp.pos dh
  have p0 := pp.pos
  have fp : 0 < F := by unfold F; positivity
  have fb : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (free pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (free pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [append_prime pc fc,append_prime pb fb,append_prime pa (free pa ha)] at sub
  unfold F at sub
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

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

set_option maxHeartbeats 1000000 in
private lemma general {f i j u q r s t k l m o K : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 45 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (shape : f = 1) (hk6 : 6 ≤ K) (wide : 14 ≤ K ∨ 76 ≤ q) (two : K ∣ 2*(81*7^f*13^i*23^j*43^u))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 23 j*weight 43 u)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
      121*weight 7 f*weight 13 i*weight 23 j*weight 43 u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by rw [shape]; exact start hi
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 hf)) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (23^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (43^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f from hf).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 23)
  have large := Nat.mul_le_mul mid (Nat.le_self_pow hu.ne' 43)
  have free {p : ℕ} (pp : p.Prime) (hp : 23 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f23 := free (by decide : Nat.Prime 23) le_rfl
  have f43 : ¬43 ∣ 81*7^f*13^i*23^j := prime_step (by decide) (free (by decide) (by decide)) (by decide) (by decide)
  have next {p : ℕ} (pp : p.Prime) (hp : 45 ≤ p) : ¬p ∣ 81*7^f*13^i*23^j*43^u :=
    prime_step pp (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have w₁ := grow initial d₁ (by decide) f23 (by omega) j
  have w₂ := grow w₁ d₂ (by decide) f43 (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) (by decide : Nat.Prime 43) (by decide)
  refine regular w₂ d₃ (by omega) hk6 two (by rw [eq]; exact multiple) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho wide ?_ size hw prim
  rw [eq]
  exact exclude

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private def allowed (S G a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 75) == 1 && Nat.gcd (a+1) G == 1 && S*(a+1)%27 != 0

/- Both possible excesses are checked in one pass by multiplying the two
   constants from the factorization in the last two primes. -/
private def testThird (V A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c ∨ 10^21 ≤ V*c^2) || (C % (A*c-T) != 0 && testThird V A T C cs)

private def testSecond (F S a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := S*(a+1)*(b+1)
    let A := (2*F)*a*b-T
    decide (10^21 ≤ F*a*b^3) ||
      ((decide (b ≤ a ∨ A = 0) || testThird (F*a*b) A T ((T*T+A*(T-6))*(T*T+A*(T-18))) bs) && testSecond F S a bs)

private def first (F S G : ℕ) (cs : List ℕ) : ℕ → ℕ → Bool
  | 0,z => !allowed S G (2*z+1) || testSecond F S (2*z+1) cs
  | k+1,z => first F S G cs k z && first F S G cs k (z+2^k)

private lemma third_sound {V A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird V A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T)
    (size : V*c^2 < 10^21) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    have hv := Nat.mul_le_mul_left V (Nat.pow_le_pow_left le 2)
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {F S a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond F S a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : F*a*b^3 < 10^21) (tdef : T = S*(a+1)*(b+1))
    (adef : A = (2*F)*a*b-T) (hi : A*c < 2*T) (lo : T < A*c)
    (size : F*a*b*c^2 < 10^21) : ¬ (A*c-T) ∣ (T*T+A*(T-6))*(T*T+A*(T-18)) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (F*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi size
      have ap : A ≠ 0 := by intro h; rw [h,zero_mul] at lo; omega
      rw [adef,tdef] at ap ⊢
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {cs : List ℕ} {F S G k z w : ℕ} (ok : first F S G cs k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed S G (2*w+1) = true) : testSecond F S (2*w+1) cs = true := by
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

set_option maxHeartbeats 3000000 in
private lemma exclude {F S G k z m n a b c d x : ℕ} {cs : List ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ha : 76 ≤ a)
    (lo : z ≤ a/2) (hi : a/2 < z+2^k) (ab : a < b) (bc : b < c) (cd : c < d)
    (lb : 2*m+1 ≤ b) (uc : c < 2*(m+n)+1) (lf : 27 ∣ F) (ls : 18 < S)
    (gf : G ∣ F) (cop : Nat.Coprime G 18) (bound : F*a*b*c*d < 10^21)
    (hx : x = 6 ∨ x = 18) (h₀ : S*(a+1)*(b+1)*(c+1)*(d+1) = 2*(F*a*b*c*d)+x)
    (list : cs = (List.range' (2*m+1) n 2).filter (allowed S G))
    (cert : first F S G cs k z = true) : False := by
  let M := S*(a+1)*(b+1)*(c+1)*(d+1)
  have good {p : ℕ} (pp : p.Prime) (ph : 76 ≤ p) (div : S*(p+1) ∣ M) :
      p = 2*(p/2)+1 ∧ allowed S G p = true := by
    have odd := pp.eq_two_or_odd
    have hp : Nat.gcd p (Nat.factorial 75) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) G
    have h₁ := ((Nat.gcd_dvd_left (p+1) G).trans (Nat.dvd_mul_left _ S)).trans div
    have h₂ : G ∣ 2*(F*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gf _) _) _) _
    have eq : M = 2*(F*a*b*c*d)+x := h₀
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) G ∣ 1 := by
      exact (Nat.dvd_gcd hd (h₁.trans (show x ∣ 18 by rcases hx with rfl|rfl <;> decide))).trans
        (dvd_of_eq cop.gcd_eq_one)
    have h₄ : S*(p+1)%27 ≠ 0 := by
      intro h
      have ho := (Nat.dvd_of_mod_eq_zero h).trans div
      have hu : 27 ∣ 2*(F*a*b*c*d) := by
        apply dvd_mul_of_dvd_right
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lf _) _) _) _
      omega
    exact ⟨by omega,by simp [allowed,hp,Nat.eq_one_of_dvd_one h₃,h₄]⟩
  obtain ⟨ra,ga⟩ := good pa ha (by exact ⟨(b+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rb,gb⟩ := good pb (by omega) (by exact ⟨(a+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rc,gc⟩ := good pc (by omega) (by exact ⟨(a+1)*(b+1)*(d+1),by unfold M; ring⟩)
  have sorted : cs.Pairwise (· < ·) := by
    rw [list]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 2)
  have candidate {y : ℕ} (hy : 2*m+1 ≤ y) (hu : y < 2*(m+n)+1)
      (res : y = 2*(y/2)+1) (ok : allowed S G y = true) : y ∈ cs := by
    rw [list,List.mem_filter,List.mem_range']
    exact ⟨⟨y/2-m,by omega,by omega⟩,ok⟩
  have mb := candidate lb (by omega) rb gb
  have mc := candidate (by omega) uc rc gc
  have ok := first_sound (w := a/2) cert lo hi (by rwa [← ra])
  rw [← ra] at ok
  have bh : F*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  let T := S*(a+1)*(b+1)
  let A := (2*F)*a*b-T
  have hT : x < T := by
    unfold T
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega : x ≤ 18) ls)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hA : A+T = (2*F)*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + x = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,show 0 < x by omega,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  have size : F*a*b*c^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cd.le) bound
  have div : A*c-T ∣ T*T+A*(T-x) := by
    refine ⟨A*d-T,?_⟩
    have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
    have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
    have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
    have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
    nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi lt size
  rcases hx with rfl | rfl
  · exact dvd_mul_of_dvd_left div _
  · exact dvd_mul_of_dvd_right div _

private lemma combine {F S G k z : ℕ} {cs : List ℕ} (left : first F S G cs k z = true)
    (right : first F S G cs k (z+2^k) = true) : first F S G cs (k+1) z = true := by
  rw [first,left,right]; rfl

private def candidates432 : List ℕ :=
  [151,157,163,193,199,211,241,271,277,283,313,331,373,379,
    397,409,421,439,457,463,487,499,523,541,547,577,607,613,
    619,631,661,673,691,709,733,739,751,757,787,823,829,877,
    907,967,991,997,1009,1033,1051,1069,1087,1093,1123,1129,1153,1171,
    1201,1213,1237,1249,1279,1291,1297,1303,1321,1327,1381,1423,1447,1453,
    1459,1489,1531,1543,1549,1579,1597,1621,1627,1657,1669,1699,1723,1753,
    1759,1783,1789,1801,1831,1867,1873,1879,1933,1951,1993,1999,2011,2017,
    2083,2089,2137,2143,2179,2203,2221,2251,2269,2293,2311,2341,2347,2371,
    2377,2383,2389,2467,2473,2503,2539,2551,2557,2593,2647,2671,2683,2689,
    2707,2719,2731,2749,2767,2791,2797,2803,2857,2887,2917,2971,3001,3019,
    3049,3061,3109,3169,3187,3217,3229,3253,3259,3271,3307,3313,3319,3343,
    3361,3391,3433,3463,3469,3511,3517,3529,3547,3559,3571,3607,3631,3637,
    3643,3673,3727,3733,3739,3823,3853,3889,3907,3931,3943,3967,4021,4027,
    4051,4057,4099,4111,4153,4177,4201,4219,4243,4261,4273,4327,4357,4363,
    4441,4447,4483,4513,4519,4561,4567,4597,4603,4621,4639,4651,4657,4663,
    4723,4789,4813,4831,4903,4909,4933,4951,4957,4993,4999,5023,5077,5101,
    5107,5113,5119,5167,5209,5227,5233,5281,5323,5413,5419,5437,5443,5449,
    5479,5521,5527,5569,5581,5623,5647,5653,5659,5689,5701,5737,5743,5779,
    5791,5821,5827,5839,5857,5869,5881,5923,6007,6037,6043,6067,6073,6079,
    6091,6121,6133,6151,6199,6211,6217,6241,6247,6337,6361,6367,6373,6379,
    6427,6451,6469,6529,6547,6553,6571,6619,6637,6661,6673,6679,6703,6709,
    6763,6781,6823,6829,6841,6871,6883,6907,6949,6961,6997,7039,7057,7159,
    7177,7207,7213,7219,7243,7297,7333,7351,7369,7387,7393,7411,7417,7459,
    7477,7507,7537,7549,7561,7603,7621,7639,7663,7687,7717,7723,7753,7759,
    7789,7873,7879,7921,7927,7933,7963,8011,8017,8053,8089,8101,8167,8179,
    8191,8209,8221,8263,8269,8311,8317,8353,8377,8383,8389,8419,8431,8443,
    8461,8467,8521,8563,8611,8629,8641,8677,8689,8713,8719,8731,8737,8779,
    8803,8821,8863,8881,8887,8893,8929,8941,8971,8989,9007,9013,9049,9067,
    9091,9103,9109,9133,9157,9181,9187,9241,9277,9283,9319,9343,9349,9391,
    9397,9403,9409,9433,9439,9511,9523,9601,9643,9649,9661,9679,9721,9733,
    9739,9769,9781,9787,9811,9817,9829,9859,9871,9901,9907,9949,9973,9991,
    10033,10039,10057,10069,10099,10111,10141,10159,10201,10267,10273,10333,10357,10369,
    10453,10459,10501,10531,10567,10573,10609,10627,10651,10657,10687,10729,10753,10771,
    10831,10837,10861,10873,10903,10909,10939,10957,10981,10987,11047,11071,11083,11113,
    11119,11149,11161,11173,11197,11239,11251,11287,11299,11317,11329,11371,11383,11443,
    11449,11467,11497,11503,11527,11551,11587,11593,11617,11659,11677,11701,11719,11743,
    11779,11827,11833,11839,11863,11887,11923,11929,11971,12007,12043,12049,12073,12091,
    12157,12163,12241,12253,12289,12301,12343,12367,12379,12391,12409,12421,12433,12451,
    12457,12517,12541,12547,12553,12577,12589,12601,12619,12637,12703,12721,12757,12763,
    12769,12799,12829,12841,12853,12877,12889,12919,12967,12979,13003,13009,13081,13093,
    13099,13147,13171,13177,13183,13219,13231,13249,13261,13267,13291,13297,13309,13381,
    13399,13417,13483,13513,13567,13591,13627,13633,13669,13681,13687,13693,13711,13723,
    13729,13807,13837,13843,13861,13879,13903,13921,13933,13963,14011,14071,14107,14149,
    14173,14197,14281,14317,14323,14341,14347,14359,14389,14401,14407,14431,14437,14449,
    14479,14551,14557,14563,14593,14647,14653,14659,14683,14731,14737,14779,14803,14821,
    14827,14851,14863,14869,14887,14929,14947,14983,15013,15031,15061,15073,15121,15139,
    15151,15187,15193,15199,15229,15241,15247,15277,15289,15319,15331,15349,15361,15373,
    15397,15439,15451,15481,15493,15541,15559,15583,15601,15607,15619,15643,15649,15661,
    15667,15727,15733,15739,15787,15811,15817,15853,15877,15901,15907,15913,15919,15943,
    15991,16033,16063,16069,16087,16111,16129,16189,16231,16273,16333,16363,16369,16381,
    16411,16417,16447,16453,16459,16567,16573,16633,16657,16669,16693,16699,16741,16747,
    16759,16831,16837,16843,16867,16879,16903,16921,16963,16987,16993,16999,17011,17041,
    17047,17053,17077,17137,17161,17167,17209,17239,17257,17293,17299,17377,17383,17389,
    17431,17449,17467,17473,17491,17509,17533,17539,17551,17557,17581,17599,17623,17659,
    17683,17707,17713,17749,17761,17767,17791,17827,17839,17851,17869,17881,17911,17923,
    17929,17959,17971,17977,18013,18049,18061,18079,18091,18097,18127,18133,18181,18211,
    18217,18223,18229,18253,18289,18301,18313,18379,18397,18427,18439,18457,18481,18517,
    18523,18541,18553,18637,18643,18679,18691,18757,18769,18793,18841,18973,19009,19051,
    19069,19087,19141,19153,19183,19219,19231,19237,19267,19303,19309,19321,19339,19381,
    19387,19423,19429,19441,19471,19477,19483,19489,19507,19519,19531,19597,19609,19699,
    19717,19729,19777,19801,19813,19819,19843,19861,19867,19891,19897,19927,19939,20011,
    20023,20029,20107,20113,20143,20161,20203,20233,20269,20287,20323,20347,20353,20359,
    20389,20407,20413,20431,20437,20443,20479,20497,20521,20533,20563,20599,20611,20641,
    20701,20707,20731,20737,20743,20749,20809,20833,20857,20899,20947,20959,20989,21001,
    21019,21031,21037,21061,21079,21121,21157,21169,21187,21193,21211,21247,21271,21277,
    21283,21313,21331,21379,21409,21487,21493,21523,21529,21577,21583,21589,21613,21649,
    21661,21673,21691,21733,21739,21751,21799,21817,21823,21829,21841,21859,21871,21877,
    21883,21961,21991,21997,22003,22027,22039,22051,22093,22111,22123,22129,22153,22159,
    22201,22213,22261,22279,22291,22303,22327,22339,22369,22381,22453,22501,22543,22549,
    22573,22621,22639,22657,22663,22669,22699,22717,22741,22783,22807,22873,22921,22927,
    22963,22969,22993,23011,23017,23041,23053,23059,23131,23143,23167,23173,23203,23209,
    23227,23251,23293,23311,23371,23377,23431,23473,23497,23509,23539,23557,23587,23593,
    23599,23623,23629,23671,23677,23707,23719,23761,23767,23773,23833,23857,23887,23899,
    23917,23929,23941,23977,24001,24007,24019,24043,24061,24091,24097,24109,24133,24139,
    24151,24169,24181,24223,24229,24253,24307,24319,24391,24421,24469,24481,24511,24523,
    24547,24571,24613,24631,24649,24691,24697,24727,24733,24763,24781,24799,24823,24841,
    24847,24859,24883,24889,24943,24967,24979,25009,25021,25033,25057,25117,25147,25153,
    25159,25183,25189,25237,25243,25261,25273,25303,25309,25321,25351,25357,25411,25447,
    25471,25537,25561,25573,25579,25603,25639,25651,25657,25693,25741,25747,25771,25777,
    25807,25813,25819,25849,25867,25873,25903,25933,25939,25951,25957,25981,26017,26029,
    26041,26083,26107,26113,26119,26149,26161,26167,26203,26209,26227,26251,26269,26287,
    26293,26317,26329,26371,26407,26437,26479,26497,26539,26563,26569,26647,26671,26713,
    26731,26737,26797,26821,26827,26833,26839,26869,26881,26947,26953,26959,26989,27007,
    27031,27043,27067,27073,27109,27127,27211,27241,27253,27259,27283,27331,27337,27361,
    27367,27409,27427,27451,27457,27487,27499,27529,27541,27571,27583,27631,27661,27673,
    27679,27697,27739,27751,27763,27799,27823,27847,27883,27889,27913,27919,27961,27997,
    28051,28057,28081,28087,28099,28123,28141,28201,28213,28219,28297,28309,28351,28387,
    28393,28411,28429,28459,28477,28513,28537,28549,28579,28591,28597,28603,28621,28627,
    28663,28669,28687,28711,28753,28759,28771,28789,28801,28813,28837,28843,28879,28891,
    28921,28927,29017,29023,29059,29083,29101,29131,29137,29143,29149,29167,29173,29179,
    29191,29221,29251,29269,29299,29311,29383,29389,29401,29437,29443,29467,29473,29503,
    29527,29569,29593,29599,29611,29629,29641,29671,29683,29719,29737,29779,29797,29803,
    29851,29863,29881,29893,29929,29941,29947,29983,29989,30049,30067,30091,30097,30103,
    30109,30139,30181,30187,30193,30223,30241,30259,30301,30307,30319,30361,30391,30397,
    30403,30427,30469,30493]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 90000000 in
private lemma list432 :
    candidates432 = (List.range' (2*75+1) 15175 2).filter (allowed 187064064 89999) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 90000000 in
private lemma rows432 : first 94768947 187064064 89999 candidates432 10 38 = true := by
  have h38 : first 94768947 187064064 89999 candidates432 3 38 = true := by decide +kernel
  have h46 : first 94768947 187064064 89999 candidates432 3 46 = true := by decide +kernel
  have h54 : first 94768947 187064064 89999 candidates432 3 54 = true := by decide +kernel
  have h62 : first 94768947 187064064 89999 candidates432 3 62 = true := by decide +kernel
  have h70 : first 94768947 187064064 89999 candidates432 3 70 = true := by decide +kernel
  have h78 : first 94768947 187064064 89999 candidates432 3 78 = true := by decide +kernel
  have h86 : first 94768947 187064064 89999 candidates432 3 86 = true := by decide +kernel
  have h94 : first 94768947 187064064 89999 candidates432 3 94 = true := by decide +kernel
  have h102 : first 94768947 187064064 89999 candidates432 3 102 = true := by decide +kernel
  have h110 : first 94768947 187064064 89999 candidates432 3 110 = true := by decide +kernel
  have h118 : first 94768947 187064064 89999 candidates432 3 118 = true := by decide +kernel
  have h126 : first 94768947 187064064 89999 candidates432 3 126 = true := by decide +kernel
  have h134 : first 94768947 187064064 89999 candidates432 3 134 = true := by decide +kernel
  have h142 : first 94768947 187064064 89999 candidates432 3 142 = true := by decide +kernel
  have h150 : first 94768947 187064064 89999 candidates432 3 150 = true := by decide +kernel
  have h158 : first 94768947 187064064 89999 candidates432 3 158 = true := by decide +kernel
  have h166 : first 94768947 187064064 89999 candidates432 3 166 = true := by decide +kernel
  have h174 : first 94768947 187064064 89999 candidates432 3 174 = true := by decide +kernel
  have h182 : first 94768947 187064064 89999 candidates432 3 182 = true := by decide +kernel
  have h190 : first 94768947 187064064 89999 candidates432 3 190 = true := by decide +kernel
  have h198 : first 94768947 187064064 89999 candidates432 3 198 = true := by decide +kernel
  have h206 : first 94768947 187064064 89999 candidates432 3 206 = true := by decide +kernel
  have h214 : first 94768947 187064064 89999 candidates432 3 214 = true := by decide +kernel
  have h222 : first 94768947 187064064 89999 candidates432 3 222 = true := by decide +kernel
  have h230 : first 94768947 187064064 89999 candidates432 3 230 = true := by decide +kernel
  have h238 : first 94768947 187064064 89999 candidates432 3 238 = true := by decide +kernel
  have h246 : first 94768947 187064064 89999 candidates432 3 246 = true := by decide +kernel
  have h254 : first 94768947 187064064 89999 candidates432 3 254 = true := by decide +kernel
  have h262 : first 94768947 187064064 89999 candidates432 3 262 = true := by decide +kernel
  have h270 : first 94768947 187064064 89999 candidates432 3 270 = true := by decide +kernel
  have h278 : first 94768947 187064064 89999 candidates432 3 278 = true := by decide +kernel
  have h286 : first 94768947 187064064 89999 candidates432 3 286 = true := by decide +kernel
  have h294 : first 94768947 187064064 89999 candidates432 3 294 = true := by decide +kernel
  have h302 : first 94768947 187064064 89999 candidates432 3 302 = true := by decide +kernel
  have h310 : first 94768947 187064064 89999 candidates432 3 310 = true := by decide +kernel
  have h318 : first 94768947 187064064 89999 candidates432 3 318 = true := by decide +kernel
  have h326 : first 94768947 187064064 89999 candidates432 3 326 = true := by decide +kernel
  have h334 : first 94768947 187064064 89999 candidates432 3 334 = true := by decide +kernel
  have h342 : first 94768947 187064064 89999 candidates432 3 342 = true := by decide +kernel
  have h350 : first 94768947 187064064 89999 candidates432 3 350 = true := by decide +kernel
  have h358 : first 94768947 187064064 89999 candidates432 3 358 = true := by decide +kernel
  have h366 : first 94768947 187064064 89999 candidates432 3 366 = true := by decide +kernel
  have h374 : first 94768947 187064064 89999 candidates432 3 374 = true := by decide +kernel
  have h382 : first 94768947 187064064 89999 candidates432 3 382 = true := by decide +kernel
  have h390 : first 94768947 187064064 89999 candidates432 3 390 = true := by decide +kernel
  have h398 : first 94768947 187064064 89999 candidates432 3 398 = true := by decide +kernel
  have h406 : first 94768947 187064064 89999 candidates432 3 406 = true := by decide +kernel
  have h414 : first 94768947 187064064 89999 candidates432 3 414 = true := by decide +kernel
  have h422 : first 94768947 187064064 89999 candidates432 3 422 = true := by decide +kernel
  have h430 : first 94768947 187064064 89999 candidates432 3 430 = true := by decide +kernel
  have h438 : first 94768947 187064064 89999 candidates432 3 438 = true := by decide +kernel
  have h446 : first 94768947 187064064 89999 candidates432 3 446 = true := by decide +kernel
  have h454 : first 94768947 187064064 89999 candidates432 3 454 = true := by decide +kernel
  have h462 : first 94768947 187064064 89999 candidates432 3 462 = true := by decide +kernel
  have h470 : first 94768947 187064064 89999 candidates432 3 470 = true := by decide +kernel
  have h478 : first 94768947 187064064 89999 candidates432 3 478 = true := by decide +kernel
  have h486 : first 94768947 187064064 89999 candidates432 3 486 = true := by decide +kernel
  have h494 : first 94768947 187064064 89999 candidates432 3 494 = true := by decide +kernel
  have h502 : first 94768947 187064064 89999 candidates432 3 502 = true := by decide +kernel
  have h510 : first 94768947 187064064 89999 candidates432 3 510 = true := by decide +kernel
  have h518 : first 94768947 187064064 89999 candidates432 3 518 = true := by decide +kernel
  have h526 : first 94768947 187064064 89999 candidates432 3 526 = true := by decide +kernel
  have h534 : first 94768947 187064064 89999 candidates432 3 534 = true := by decide +kernel
  have h542 : first 94768947 187064064 89999 candidates432 3 542 = true := by decide +kernel
  have h550 : first 94768947 187064064 89999 candidates432 3 550 = true := by decide +kernel
  have h558 : first 94768947 187064064 89999 candidates432 3 558 = true := by decide +kernel
  have h566 : first 94768947 187064064 89999 candidates432 3 566 = true := by decide +kernel
  have h574 : first 94768947 187064064 89999 candidates432 3 574 = true := by decide +kernel
  have h582 : first 94768947 187064064 89999 candidates432 3 582 = true := by decide +kernel
  have h590 : first 94768947 187064064 89999 candidates432 3 590 = true := by decide +kernel
  have h598 : first 94768947 187064064 89999 candidates432 3 598 = true := by decide +kernel
  have h606 : first 94768947 187064064 89999 candidates432 3 606 = true := by decide +kernel
  have h614 : first 94768947 187064064 89999 candidates432 3 614 = true := by decide +kernel
  have h622 : first 94768947 187064064 89999 candidates432 3 622 = true := by decide +kernel
  have h630 : first 94768947 187064064 89999 candidates432 3 630 = true := by decide +kernel
  have h638 : first 94768947 187064064 89999 candidates432 3 638 = true := by decide +kernel
  have h646 : first 94768947 187064064 89999 candidates432 3 646 = true := by decide +kernel
  have h654 : first 94768947 187064064 89999 candidates432 3 654 = true := by decide +kernel
  have h662 : first 94768947 187064064 89999 candidates432 3 662 = true := by decide +kernel
  have h670 : first 94768947 187064064 89999 candidates432 3 670 = true := by decide +kernel
  have h678 : first 94768947 187064064 89999 candidates432 3 678 = true := by decide +kernel
  have h686 : first 94768947 187064064 89999 candidates432 3 686 = true := by decide +kernel
  have h694 : first 94768947 187064064 89999 candidates432 3 694 = true := by decide +kernel
  have h702 : first 94768947 187064064 89999 candidates432 3 702 = true := by decide +kernel
  have h710 : first 94768947 187064064 89999 candidates432 3 710 = true := by decide +kernel
  have h718 : first 94768947 187064064 89999 candidates432 3 718 = true := by decide +kernel
  have h726 : first 94768947 187064064 89999 candidates432 3 726 = true := by decide +kernel
  have h734 : first 94768947 187064064 89999 candidates432 3 734 = true := by decide +kernel
  have h742 : first 94768947 187064064 89999 candidates432 3 742 = true := by decide +kernel
  have h750 : first 94768947 187064064 89999 candidates432 3 750 = true := by decide +kernel
  have h758 : first 94768947 187064064 89999 candidates432 3 758 = true := by decide +kernel
  have h766 : first 94768947 187064064 89999 candidates432 3 766 = true := by decide +kernel
  have h774 : first 94768947 187064064 89999 candidates432 3 774 = true := by decide +kernel
  have h782 : first 94768947 187064064 89999 candidates432 3 782 = true := by decide +kernel
  have h790 : first 94768947 187064064 89999 candidates432 3 790 = true := by decide +kernel
  have h798 : first 94768947 187064064 89999 candidates432 3 798 = true := by decide +kernel
  have h806 : first 94768947 187064064 89999 candidates432 3 806 = true := by decide +kernel
  have h814 : first 94768947 187064064 89999 candidates432 3 814 = true := by decide +kernel
  have h822 : first 94768947 187064064 89999 candidates432 3 822 = true := by decide +kernel
  have h830 : first 94768947 187064064 89999 candidates432 3 830 = true := by decide +kernel
  have h838 : first 94768947 187064064 89999 candidates432 3 838 = true := by decide +kernel
  have h846 : first 94768947 187064064 89999 candidates432 3 846 = true := by decide +kernel
  have h854 : first 94768947 187064064 89999 candidates432 3 854 = true := by decide +kernel
  have h862 : first 94768947 187064064 89999 candidates432 3 862 = true := by decide +kernel
  have h870 : first 94768947 187064064 89999 candidates432 3 870 = true := by decide +kernel
  have h878 : first 94768947 187064064 89999 candidates432 3 878 = true := by decide +kernel
  have h886 : first 94768947 187064064 89999 candidates432 3 886 = true := by decide +kernel
  have h894 : first 94768947 187064064 89999 candidates432 3 894 = true := by decide +kernel
  have h902 : first 94768947 187064064 89999 candidates432 3 902 = true := by decide +kernel
  have h910 : first 94768947 187064064 89999 candidates432 3 910 = true := by decide +kernel
  have h918 : first 94768947 187064064 89999 candidates432 3 918 = true := by decide +kernel
  have h926 : first 94768947 187064064 89999 candidates432 3 926 = true := by decide +kernel
  have h934 : first 94768947 187064064 89999 candidates432 3 934 = true := by decide +kernel
  have h942 : first 94768947 187064064 89999 candidates432 3 942 = true := by decide +kernel
  have h950 : first 94768947 187064064 89999 candidates432 3 950 = true := by decide +kernel
  have h958 : first 94768947 187064064 89999 candidates432 3 958 = true := by decide +kernel
  have h966 : first 94768947 187064064 89999 candidates432 3 966 = true := by decide +kernel
  have h974 : first 94768947 187064064 89999 candidates432 3 974 = true := by decide +kernel
  have h982 : first 94768947 187064064 89999 candidates432 3 982 = true := by decide +kernel
  have h990 : first 94768947 187064064 89999 candidates432 3 990 = true := by decide +kernel
  have h998 : first 94768947 187064064 89999 candidates432 3 998 = true := by decide +kernel
  have h1006 : first 94768947 187064064 89999 candidates432 3 1006 = true := by decide +kernel
  have h1014 : first 94768947 187064064 89999 candidates432 3 1014 = true := by decide +kernel
  have h1022 : first 94768947 187064064 89999 candidates432 3 1022 = true := by decide +kernel
  have h1030 : first 94768947 187064064 89999 candidates432 3 1030 = true := by decide +kernel
  have h1038 : first 94768947 187064064 89999 candidates432 3 1038 = true := by decide +kernel
  have h1046 : first 94768947 187064064 89999 candidates432 3 1046 = true := by decide +kernel
  have h1054 : first 94768947 187064064 89999 candidates432 3 1054 = true := by decide +kernel
  exact (combine (combine (combine (combine (combine (combine (combine h38 h46)
    (combine h54 h62))
    (combine (combine h70 h78)
    (combine h86 h94)))
    (combine (combine (combine h102 h110)
    (combine h118 h126))
    (combine (combine h134 h142)
    (combine h150 h158))))
    (combine (combine (combine (combine h166 h174)
    (combine h182 h190))
    (combine (combine h198 h206)
    (combine h214 h222)))
    (combine (combine (combine h230 h238)
    (combine h246 h254))
    (combine (combine h262 h270)
    (combine h278 h286)))))
    (combine (combine (combine (combine (combine h294 h302)
    (combine h310 h318))
    (combine (combine h326 h334)
    (combine h342 h350)))
    (combine (combine (combine h358 h366)
    (combine h374 h382))
    (combine (combine h390 h398)
    (combine h406 h414))))
    (combine (combine (combine (combine h422 h430)
    (combine h438 h446))
    (combine (combine h454 h462)
    (combine h470 h478)))
    (combine (combine (combine h486 h494)
    (combine h502 h510))
    (combine (combine h518 h526)
    (combine h534 h542))))))
    (combine (combine (combine (combine (combine (combine h550 h558)
    (combine h566 h574))
    (combine (combine h582 h590)
    (combine h598 h606)))
    (combine (combine (combine h614 h622)
    (combine h630 h638))
    (combine (combine h646 h654)
    (combine h662 h670))))
    (combine (combine (combine (combine h678 h686)
    (combine h694 h702))
    (combine (combine h710 h718)
    (combine h726 h734)))
    (combine (combine (combine h742 h750)
    (combine h758 h766))
    (combine (combine h774 h782)
    (combine h790 h798)))))
    (combine (combine (combine (combine (combine h806 h814)
    (combine h822 h830))
    (combine (combine h838 h846)
    (combine h854 h862)))
    (combine (combine (combine h870 h878)
    (combine h886 h894))
    (combine (combine h902 h910)
    (combine h918 h926))))
    (combine (combine (combine (combine h934 h942)
    (combine h950 h958))
    (combine (combine h966 h974)
    (combine h982 h990)))
    (combine (combine (combine h998 h1006)
    (combine h1014 h1022))
    (combine (combine h1030 h1038)
    (combine h1046 h1054)))))))

private def candidates434 : List ℕ :=
  [157,163,173,191,193,199,211,227,239,241,263,271,277,281,
    283,313,317,331,347,353,373,379,383,397,401,409,421,439,
    443,457,463,479,487,491,499,509,523,541,547,563,569,577,
    599,607,613,617,619,631,641,653,659,661,673,677,691,709,
    733,739,743,751,757,761,787,821,823,829,877,887,907,911,
    929,941,947,967,977,983,991,997,1009,1019,1033,1051,1069,1087,
    1093,1109,1123,1129,1153,1163,1171,1181,1193,1201,1213,1229,1237,1249,
    1279,1283,1291,1297,1303,1307,1319,1321,1327,1361,1373,1381,1409,1423,
    1433,1447,1451,1453,1459,1487,1489,1499,1523,1531,1543,1549,1571,1579,
    1597,1607,1613,1621,1627,1657,1667,1669,1697,1699,1723,1733,1753,1759,
    1783,1787,1789,1801,1811,1823,1831,1867,1873,1877,1879,1901,1913,1933,
    1951,1993,1999,2003,2011,2017,2039,2081,2083,2089,2111,2129,2137,2143,
    2153,2179,2203,2221,2237,2243]

set_option maxHeartbeats 6000000 in
private lemma list434 :
    candidates434 = (List.range' (2*78+1) 1047 2).filter (allowed 31628137728 89999) := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 90000000 in
private lemma rows434 : first 16015952043 31628137728 89999 candidates434 8 39 = true := by
  have h39 : first 16015952043 31628137728 89999 candidates434 3 39 = true := by decide +kernel
  have h47 : first 16015952043 31628137728 89999 candidates434 3 47 = true := by decide +kernel
  have h55 : first 16015952043 31628137728 89999 candidates434 3 55 = true := by decide +kernel
  have h63 : first 16015952043 31628137728 89999 candidates434 3 63 = true := by decide +kernel
  have h71 : first 16015952043 31628137728 89999 candidates434 3 71 = true := by decide +kernel
  have h79 : first 16015952043 31628137728 89999 candidates434 3 79 = true := by decide +kernel
  have h87 : first 16015952043 31628137728 89999 candidates434 3 87 = true := by decide +kernel
  have h95 : first 16015952043 31628137728 89999 candidates434 3 95 = true := by decide +kernel
  have h103 : first 16015952043 31628137728 89999 candidates434 3 103 = true := by decide +kernel
  have h111 : first 16015952043 31628137728 89999 candidates434 3 111 = true := by decide +kernel
  have h119 : first 16015952043 31628137728 89999 candidates434 3 119 = true := by decide +kernel
  have h127 : first 16015952043 31628137728 89999 candidates434 3 127 = true := by decide +kernel
  have h135 : first 16015952043 31628137728 89999 candidates434 3 135 = true := by decide +kernel
  have h143 : first 16015952043 31628137728 89999 candidates434 3 143 = true := by decide +kernel
  have h151 : first 16015952043 31628137728 89999 candidates434 3 151 = true := by decide +kernel
  have h159 : first 16015952043 31628137728 89999 candidates434 3 159 = true := by decide +kernel
  have h167 : first 16015952043 31628137728 89999 candidates434 3 167 = true := by decide +kernel
  have h175 : first 16015952043 31628137728 89999 candidates434 3 175 = true := by decide +kernel
  have h183 : first 16015952043 31628137728 89999 candidates434 3 183 = true := by decide +kernel
  have h191 : first 16015952043 31628137728 89999 candidates434 3 191 = true := by decide +kernel
  have h199 : first 16015952043 31628137728 89999 candidates434 3 199 = true := by decide +kernel
  have h207 : first 16015952043 31628137728 89999 candidates434 3 207 = true := by decide +kernel
  have h215 : first 16015952043 31628137728 89999 candidates434 3 215 = true := by decide +kernel
  have h223 : first 16015952043 31628137728 89999 candidates434 3 223 = true := by decide +kernel
  have h231 : first 16015952043 31628137728 89999 candidates434 3 231 = true := by decide +kernel
  have h239 : first 16015952043 31628137728 89999 candidates434 3 239 = true := by decide +kernel
  have h247 : first 16015952043 31628137728 89999 candidates434 3 247 = true := by decide +kernel
  have h255 : first 16015952043 31628137728 89999 candidates434 3 255 = true := by decide +kernel
  have h263 : first 16015952043 31628137728 89999 candidates434 3 263 = true := by decide +kernel
  have h271 : first 16015952043 31628137728 89999 candidates434 3 271 = true := by decide +kernel
  have h279 : first 16015952043 31628137728 89999 candidates434 3 279 = true := by decide +kernel
  have h287 : first 16015952043 31628137728 89999 candidates434 3 287 = true := by decide +kernel
  exact (combine (combine (combine (combine (combine h39 h47)
    (combine h55 h63))
    (combine (combine h71 h79)
    (combine h87 h95)))
    (combine (combine (combine h103 h111)
    (combine h119 h127))
    (combine (combine h135 h143)
    (combine h151 h159))))
    (combine (combine (combine (combine h167 h175)
    (combine h183 h191))
    (combine (combine h199 h207)
    (combine h215 h223)))
    (combine (combine (combine h231 h239)
    (combine h247 h255))
    (combine (combine h263 h271)
    (combine h279 h287)))))

private lemma count {a b c d i j k l F L Q : ℕ} (pos : 0 < Q) {z : ℕ} (limit : 10^21 ≤ F*L^4*Q^z)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : L^4 ≤ a*b*c*d) (bound : F*a^i*b^j*c^k*d^l < 10^21) :
    (i-1)+(j-1)+(k-1)+(l-1) < z := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1)) =
      F*(a*b*c*d)*Q^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  by_contra! hlower
  have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
    (Nat.pow_le_pow_right pos hlower)) h
  exact limit.not_gt h'

private lemma weight_mod {p i : ℕ} (pp : p.Prime) (ph : 3 < p) (hi : 1 ≤ i) (up : i ≤ 2)
    (ne : ¬3 ∣ weight p i) : Nat.ModEq 3 (weight p i) (2^i) := by
  have n : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · simp only [weight,Nat.reduceAdd,pow_one] at ne ⊢
    change (1+p)%3 = 2%3
    omega
  have h : p%3 = 1 ∨ p%3 = 2 := by omega
  have w : weight p 2%3 = (1+p%3+p%3*(p%3))%3 := by
    simp only [weight,Nat.reduceAdd,pow_one,pow_two,Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  have eq : weight p 2%3 = 1 := by rcases h with h|h <;> rw [h] at w <;> omega
  exact eq.trans (by decide : 1 = 2^2%3)

private lemma tail_mod {q r s t k l m o B C : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 3 < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sum : k+l+m+o ≤ 5) (hb : 27 ∣ B) (hs : 9*C*weight q k*weight r l*weight s m*weight t o = B+18) :
    (C*2^(k+l+m+o))%3 = 2 := by
  obtain ⟨v,hv⟩ := hb
  have eq : C*weight q k*weight r l*weight s m*weight t o = 3*v+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    rw [hv] at hs
    convert hs using 1 <;> ring
  have ne : ¬3 ∣ C*weight q k*weight r l*weight s m*weight t o := by omega
  simp only [Nat.prime_three.dvd_mul,not_or] at ne
  have res := (((Nat.ModEq.refl (n := 3) C).mul (weight_mod qp hq hk (by omega) ne.1.1.1.2)).mul
    (weight_mod rp (by omega) hl (by omega) ne.1.1.2)).mul (weight_mod sp (by omega) hm (by omega) ne.1.2)
  have e := res.mul (weight_mod tp (by omega) ho (by omega) ne.2)
  simp only [mul_assoc,← pow_add] at e
  rw [pow_add,pow_add,pow_add]
  simp only [mul_assoc,← pow_add]
  simp only [mul_assoc] at eq
  rw [eq] at e
  exact e.symm.trans (by change (3*v+2)%3 = 2%3; omega)

set_option maxHeartbeats 1500000 in
private lemma tail432 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 187064064*(q+1)*(r+1)*(s+1) < 2*94768947*q*r*s)
    (size : 94768947*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 18 ∣ x) (nx : x ≠ 12) (_ : x ≠ 14)
    (e : 187064064*weight q k*weight r l*weight s m*weight t o =
       2*(94768947*q^k*r^l*s^m*t^o)+x) : False := by
  have two := drop sub
  have one := drop two
  have hq : 76 ≤ q := by omega
  have hr : 151 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 151*q ≤ 150*(q+1) by omega) (show 151*r ≤ 150*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 226) qp rp sp qr rs st sub (by decide) (by decide)
  have count' := count (z := 2) (by decide) (by decide) hq qr rs st hk hl hm ho vol size
  obtain rfl : x = 18 := by omega
  have check := tail_mod (C := 20784896) qp rp sp tp (by omega) qr rs st hk hl hm ho (by omega)
    (B := 2*(94768947*q^k*r^l*s^m*t^o)) (by
      apply dvd_mul_of_dvd_right
      iterate 4 apply dvd_mul_of_dvd_left
      decide) e
  have sum : k+l+m+o = 4 := by
    by_contra h
    rw [show k+l+m+o = 5 by omega] at check
    exact (by decide : ¬(20784896*2^5)%3 = 2) check
  obtain ⟨rfl,rfl,rfl,rfl⟩ : k = 1 ∧ l = 1 ∧ m = 1 ∧ o = 1 := by omega
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have hs : s < 30501 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 94768947 hq) hr) low) (low.trans st.le)) size
    norm_num at h
  have small : q < 1810 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 94768947 low) (low.trans qr.le)) (low.trans (qr.trans rs).le))
      (low.trans (qr.trans (rs.trans st)).le)) size
    norm_num at h
  exact exclude qp rp sp (by omega) (by omega) (by norm_num; omega) qr rs st hr hs (by decide)
    (by decide) (by decide) (by decide) size (Or.inr rfl) e list432 rows432

private lemma order_four {q r s t k l m o F S L C : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : S*(q+1)*(r+1)*(s+1) < 2*F*q*r*s) (size : F*q^k*r^l*s^m*t^o < 10^21)
    (lo : 45 ≤ q) (lp : 0 < L) (sl : L*(2*F) ≤ (L+3)*S) (limit : 10^21 ≤ F*L^4*45^1)
    (fb : 27 ∣ F) (eq : S = 9*C) (bad : (C*2^4)%3 ≠ 2)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 18 ∣ x) (_ : x ≠ 12) (_ : x ≠ 14)
    (e : S*weight q k*weight r l*weight s m*weight t o = 2*(F*q^k*r^l*s^m*t^o)+x) : False := by
  have vol := volume (L := L) qp rp sp qr rs st sub lp sl
  have cnt := count (by decide) limit lo qr rs st hk hl hm ho vol size
  obtain rfl : x = 18 := by omega
  rw [eq] at e
  have check := tail_mod (C := C) qp rp sp tp (by omega) qr rs st hk hl hm ho (by omega)
    (B := 2*(F*q^k*r^l*s^m*t^o)) (by
      apply dvd_mul_of_dvd_right
      iterate 4 apply dvd_mul_of_dvd_left
      exact fb) e
  rw [show k+l+m+o = 4 by omega] at check
  exact bad check

set_option maxHeartbeats 1500000 in
private lemma tail434 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 31628137728*(q+1)*(r+1)*(s+1) < 2*16015952043*q*r*s)
    (size : 16015952043*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 6 ∣ x) (nx : x ≠ 12) (_ : x ≠ 14)
    (e : 31628137728*weight q k*weight r l*weight s m*weight t o =
       2*(16015952043*q^k*r^l*s^m*t^o)+x) : False := by
  have two := drop sub
  have one := drop two
  have hq : 79 ≤ q := by omega
  have hr : 157 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 157*q ≤ 156*(q+1) by omega) (show 157*r ≤ 156*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 234) qp rp sp qr rs st sub (by decide) (by decide)
  have count' := count (z := 1) (by decide) (by decide) hq qr rs st hk hl hm ho vol size
  obtain ⟨rfl,rfl,rfl,rfl⟩ : k = 1 ∧ l = 1 ∧ m = 1 ∧ o = 1 := by omega
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have hs : s < 2251 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 16015952043 hq) hr) low) (low.trans st.le)) size
    norm_num at h
  have small : q < 500 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 16015952043 low) (low.trans qr.le)) (low.trans (qr.trans rs).le))
      (low.trans (qr.trans (rs.trans st)).le)) size
    norm_num at h
  exact exclude qp rp sp (by omega) (by omega) (by norm_num; omega) qr rs st hr hs (by decide)
    (by decide) (by decide) (by decide) size (by omega) e list434 rows434

set_option maxHeartbeats 3000000 in
private lemma finish {f i j u q r s t k l m o : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 45 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :
      81*7^g*13^v*23^w*43^z*q*r*s*t ∣ 81*7^f*13^i*23^j*43^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 23 hw))
        (Nat.pow_dvd_pow 43 hz)) (one hk)) (one hl)) (one hm)) (one ho)
  have h1 : 1 ≤ u := hu
  have ql : 43 < q := by omega
  have rl : q < r := by omega
  have sl : r < s := by omega
  have tl : s < t := by omega
  have sub {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    prefix3 (by decide) qp rp sp (by decide) ql rl sl tl pos prim (dv hg hv hw hz)
  have fits {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw hz)) size
  have hf' : f = 1 := by
    by_contra! h
    exact excessVolume (S := 101965248) (F := 51029433) (L := 3267) qp rp sp rl sl tl
      (sub (by omega : 2 ≤ f) hi hj h1) (fits (by omega : 2 ≤ f) hi hj h1) (by decide) (by decide) (by decide)
  subst f
  by_cases h : i = 1 ∨ i = 3 ∨ i = 5
  · refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho rfl (K := 14)
      (by decide) (Or.inl (by decide)) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc,← mul_assoc]
      iterate 3 apply dvd_mul_of_dvd_left
      decide
    · iterate 2 apply dvd_mul_of_dvd_left
      rcases h with rfl|rfl|rfl <;> decide
    · intro x hx xb dv n r
      omega
  by_cases hi6 : 6 ≤ i
  · exact excessVolume (S := 5345169586944) (F := 2706695895267) (L := 235) qp rp sp rl sl tl
      (sub hf (by omega : 6 ≤ i) hj h1) (fits hf (by omega : 6 ≤ i) hj h1) (by decide) (by decide) (by decide)
  by_cases hi' : i = 4
  · by_cases z : 2 ≤ j
    · exact excessVolume (S := 728765006816) (F := 368366896989) (L := 274) qp rp sp rl sl tl
        (sub hf (by omega : 4 ≤ i) (by omega : 2 ≤ j) h1) (fits hf (by omega : 4 ≤ i) (by omega : 2 ≤ j) h1) (by decide) (by decide) (by decide)
    by_cases w : 2 ≤ u
    · exact excessVolume (S := 1360728743616) (F := 688685937849) (L := 245) qp rp sp rl sl tl
        (sub hf (by omega : 4 ≤ i) hj (by omega : 2 ≤ u)) (fits hf (by omega : 4 ≤ i) hj (by omega : 2 ≤ u)) (by decide) (by decide) (by decide)
    have hj' : j = 1 := by omega
    have hu' : u = 1 := by omega
    subst i j u
    have defq : 31628137728*(q+1) < 2*16015952043*q := drop (drop (sub hf (le_refl 4) hj h1))
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 6)
      rfl (by decide) (Or.inr (by omega)) (by decide) (by decide) ?_ size hw prim
    exact tail434 qp rp sp tp rl sl tl hk hl hm ho (sub hf (le_refl 4) hj h1) size
  have hi2 : i = 2 := by omega
  subst i
  by_cases h4 : 4 ≤ u
  · exact excessVolume (S := 14880950542656) (F := 7534794669129) (L := 236) qp rp sp rl sl tl
      (sub hf (le_refl 2) hj (by omega : 4 ≤ u)) (fits hf (le_refl 2) hj (by omega : 4 ≤ u)) (by decide) (by decide) (by decide)
  by_cases h3 : u = 3
  · by_cases h2 : 2 ≤ j
    · exact excessVolume (S := 7973995444800) (F := 4030239009069) (L := 276) qp rp sp rl sl tl
        (sub hf (le_refl 2) (by omega : 2 ≤ j) (by omega : 3 ≤ u)) (fits hf (le_refl 2) (by omega : 2 ≤ j) (by omega : 3 ≤ u)) (by decide) (by decide) (by decide)
    have hj' : j = 1 := by omega
    subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 18)
      rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
    exact order_four (F := 175227783003) (S := 346068518400) (C := 38452057600) (L := 236)
      qp rp sp tp rl sl tl hk hl hm ho (sub hf (le_refl 2) (le_refl 1) (le_refl 3)) size hq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : u = 2
  · by_cases h3 : 3 ≤ j
    · exact excessVolume (S := 4265443290240) (F := 2155709237409) (L := 278) qp rp sp rl sl tl
        (sub hf (le_refl 2) (by omega : 3 ≤ j) (by omega : 2 ≤ u)) (fits hf (le_refl 2) (by omega : 3 ≤ j) (by omega : 2 ≤ u)) (by decide) (by decide) (by decide)
    by_cases hj' : j = 2
    · subst j u
      refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 126)
        rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
      intro x hx xb dv
      omega
    have h : j = 1 := by omega
    subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 54)
      rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  have hu' : u = 1 := by omega
  by_cases h4 : 4 ≤ j
  · exact excessVolume (S := 2280318734496) (F := 1153053778149) (L := 265) qp rp sp rl sl tl
      (sub hf (le_refl 2) (by omega : 4 ≤ j) h1) (fits hf (le_refl 2) (by omega : 4 ≤ j) h1) (by decide) (by decide) (by decide)
  by_cases h3 : j = 3
  · subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 18)
      rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
    exact order_four (F := 50132772963) (S := 99143953920) (C := 11015994880) (L := 265)
      qp rp sp tp rl sl tl hk hl hm ho (sub hf (le_refl 2) (le_refl 3) (le_refl 1)) size hq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : j = 2
  · subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 42)
      rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  have hj' : j = 1 := by omega
  subst j u
  refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 18)
    rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) ?_ size hw prim
  exact tail432 qp rp sp tp rl sl tl hk hl hm ho (sub hf (le_refl 2) (le_refl 1) (le_refl 1)) size

end Fixed43

open Fixed43 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨hq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,
    ⟨⟨v,u⟩,_,⟨_,rfl,hu,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact finish qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho
