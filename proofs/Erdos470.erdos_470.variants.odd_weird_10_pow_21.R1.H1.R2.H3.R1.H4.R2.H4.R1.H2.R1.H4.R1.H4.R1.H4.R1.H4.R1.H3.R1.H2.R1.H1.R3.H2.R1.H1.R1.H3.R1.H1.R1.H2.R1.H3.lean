import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! A four-variable harmonic mean estimate on the last deficient divisor
    bounds the product of the five primes. For a small unrepresented
    excess this forces 13²·23 and 7³ or 7⁴, and first powers of all five
    primes. Reduction modulo 27 excludes 7³, and for 7⁴ the last prime is
    at most 317. -/
namespace Five53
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
    (room : 14 ≤ K ∨ 111 ≤ q)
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
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 111 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 111 ≤ s).trans (Nat.le_self_pow hm.ne' _))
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

private lemma product_bound {p q r s B S L : ℕ}
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) (pos : 0 < p*q*r*s) :
    L^4 ≤ p*q*r*s := by
  let A := p*q*r+p*q*s+p*r*s+q*r*s
  let U := p*q*r*s
  have h : S*A < (2*B-S)*U := by
    have h₁ : S*(U+A) ≤ S*(p+1)*(q+1)*(r+1)*(s+1) := by
      rw [show S*(p+1)*(q+1)*(r+1)*(s+1) =
        S*((U+A)+(p*q+p*r+p*s+q*r+q*s+r*s+p+q+r+s+1)) by unfold U A; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have h₂ := h₁.trans_lt hd
    rw [mul_add] at h₂
    rw [Nat.sub_mul]
    have hu : 2*B*U = 2*B*p*q*r*s := by simp only [U,mul_assoc]
    omega
  have ha : 4^4*U^3 ≤ A^4 := by
    simpa only [pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm,U,A]
      using amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s)
  have vd : 0 < 2*B-S := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos vd 4) (pow_pos pos 3))
  calc
    _ = ((2*B-S)*L)^4 * U^3 := by unfold U; ring
    _ ≤ (4*S)^4 * U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coef _)
    _ = S^4 * (4^4*U^3) := by ring
    _ ≤ S^4 * A^4 := Nat.mul_le_mul_left _ ha
    _ = (S*A)^4 := by ring
    _ ≤ ((2*B-S)*U)^4 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold U; ring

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

private lemma smallDigit (t : ℕ) : ∃ d ≤ 31, d%7 = t%7 ∧ Rep 81 d := by
  let ds : List ℕ := [1,3,9]
  have cert : ∀ i : Fin 7, ∃ v : Fin 32, v.val%7 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 81 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

set_option maxHeartbeats 1000000 in
private lemma general {f i j u p q r s t k l m o K : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 53 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 2 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (wide : 14 ≤ K) (two : K ∣ 2*(81*7^f*13^i*23^j))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 23 j)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
      121*weight 7 f*weight 13 i*weight 23 j*weight p u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f by omega)
    have base := start hi
    have h := repeat_power base (by decide : 0 < 7) (by decide : ¬7 ∣ 81)
      (dvd_mul_of_dvd_left (by decide : 81 ∣ 567) _) (by
        have z := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
        omega) smallDigit a
    rw [ha,pow_add,pow_one,← mul_assoc,mul_right_comm (81*7)]
    exact h
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 (show 1 ≤ f by omega))) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (23^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f by omega).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 23)
  have large := Nat.mul_le_mul mid (hp.trans (Nat.le_self_pow hu.ne' p))
  have pu : p < 10000 := by
    by_contra! h
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul mid (h.trans (Nat.le_self_pow hu.ne' p)))
      ((by omega : 10000 ≤ q).trans (Nat.le_self_pow hk.ne' q)))
      ((by omega : 10000 ≤ r).trans (Nat.le_self_pow hl.ne' r)))
      ((by omega : 10000 ≤ s).trans (Nat.le_self_pow hm.ne' s)))
      ((by omega : 10000 ≤ t).trans (Nat.le_self_pow ho.ne' t))) size
    norm_num at z
  have free {p : ℕ} (pp : p.Prime) (hp : 23 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f23 := free (by decide : Nat.Prime 23) le_rfl
  have fp : ¬p ∣ 81*7^f*13^i*23^j := prime_step pp (free pp (by omega)) (by decide) (by omega)
  have next {b : ℕ} (bp : b.Prime) (hb : p < b) : ¬b ∣ 81*7^f*13^i*23^j*p^u :=
    prime_step bp (prime_step bp (free bp (by omega)) (by decide) (by omega)) pp.pos hb
  have w₁ := grow initial d₁ (by decide) f23 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) pp (by omega)
  refine regular w₂ d₃ (by omega) (by omega : 6 ≤ K) (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left two _)
    (by rw [eq]; exact dvd_mul_of_dvd_left multiple _) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho (Or.inl wide) ?_ size hw prim
  rw [eq]
  exact exclude

private lemma volume {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) : L^4 ≤ p*q*r*s ∧ L^5 ≤ p*q*r*s*t := by
  have bound := product_bound hd coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pp.pos qp.pos) rp.pos) sp.pos)
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega : p ≤ t) (by omega : q ≤ t)) (by omega : r ≤ t)) (by omega : s ≤ t)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  exact ⟨bound,by rw [pow_succ]; exact Nat.mul_le_mul bound lt⟩

private lemma forbid {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (size : B*p*q*r*s*t < 10^21)
    (coef : (2*B-S)*L ≤ 4*S) (limit : 10^21 ≤ B*L^5) : False := by
  have z := limit.trans (Nat.mul_le_mul_left B (volume pp qp rp sp pq qr rs st hd coef).2)
  exact size.not_ge (by simpa only [← mul_assoc] using z)

private lemma count {a b c d w i j k l u F L Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*L^5*Q)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dw : d < w)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : 0 < u)
    (vol : L^5 ≤ a*b*c*d*w) (bound : F*a^i*b^j*c^k*d^l*w^u < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ u = 1 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) (base (by omega : Q ≤ w) hu)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1))*(w*Q^(u-1)) =
      F*(a*b*c*d*w)*Q^((i-1)+(j-1)+(k-1)+(l-1)+(u-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  by_contra! hnot
  have hlower : 1 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(u-1) := by omega
  have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
    (Nat.pow_le_pow_right pos hlower)) h
  exact limit.not_gt (by simpa using h')

private lemma gap {p : ℕ} (pp : p.Prime) (hp : p < 318) (pr : p%3 = 1) (cop : Nat.Coprime (p+1) 2093) :
    p ≤ 193 ∨ p = 199 ∨ p = 211 ∨ p = 241 ∨ p = 271 ∨ p = 277 ∨ p = 283 ∨ p = 313 := by
  have test : ∀ v : Fin 318, v.val%3 = 1 → Nat.Coprime (v.val+1) 2093 → v.val.Prime →
      v.val ≤ 193 ∨ v.val = 199 ∨ v.val = 211 ∨ v.val = 241 ∨ v.val = 271 ∨
      v.val = 277 ∨ v.val = 283 ∨ v.val = 313 := by decide +kernel
  exact test ⟨p,hp⟩ pr cop pp

private lemma spaced {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hp : p%3 = 1) (hq : q%3 = 1) (hr : r%3 = 1) (hs : s%3 = 1) (ht : t%3 = 1)
    (sigma : 1488541032*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 2*(755947647*p*q*r*s*t)+18)
    (vol : 254^4 ≤ p*q*r*s) (size : 755947647*p*q*r*s*t < 10^21) : False := by
  have low := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 755947647 vol)
  rw [← mul_assoc,← mul_assoc,← mul_assoc] at low
  have cap : t < 318 := by omega
  let G := 1488541032*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)
  have cop {a : ℕ} (div : a+1 ∣ G) : Nat.Coprime (a+1) 2093 := by
    have dl := (Nat.gcd_dvd_left (a+1) 2093).trans div
    have dr := Nat.gcd_dvd_right (a+1) 2093
    have dh : 2093 ∣ 2*(755947647*p*q*r*s*t) := by
      apply dvd_mul_of_dvd_right
      iterate 5 apply dvd_mul_of_dvd_left
      decide
    unfold G at dl
    rw [sigma,Nat.dvd_add_right (dr.trans dh)] at dl
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd dr dl).trans (by decide : Nat.gcd 2093 18 ∣ 1))
  have tg := gap tp cap ht (cop (dvd_mul_left ..))
  have sg := gap sp (by omega) hs (cop (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  have rg := gap rp (by omega) hr (cop (by
    iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_mul_left ..))
  have qg := gap qp (by omega) hq (cop (by
    iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_mul_left ..))
  have pg := gap pp (by omega) hp (cop (by
    iterate 4 apply dvd_mul_of_dvd_left
    exact dvd_mul_left ..))
  have tl : 313 ≤ t := by
    by_contra! h
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p ≤ 211)
      (by omega : q ≤ 241)) (by omega : r ≤ 271)) (by omega : s ≤ 277)
    omega
  have ql : 271 ≤ q := by
    by_contra! h
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p ≤ 211)
      (by omega : q ≤ 241)) (by omega : r ≤ 277)) (by omega : s ≤ 283)
    omega
  have pl : 199 ≤ p := by
    by_contra! h
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p ≤ 193)
      (by omega : q ≤ 271)) (by omega : r ≤ 277)) (by omega : s ≤ 283)
    omega
  have lb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 755947647 pl) ql) (by omega : 277 ≤ r)) (by omega : 283 ≤ s)) tl
  exact size.not_ge (le_trans (by decide) lb)

private lemma exceptional {p q r s t u k l m o F S L C : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 53 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*F*p*q*r*s)
    (size : F*p^u*q^k*r^l*s^m*t^o < 10^21)
    (coef : (2*F-S)*L ≤ 4*S) (limit : 10^21 ≤ F*L^5*53)
    (fb : 27 ∣ F) (eq : S = 9*C) (cases : (C*2^5)%3 ≠ 2 ∨ F = 755947647 ∧ L = 254 ∧ S = 1488541032)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 18 ∣ x) (_ : x ≠ 12) (_ : x ≠ 14)
    (e : S*weight p u*weight q k*weight r l*weight s m*weight t o =
      2*(F*p^u*q^k*r^l*s^m*t^o)+x) : False := by
  have vol := volume pp qp rp sp pq qr rs st sub coef
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := count (by decide) limit hp (by omega) (by omega) (by omega)
    (by omega) hu hk hl hm ho vol.2 size
  obtain rfl : x = 18 := by omega
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have db : 27 ∣ 2*(F*p*q*r*s*t) := by
    apply dvd_mul_of_dvd_right
    iterate 5 apply dvd_mul_of_dvd_left
    exact fb
  obtain ⟨v,hv⟩ := db
  have orig := e
  rw [eq,hv] at e
  have ee : C*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 3*v+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    convert e using 1 <;> ring
  have ne : ¬3 ∣ C*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by omega
  simp only [Nat.prime_three.dvd_mul,not_or] at ne
  have res {a : ℕ} (ap : a.Prime) (ha : 3 < a) (n : ¬3 ∣ a+1) : a%3 = 1 := by
    have na : ¬3 ∣ a := by rw [Nat.dvd_prime ap]; omega
    omega
  have a := res pp (by omega) ne.1.1.1.1.2
  have b := res qp (by omega) ne.1.1.1.2
  have c := res rp (by omega) ne.1.1.2
  have d := res sp (by omega) ne.1.2
  have f := res tp (by omega) ne.2
  rcases cases with bad | ⟨rfl,rfl,rfl⟩
  · apply bad
    have h := congrArg (· % 3) ee
    simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,a,b,c,d,f] at h
    norm_num at h
    change (C*32)%3 = 2
    omega
  exact spaced pp qp rp sp tp pq qr rs st a b c d f orig vol.1 size

set_option maxHeartbeats 1800000 in
private lemma finish {f i j u p q r s t k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 53 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 2 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*23^w*p^1*q*r*s*t ∣ 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 23 hw))
        (Nat.pow_dvd_pow p hu)) (one hk)) (one hl)) (one hm)) (one ho)
  have sub {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      121*weight 7 g*weight 13 v*weight 23 w*(p+1)*(q+1)*(r+1)*(s+1) <
        2*(81*7^g*13^v*23^w)*p*q*r*s := by
    have z := prefix3 pp qp rp sp (by omega) (by omega) (by omega) (by omega) (by omega)
      pos prim (dv hg hv hw)
    simpa only [weight,Nat.reduceAdd,pow_one,add_comm 1,← mul_assoc,show 2*81 = 162 by decide] using z
  have fits {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*23^w*p*q*r*s*t < 10^21 := by
    simpa only [pow_one] using lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw)) size
  by_cases big : 4 ≤ i
  · exact forbid (S := 5121601848) (B := 2607248007) (L := 220) pp qp rp sp pq qr rs st
      (sub hf (by omega : 4 ≤ i) hj) (fits hf (by omega : 4 ≤ i) hj) (by decide) (by decide)
  by_cases h : i = 1 ∨ i = 3
  · refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 14)
      (by decide) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc,← mul_assoc]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      have g : 7 ∣ 7^f := by simpa using Nat.pow_dvd_pow 7 (show 1 ≤ f by omega)
      exact Nat.mul_dvd_mul (by decide : 2 ∣ 2*81) g
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rcases h with rfl|rfl <;> decide
    · intro x hx xb dv n r
      omega
  have hi2 : i = 2 := by omega
  subst i
  by_cases large : 5 ≤ f
  · exact forbid (S := 10420318656) (B := 5291633529) (L := 255) pp qp rp sp pq qr rs st
      (sub (by omega : 5 ≤ f) (le_refl 2) hj) (fits (by omega : 5 ≤ f) (le_refl 2) hj) (by decide) (by decide)
  by_cases wide : 3 ≤ j
  · exact forbid (S := 16054560720) (B := 8161149087) (L := 239) pp qp rp sp pq qr rs st
      (sub hf (le_refl 2) (by omega : 3 ≤ j)) (fits hf (le_refl 2) (by omega : 3 ≤ j)) (by decide) (by decide)
  by_cases j2 : j = 2
  · by_cases h3 : 3 ≤ f
    · exact forbid (S := 4898031600) (B := 2483827983) (L := 281) pp qp rp sp pq qr rs st
        (sub (by omega : 3 ≤ f) (le_refl 2) (by omega : 2 ≤ j)) (fits (by omega : 3 ≤ f) (le_refl 2) (by omega : 2 ≤ j)) (by decide) (by decide)
    have hf2 : f = 2 := by omega
    subst f j
    refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 63)
      (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  have hj' : j = 1 := by omega
  by_cases hf2 : f = 2
  · subst f j
    refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 54)
      (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  by_cases hf3 : f = 3
  · subst f j
    refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 18)
      (by decide) (by decide) (by decide) ?_ size hw prim
    exact exceptional (F := 107992521) (S := 212572800) (L := 249) (C := 23619200) pp qp rp sp tp
      hp pq qr rs st hu hk hl hm ho (sub (le_refl 3) (le_refl 2) hj) size
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf4 : f = 4 := by omega
  subst f j
  refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 18)
    (by decide) (by decide) (by decide) ?_ size hw prim
  exact exceptional (F := 755947647) (S := 1488541032) (L := 254) (C := 165393448) pp qp rp sp tp
    hp pq qr rs st hu hk hl hm ho (sub (le_refl 4) (le_refl 2) hj) size
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Five53

open Five53 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨p,u⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h₄
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hu,pq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact finish pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho
