import OMAReductions.R_oeis_a354255_R1

/-!
Sloane's Two-Up sequence (OEIS A090252, A354255). Every prime p occurs by
index p. A power of two that occurs is at most its index, since all smaller
powers occurred first and even positions more than double. Thus an even
term at n makes an unused power in (n,2n] available at 2n+1.

If the latter selection w is odd, it must be composite. For each odd divisor
d of w, every smaller positive even number 2^i*d (i >= 1) has occurred by
n: it was admissible at 2n+1. There are at most floor(log_2 n) even terms
through n, and columns with different odd parts are disjoint. Counting the
columns for 1,p if w=p^2 gives p^3 < 4n. For a distinct factorization
w=p*u with p its least prime factor, the columns for 1,p,u give w^2 < 8n.
The doubles of both factors must already be present.

Unless w shares a prime with b(n), it was available one step earlier and
b(2n-1), b(2n) are successively smaller composite candidates. H1 and H2
ask for a smaller eligible even witness only for the prime squares and
remaining composites satisfying these restrictions. Both are necessary.
-/

namespace OMA.R_oeis_a354255_R1_H2_R1
open OMA.S_oeis_a354255 OMA.R_oeis_a354255_R1

lemma entry_le_sum {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact (ih h).trans (by simp)

lemma valid_next {L : List ℕ} (allpos : ∀ x ∈ L, 0 < x) :
    0 < next L ∧ next L ∉ L ∧
    ∀ x ∈ L.drop (L.length-(L.length+1)/2), (next L).Coprime x := by
  obtain ⟨q,hbig,hq⟩ := Nat.exists_infinite_primes (L.sum+2)
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ x ∈ L.drop (L.length-(L.length+1)/2), m.Coprime x})
  refine ⟨q,hq.pos,fun h => ?_,fun x hx => ?_⟩
  · have := entry_le_sum h
    omega
  · apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hm := List.mem_of_mem_drop hx
    have := (Nat.le_of_dvd (allpos _ hm) hd).trans (entry_le_sum hm)
    omega

lemma history_pos (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rw [terms,List.mem_append,List.mem_singleton] at hx
    rcases hx with h|rfl
    · exact ih _ h
    · exact (valid_next ih).1

lemma hist_len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

lemma hist_stable {u v i : ℕ} (huv : u ≤ v) (hi : i < u) :
    (terms v).getD i 0 = (terms u).getD i 0 := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [terms,List.getD_append,ih]
    rw [hist_len]
    omega

lemma value_at {n i : ℕ} (hi : i < n) : (terms n).getD i 0 = b (i+1) :=
  hist_stable (show i+1 ≤ n by omega) (show i < i+1 by omega)

lemma hist_iff {n x : ℕ} : x ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ b i=x := by
  constructor
  · intro hx
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
    have hj' : j < n := by rwa [hist_len] at hj
    exact ⟨j+1,by omega,by omega,(value_at hj').symm.trans ((List.getD_eq_getElem _ 0 hj).trans he)⟩
  · rintro ⟨i,hi,hb,he⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj : j < n := by omega
    have hl : j < (terms n).length := by rwa [hist_len]
    rw [← he,← value_at hj,List.getD_eq_getElem _ 0 hl]
    exact List.getElem_mem _

lemma next_term (n : ℕ) : next (terms n) = b (n+1) := by
  have h := value_at (n:=n+1) (i:=n) (by omega)
  rw [terms,List.getD_append_right,hist_len,Nat.sub_self] at h
  · exact h
  · rw [hist_len]

lemma in_window {n x : ℕ} :
    x ∈ (terms n).drop (n-(n+1)/2) ↔
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ n+1 ≤ 2*i ∧ b i=x := by
  let k := n-(n+1)/2
  change x ∈ (terms n).drop k ↔ _
  constructor
  · intro hx
    obtain ⟨t,ht,he⟩ := List.mem_iff_getElem.mp hx
    have ht' := ht
    rw [List.length_drop,hist_len] at ht'
    have hk : k ≤ n := Nat.sub_le _ _
    have hj : k+t < n := by omega
    have hl : k+t < (terms n).length := by rwa [hist_len]
    rw [List.getElem_drop] at he
    refine ⟨k+t+1,by omega,by omega,by dsimp [k] at *; omega,?_⟩
    exact (value_at hj).symm.trans ((List.getD_eq_getElem _ 0 hl).trans he)
  · rintro ⟨i,hi,hj,hw,he⟩
    have hk : k < i := by dsimp [k]; omega
    have ht : i-1-k < ((terms n).drop k).length := by rw [List.length_drop,hist_len]; omega
    refine List.mem_iff_getElem.mpr ⟨i-1-k,ht,?_⟩
    rw [List.getElem_drop]
    have hn : k+(i-1-k) < n := by omega
    have hl : k+(i-1-k) < (terms n).length := by rwa [hist_len]
    rw [← List.getD_eq_getElem _ 0 hl,value_at hn,show k+(i-1-k)+1=i by omega,he]

lemma selected (n : ℕ) :
    0 < b (n+1) ∧ b (n+1) ∉ terms n ∧
      ∀ i, 1 ≤ i → i ≤ n → n+1 ≤ 2*i → (b (n+1)).Coprime (b i) := by
  have h := valid_next (history_pos n)
  rw [next_term,hist_len] at h
  exact ⟨h.1,h.2.1,fun i hi hj hw => h.2.2 _ (in_window.mpr ⟨i,hi,hj,hw,rfl⟩)⟩

lemma eligible {n x : ℕ} (hx : 0 < x) (unused : x ∉ terms n)
    (cop : ∀ i, 1 ≤ i → i ≤ n → n+1 ≤ 2*i → x.Coprime (b i)) : b (n+1) ≤ x := by
  rw [← next_term]
  apply Nat.sInf_le
  refine ⟨hx,unused,fun y hy => ?_⟩
  rw [hist_len] at hy
  obtain ⟨i,hi,hj,hw,rfl⟩ := in_window.mp hy
  exact cop i hi hj hw

lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < b i :=
  history_pos i _ (hist_iff.mpr ⟨i,hi,le_rfl,rfl⟩)

lemma distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : b i ≠ b j := by
  intro he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (selected k).2.1 (hist_iff.mpr ⟨i,hi,by omega,he⟩)

lemma coprime_window {i j : ℕ} (hi : 1 ≤ i) (hlt : i < j) (hle : j ≤ 2*i) :
    (b j).Coprime (b i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (selected k).2.2 i hi (by omega) hle

lemma even_spacing {i j : ℕ} (hi : 1 ≤ i) (hlt : i < j) (ei : Even (b i)) (ej : Even (b j)) :
    2*i < j := by
  by_contra! h
  have hcop := coprime_window hi hlt h
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp ej) (even_iff_two_dvd.mp ei)
  rw [hcop.gcd_eq_one] at hd
  exact (by decide : ¬(2:ℕ) ∣ 1) hd

lemma hist_mono {j n x : ℕ} (hn : j ≤ n) (hx : x ∈ terms j) : x ∈ terms n := by
  obtain ⟨i,hi,hj,he⟩ := hist_iff.mp hx
  exact hist_iff.mpr ⟨i,hi,hj.trans hn,he⟩

lemma proper_divisor_used {n d : ℕ} (hd : 0 < d) (dvd : d ∣ b (n+1))
    (small : d < b (n+1)) : d ∈ terms n := by
  by_contra h
  have hb := eligible hd h (fun i hi hj hw => Nat.Coprime.coprime_dvd_left dvd ((selected n).2.2 i hi hj hw))
  omega

lemma terms_below_missing_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∉ terms n → ∀ v ∈ terms n, v < p := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro miss v hv
    have hprev : p ∉ terms n := fun h => miss (hist_mono (by omega) h)
    rw [terms,List.mem_append,List.mem_singleton,next_term] at hv
    rcases hv with h|rfl
    · exact ih hprev _ h
    · have hb := eligible (n:=n) hp.pos hprev (fun i hi hj _ => hp.coprime_iff_not_dvd.mpr (fun hd => by
        have hle := Nat.le_of_dvd (positive hi) hd
        exact (ih hprev _ (hist_iff.mpr ⟨i,hi,hj,rfl⟩)).not_ge hle))
      have hn : b (n+1) ≠ p := fun h => miss (hist_iff.mpr ⟨n+1,by omega,le_rfl,h⟩)
      omega

lemma prime_by_index {p : ℕ} (hp : p.Prime) : p ∈ terms p := by
  by_contra missing
  let f : Fin p → Fin (p-1) := fun i => ⟨b (i.val+1)-1,by
    have hlt := terms_below_missing_prime hp p missing _ (hist_iff.mpr ⟨i.val+1,by omega,by omega,rfl⟩)
    have hp' := (selected i.val).1
    omega⟩
  have hin : Function.Injective f := by
    intro i j he
    have h := congrArg Fin.val he
    change b (i.val+1)-1 = b (j.val+1)-1 at h
    have hi := (selected i.val).1
    have hj := (selected j.val).1
    have eq : b (i.val+1)=b (j.val+1) := by omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (distinct (by omega) (by omega) eq).elim
    · exact hl
    · exact (distinct (by omega) (by omega) eq.symm).elim
  have hb := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_fin] at hb
  have := hp.two_le
  omega

lemma prime_position {i : ℕ} (_hi : 1 ≤ i) (hp : (b i).Prime) : i ≤ b i := by
  obtain ⟨j,hj,hb,he⟩ := hist_iff.mp (prime_by_index hp)
  by_contra! h
  exact distinct hj (by omega) he

lemma even_before {n j : ℕ} (hn : 1 ≤ n) (h : Even (b n)) (hj : j ≤ 2*n) (ev : Even (b j)) : j ≤ n := by
  by_contra! hl
  exact (even_spacing hn hl h ev).not_ge hj

lemma power_position (e i : ℕ) (hi : 1 ≤ i) (he : b i = 2^e) : 2^e ≤ i := by
  induction e generalizing i with
  | zero => simpa using hi
  | succ e ih =>
    by_cases hzero : e=0
    · subst e
      have hn : i ≠ 1 := by
        rintro rfl
        rw [b_one] at he
        norm_num at he
      norm_num
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hsmall : (2:ℕ)^e < 2^(e+1) := by
      rw [pow_succ]
      have := Nat.pow_pos (by decide : 0 < 2) (n:=e)
      omega
    have hd : 2^e ∣ b (j+1) := he ▸ (pow_dvd_pow 2 (by omega : e ≤ e+1))
    have hold := proper_divisor_used (Nat.pow_pos (by decide : 0 < 2)) hd (he ▸ hsmall)
    obtain ⟨t,ht,hj,hte⟩ := hist_iff.mp hold
    have hi' := ih t ht hte
    have even_old : Even (b t) := by rw [hte]; exact Even.pow_of_ne_zero even_two hzero
    have even_new : Even (b (j+1)) := by rw [he,pow_succ]; exact even_two.mul_left _
    have hs := even_spacing ht (show t < j+1 by omega) even_old even_new
    rw [pow_succ]
    omega

lemma window_odd {n i : ℕ} (hn : 1 ≤ n) (he : Even (b n)) (hi : n < i) (hj : i ≤ 2*n) :
    (2:ℕ).Coprime (b i) := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
  hi.not_ge (even_before hn he hj (even_iff_two_dvd.mpr hd))

lemma even_history {n v : ℕ} (hn : 1 ≤ n) (he : Even (b n)) (hv : Even v)
    (hh : v ∈ terms (2*n)) : v ∈ terms n := by
  obtain ⟨i,hi,hj,heq⟩ := hist_iff.mp hh
  exact hist_iff.mpr ⟨i,hi,even_before hn he hj (heq ▸ hv),heq⟩

lemma dyadic_bound {n : ℕ} (hn : 1 ≤ n) (he : Even (b n)) : b (2*n+1) ≤ 2*n := by
  let e := Nat.log 2 n+1
  have hbig : n < 2^e := Nat.lt_pow_succ_log_self (by decide) n
  have hupper : 2^e ≤ 2*n := by
    dsimp [e]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have heven : Even (2^e) := by dsimp [e]; rw [pow_succ]; exact even_two.mul_left _
  have hnew : 2^e ∉ terms (2*n) := by
    intro used
    obtain ⟨i,hi,hidx,heq⟩ := hist_iff.mp (even_history hn he heven used)
    exact hbig.not_ge ((power_position e i hi heq).trans hidx)
  exact (eligible (Nat.pow_pos (by decide : 0 < 2)) hnew (fun i _ hj hw =>
    (window_odd hn he (by omega) hj).pow_left e)).trans hupper

lemma fewer_evens (n : ℕ) :
    ((terms n).toFinset.filter (Even ·)).card ≤ Nat.log 2 n := by
  classical
  let T := (Finset.Icc 1 n).filter fun j => Even (b j)
  have inc {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (hl : i < j) :
      Nat.log 2 i < Nat.log 2 j := by
    obtain ⟨hi',ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,ej⟩ := Finset.mem_filter.mp hj
    have hip := (Finset.mem_Icc.mp hi').1
    have hs := even_spacing hip hl ei ej
    have hlog := Nat.log_mono_right (b:=2) (show i*2 ≤ j by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at hlog
    omega
  have hidx : T.card ≤ (Finset.Icc 1 (Nat.log 2 n)).card := by
    apply Finset.card_le_card_of_injOn (Nat.log 2)
    · intro i hi
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp (show i ∈ T from hi)
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
      have hne : i ≠ 1 := by rintro rfl; rw [b_one] at he; exact (by decide : ¬Even (1:ℕ)) he
      exact Finset.mem_Icc.mpr ⟨(Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp; omega),
        Nat.log_mono_right hu⟩
    · intro i hi j hj he
      rcases lt_trichotomy i j with h|h|h
      · exact ((inc hi hj h).ne he).elim
      · exact h
      · exact ((inc hj hi h).ne he.symm).elim
  have hs : (terms n).toFinset.filter (Even ·) ⊆ T.image b := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,hb,hv⟩ := hist_iff.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hb⟩,hv ▸ he⟩,hv⟩
  have h := ((Finset.card_le_card hs).trans Finset.card_image_le).trans hidx
  simpa using h

lemma used_even_multiple {n w q i : ℕ} (hn : 1 ≤ n) (hen : Even (b n))
    (he : b (2*n+1)=w) (hq : q ∣ w) (hqpos : 0 < q) (hi : 1 ≤ i)
    (hl : 2^i*q < w) : 2^i*q ∈ terms n := by
  have hev : Even (2^i*q) := (Even.pow_of_ne_zero even_two (by omega : i ≠ 0)).mul_right _
  apply even_history hn hen hev
  by_contra hnew
  have hub := eligible (n:=2*n) (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hqpos) hnew (fun j hj hh hw => by
    have hc : w.Coprime (b j) := he ▸ (selected (2*n)).2.2 j hj hh hw
    exact ((window_odd hn hen (by omega) hh).pow_left i).mul_left (Nat.Coprime.coprime_dvd_left hq hc))
  omega

lemma odd_parts_equal {i j d f : ℕ} (hd : Odd d) (hf : Odd f)
    (he : 2^i*d = 2^j*f) : d=f := by
  have aux {a b c t : ℕ} (hab : a ≤ b) (hc : Odd c) (hx : 2^a*c=2^b*t) : c=t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add,Nat.mul_assoc] at hx
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hx
    cases k with
    | zero => simpa using eq
    | succ k =>
      have hev : Even (2^(k+1)*t) := (Even.pow_of_ne_zero (even_two : Even (2:ℕ)) (by omega : k+1 ≠ 0)).mul_right _
      exact ((Nat.not_even_iff_odd.mpr hc) (eq ▸ hev)).elim
  rcases le_total i j with h|h
  · exact aux h hd he
  · exact (aux h hf he.symm).symm

lemma columns_disjoint {d f : ℕ} (s t : ℕ) (hd : Odd d) (hf : Odd f) (hne : d ≠ f) :
    Disjoint ((Finset.Icc 1 s).image (fun i => 2^i*d)) ((Finset.Icc 1 t).image (fun i => 2^i*f)) := by
  apply Finset.disjoint_left.mpr
  intro v hs ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp ht
  exact hne (odd_parts_equal hd hf he.symm)

lemma column_card (d t : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 t).image (fun i => 2^i*d)).card = t := by
  have inj : Function.Injective (fun i : ℕ => 2^i*d) := fun _ _ h =>
    Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_right hd h)
  rw [Finset.card_image_of_injective _ inj]
  simp

lemma column_used {n w d u : ℕ} (hn : 1 ≤ n) (hen : Even (b n))
    (he : b (2*n+1)=w) (ho : Odd w) (hd : 0 < d) (hu : 0 < u) (hw : w=d*u) :
    (Finset.Icc 1 (Nat.log 2 u)).image (fun i => 2^i*d) ⊆ (terms n).toFinset.filter (Even ·) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,hb⟩ := Finset.mem_Icc.mp hi
  have hle := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hu.ne').mp hb
  have ev : Even (2^i*d) := (Even.pow_of_ne_zero (even_two : Even (2:ℕ)) (by omega : i ≠ 0)).mul_right _
  have le : 2^i*d ≤ w := by simpa [hw,Nat.mul_comm] using Nat.mul_le_mul_right d hle
  have lt : 2^i*d < w := by
    by_contra! hh
    exact (Nat.not_even_iff_odd.mpr ho) (show Even w by rwa [show w=2^i*d by omega])
  have used := used_even_multiple hn hen he (show d ∣ w from ⟨u,hw⟩) hd hi lt
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr used,ev⟩

lemma square_bound {n w p : ℕ} (hn : 1 ≤ n) (hen : Even (b n)) (he : b (2*n+1)=w)
    (ho : Odd w) (hp : Odd p) (hp' : 1 < p) (hw : w=p*p) : p^3 < 4*n := by
  let a := Nat.log 2 w
  let t := Nat.log 2 p
  let A := (Finset.Icc 1 a).image fun i => (2:ℕ)^i*1
  let B := (Finset.Icc 1 t).image fun i => 2^i*p
  have pos := he ▸ (selected (2*n)).1
  have sA : A ⊆ (terms n).toFinset.filter (Even ·) := column_used hn hen he ho (by decide) pos (by simp)
  have sB : B ⊆ (terms n).toFinset.filter (Even ·) := column_used hn hen he ho (by omega) (by omega) hw
  have dis : Disjoint A B := columns_disjoint a t odd_one hp (by omega)
  have hc := (Finset.card_le_card (Finset.union_subset sA sB)).trans (fewer_evens n)
  rw [Finset.card_union_of_disjoint dis,column_card 1 a (by decide),column_card p t (by omega)] at hc
  have hpow := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mp hc
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
  have hl' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  change w < 2^(a+1) at hl
  change p < 2^(t+1) at hl'
  rw [pow_add] at hpow
  have h := Nat.mul_lt_mul_of_pos_right hl (by omega : 0 < p)
  have h' := Nat.mul_lt_mul_of_pos_left hl' (Nat.pow_pos (by decide : 0 < 2) (n:=a+1))
  simp only [pow_succ] at h h'
  rw [hw] at h
  nlinarith only [h,h',hpow]

lemma nonsquare_bound {n w p u : ℕ} (hn : 1 ≤ n) (hen : Even (b n)) (he : b (2*n+1)=w)
    (ho : Odd w) (hp : Odd p) (hu : Odd u) (hp' : 1 < p) (hlt : p < u) (hw : w=p*u) :
    w^2 < 8*n := by
  let a := Nat.log 2 w
  let t := Nat.log 2 u
  let s := Nat.log 2 p
  let A := (Finset.Icc 1 a).image fun i => (2:ℕ)^i*1
  let B := (Finset.Icc 1 t).image fun i => 2^i*p
  let C := (Finset.Icc 1 s).image fun i => 2^i*u
  have pos := he ▸ (selected (2*n)).1
  have sA : A ⊆ (terms n).toFinset.filter (Even ·) := column_used hn hen he ho (by decide) pos (by simp)
  have sB : B ⊆ (terms n).toFinset.filter (Even ·) := column_used hn hen he ho (by omega) (by omega) hw
  have sC : C ⊆ (terms n).toFinset.filter (Even ·) := column_used hn hen he ho (by omega) (by omega) (by simpa [Nat.mul_comm] using hw)
  have dAB : Disjoint A B := columns_disjoint a t odd_one hp (by omega)
  have dAC : Disjoint A C := columns_disjoint a s odd_one hu (by omega)
  have dBC : Disjoint B C := columns_disjoint t s hp hu (by omega)
  have dABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨dAC,dBC⟩
  have hc := (Finset.card_le_card (Finset.union_subset (Finset.union_subset sA sB) sC)).trans (fewer_evens n)
  rw [Finset.card_union_of_disjoint dABC,Finset.card_union_of_disjoint dAB,
    column_card 1 a (by decide),column_card p t (by omega),column_card u s (by omega)] at hc
  have hpow := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mp hc
  have h1 : w < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) w
  have h2 : u < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) u
  have h3 : p < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide) p
  have h12 : w*u < 2^(a+1)*2^(t+1) := Nat.mul_lt_mul_of_lt_of_le h1 h2.le (by positivity)
  have h123 : (w*u)*p < (2^(a+1)*2^(t+1))*2^(s+1) := Nat.mul_lt_mul_of_lt_of_le h12 h3.le (by positivity)
  simp only [pow_add] at hpow
  simp only [pow_succ] at h123
  have heq : w^2=w*u*p := by rw [hw]; ring
  rw [heq]
  nlinarith only [h123,hpow]

lemma unused_at {i : ℕ} (hi : 1 ≤ i) : b i ∉ terms (i-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simpa using (selected k).2.1

lemma eligible_at {i v : ℕ} (hi : 1 ≤ i) (hv : 0 < v) (unused : v ∉ terms (i-1))
    (cop : ∀ j, 1 ≤ j → j < i → i ≤ 2*j → v.Coprime (b j)) : b i ≤ v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact eligible hv (by simpa using unused) (fun j hj hk h => cop j hj (by omega) h)

lemma pair_increasing {n : ℕ} (hn : 1 ≤ n) : b (2*n-1) < b (2*n) := by
  have hab : 2*n-1 < 2*n := by omega
  have hp : 1 ≤ 2*n := by omega
  have hle := eligible_at (i:=2*n-1) (v:=b (2*n)) (by omega) (positive hp)
    (fun h => unused_at hp (hist_mono (by omega) h))
    (fun j hj hl hw => coprime_window hj (by omega) (by omega))
  exact lt_of_le_of_ne hle (distinct (by omega) hab)

lemma shared_or_pair {n w : ℕ} (hn : 1 ≤ n) (hen : Even (b n)) (he : b (2*n+1)=w) :
    ¬ w.Coprime (b n) ∨
      (¬ (b (2*n-1)).Prime ∧ ¬ (b (2*n)).Prime ∧ b (2*n-1) < b (2*n) ∧ b (2*n) < w) := by
  by_cases hc : w.Coprime (b n)
  · right
    have old : w ∉ terms (2*n) := he ▸ (selected (2*n)).2.1
    have hp := he ▸ (selected (2*n)).1
    have hle := eligible_at (i:=2*n) (v:=w) (by omega) hp (fun h => old (hist_mono (by omega) h)) (fun i hi hl hw => by
      by_cases hn' : i=n
      · simpa [hn'] using hc
      · exact he ▸ (selected (2*n)).2.2 i hi (by omega) (by omega))
    have hne : b (2*n) ≠ w := he ▸ distinct (i:=2*n) (j:=2*n+1) (by omega) (by omega)
    have hl := lt_of_le_of_ne hle hne
    have hb := he ▸ dyadic_bound hn hen
    have hprev := pair_increasing hn
    exact ⟨fun h => (by have := prime_position (i:=2*n-1) (by omega) h; omega),
      fun h => (by have := prime_position (i:=2*n) (by omega) h; omega),hprev,hl⟩
  · exact Or.inl hc

/-- Square of an odd prime. Its doubled prime has been selected by n,
and only primes with p^3 < 4n require a test. -/
def H1 : Prop := ∀ n p : ℕ, 1 ≤ n → Even (b n) → p.Prime → Odd p →
  p^3 < 4*n → 2*p ∈ terms n →
  let w := p*p
  let free := fun v : ℕ => 0 < v ∧ v ∉ terms (2*n) ∧ ∀ i, n < i → i ≤ 2*n → v.Coprime (b i)
  free w →
  (¬ w.Coprime (b n) ∨
    (¬ (b (2*n-1)).Prime ∧ ¬ (b (2*n)).Prime ∧ b (2*n-1) < b (2*n) ∧ b (2*n) < w)) →
  ∃ v, Even v ∧ v < w ∧ free v

/-- Every other odd composite has two unequal factors p,u with p its least
prime factor. Their doubles are already used, and (p*u)^2 < 8n. -/
def H2 : Prop := ∀ n p u : ℕ, 1 ≤ n → Even (b n) → p.Prime → Odd p → Odd u →
  p < u → p=(p*u).minFac → (p*u)^2 < 8*n → 2*p ∈ terms n → 2*u ∈ terms n →
  let w := p*u
  let free := fun v : ℕ => 0 < v ∧ v ∉ terms (2*n) ∧ ∀ i, n < i → i ≤ 2*n → v.Coprime (b i)
  free w →
  (¬ w.Coprime (b n) ∨
    (¬ (b (2*n-1)).Prime ∧ ¬ (b (2*n)).Prime ∧ b (2*n-1) < b (2*n) ∧ b (2*n) < w)) →
  ∃ v, Even v ∧ v < w ∧ free v

lemma necessary (h : OMA.R_oeis_a354255_R1.H2) : H1 ∧ H2 := by
  have witness {n w : ℕ} (hn : 1 ≤ n) (hen : Even (b n)) (ho : Odd w) (hw : 0 < w)
      (unused : w ∉ terms (2*n)) (cop : ∀ i, n < i → i ≤ 2*n → w.Coprime (b i)) :
      ∃ v, Even v ∧ v < w ∧ 0 < v ∧ v ∉ terms (2*n) ∧ ∀ i, n < i → i ≤ 2*n → v.Coprime (b i) := by
    have ev := h n hn hen
    have le := eligible hw unused (fun i _ hi hf => cop i (by omega) hi)
    have ne : b (2*n+1) ≠ w := fun he => (Nat.not_even_iff_odd.mpr ho) (he ▸ ev)
    exact ⟨_,ev,lt_of_le_of_ne le ne,(selected (2*n)).1,(selected (2*n)).2.1,
      fun i hi hb => (selected (2*n)).2.2 i (by omega) hb (by omega)⟩
  constructor
  · intro n p hn he _ hp _ _
    dsimp only
    intro hfree _
    exact witness hn he (hp.mul hp) hfree.1 hfree.2.1 hfree.2.2
  · intro n p u hn he _ hp hu _ _ _ _ _
    dsimp only
    intro hfree _
    exact witness hn he (hp.mul hu) hfree.1 hfree.2.1 hfree.2.2

theorem main : H1 → H2 → OMA.R_oeis_a354255_R1.H2 := by
  intro hs hm n hn hen
  by_contra hbad
  let w := b (2*n+1)
  have ho : Odd w := Nat.not_even_iff_odd.mp hbad
  have hpos : 0 < w := (selected (2*n)).1
  have h1 : 1 < w := by
    have hne := distinct (i:=1) (j:=2*n+1) (by decide) (by omega)
    rw [b_one] at hne
    change 1 ≠ w at hne
    omega
  have nonprime : ¬ w.Prime := by
    intro h
    have hle := dyadic_bound hn hen
    have hp := prime_position (i:=2*n+1) (by omega) h
    omega
  let p := w.minFac
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ w := Nat.minFac_dvd w
  obtain ⟨u,hwu⟩ := hd
  have hd : p ∣ w := ⟨u,hwu⟩
  have oddof {d : ℕ} (h : d ∣ w) : Odd d := Nat.not_even_iff_odd.mp (fun ev =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ev).trans h)))
  have hp := oddof hd
  have hu := oddof (show u ∣ w from hwu ▸ dvd_mul_left u p)
  have hp2 : 2 < p := by
    obtain ⟨k,hk⟩ := hp
    have ht := hprime.two_le
    omega
  have hsq : p*p ≤ w := by simpa [pow_two] using Nat.minFac_sq_le_self hpos nonprime
  have hle : p ≤ u := Nat.le_of_mul_le_mul_left (hwu ▸ hsq) hprime.pos
  have hpused : 2*p ∈ terms n := by
    have hl : 2*p < w := by rw [hwu,Nat.mul_comm p u]; exact Nat.mul_lt_mul_of_pos_right (by omega) hprime.pos
    simpa using used_even_multiple hn hen (w:=w) rfl hd hprime.pos (i:=1) (by decide) (by simpa using hl)
  let free := fun v : ℕ => 0 < v ∧ v ∉ terms (2*n) ∧ ∀ i, n < i → i ≤ 2*n → v.Coprime (b i)
  have hfree : free w := ⟨hpos,(selected (2*n)).2.1,fun i hi hb => (selected (2*n)).2.2 i (by omega) hb (by omega)⟩
  have alt := shared_or_pair hn hen (w:=w) rfl
  have win : ∃ v, Even v ∧ v < w ∧ free v := by
    rcases eq_or_lt_of_le hle with he|hlt
    · subst u
      have hb := square_bound hn hen (w:=w) rfl ho hp (by omega) hwu
      rw [hwu] at hfree alt ⊢
      exact hs n p hn hen hprime hp hb hpused hfree alt
    · have hub : 2*u ∈ terms n := by
        have hl : 2*u < w := by rw [hwu]; exact Nat.mul_lt_mul_of_pos_right hp2 (by omega)
        have hdu : u ∣ w := hwu ▸ dvd_mul_left u p
        simpa using used_even_multiple hn hen (w:=w) rfl hdu (by omega : 0 < u) (i:=1) (by decide) (by simpa using hl)
      have hb := nonsquare_bound hn hen (w:=w) rfl ho hp hu (by omega) hlt hwu
      have hmin : p=(p*u).minFac := by rw [← hwu]
      rw [hwu] at hfree alt hb ⊢
      exact hm n p u hn hen hprime hp hu hlt hmin hb hpused hub hfree alt
  obtain ⟨v,_,hl,hv⟩ := win
  have hb : w ≤ v := eligible hv.1 hv.2.1 (fun i _ hi hm => hv.2.2 i (by omega) hi)
  omega

end OMA.R_oeis_a354255_R1_H2_R1
