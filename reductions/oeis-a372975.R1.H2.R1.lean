import OMAReductions.R_oeis_a372975_R1

/-!
# Fixed points of Shannon's A372975

The finite certificate proves both directions of the proposed fixed-point list
through index 3000. The comparison data are Scott R. Shannon's OEIS table
https://oeis.org/A372975/b372975.txt. Every positive smaller candidate is
checked against the greedy selection rule. Bit masks encode the previous
values and the integers with a forbidden number of distinct prime divisors.

There are two remaining inequalities. For prime terms only the case where
the two-back term has at least two distinct prime factors needs a growth
bound. In the pure-power case, let q be the prime of the two-back term, p the
new prime output, and z their intervening multiple. The p term cannot follow
an earlier pure power of p, so pq divides z. All q-multiples below pq except
the q-powers had to precede z, and the q-powers below p had to precede p.
There is at most one q-power in [p,pq). Counting these multiples, the initial
1, and z proves p is strictly below its index.

For a composite output x, compare the number of previous values above x to
the number of primes up to x above the previous prime record. A strict surplus
of those primes, which are missing below x, forces x to exceed its index.
Both residual inequalities held at every applicable index from 3001 through
10000 in the published data. These inequalities are sufficient conditions.
-/

namespace OMA.R_oeis_a372975_R1_H2_R1
open OMA.S_oeis_a372975

/-- In base 2^p the quotient has k consecutive unit digits. -/
lemma geometric_bit {p k j : ℕ} (hp : 0 < p) (hj : j < k) :
    ((2^(p*k)-1)/(2^p-1)).testBit (p*j) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hbase : 1 < 2^p := lt_of_le_of_lt hp (Nat.lt_pow_self (by decide : 1 < 2))
    have hlo : 0 < 2^(p*k) := Nat.pow_pos (by decide)
    have hden : 0 < 2^p-1 := by omega
    have e : 2^(p*(k+1))-1 = (2^p-1)*2^(p*k)+(2^(p*k)-1) := by
      rw [Nat.mul_add,Nat.mul_one,pow_add]
      have eq := Nat.mul_sub_right_distrib (2^p) 1 (2^(p*k))
      have hh := Nat.mul_le_mul_right (2^(p*k)) hbase.le
      rw [Nat.one_mul] at eq hh
      rw [eq]
      rw [Nat.mul_comm (2^(p*k)) (2^p)]
      omega
    rw [e,Nat.mul_add_div hden]
    rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|lt
    · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by
        have := Nat.div_le_self (2^(p*j)-1) (2^p-1); omega)]
      rfl
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left lt hp)]
      exact ih lt

lemma length_terms (n : ℕ) : (terms n).length=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

lemma stable {m n i : ℕ} (hmn : m ≤ n) (hi : i < m+2) :
    (terms n).reverse.getD i 0 = (terms m).reverse.getD i 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simp only [terms,List.reverse_cons]
    rw [List.getD_append _ _ _ _ (by simp [length_terms]; omega),ih]

lemma a_eq (i n : ℕ) (hi : 1 ≤ i) (hb : i ≤ n+2) : a i=(terms n).reverse.getD (i-1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total i n with h|h
  · exact (stable h (by omega)).symm
  · exact stable h (by omega)

lemma at_step (n : ℕ) : a (n+3)=next (terms n) := by
  rw [a_eq (n+3) (n+1) (by omega) (by omega)]
  simp only [terms,List.reverse_cons]
  rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

/-- The certificate marks every smaller positive multiple of a prime of the
previous term as already used or having the forbidden factor count. -/
lemma next_from_masks (L : List ℕ) (seen h x excluded : ℕ)
    (hist : ∀ y, seen.testBit y=true ↔ y=0 ∨ y ∈ L) (head : L.headD 0=h)
    (classes : ∀ y < x, excluded.testBit y=true → y.primeFactors.card=h.primeFactors.card)
    (valid : 0 < x ∧ seen.testBit x=false ∧ 1 < x.gcd h ∧ x.primeFactors.card ≠ h.primeFactors.card)
    (checked : h.primeFactorsList.all (fun p =>
        let mask := ((2^(p*((x-1)/p+1))-1)/(2^p-1)) &&& (2^x-1)
        (mask ||| (seen ||| excluded)) == (seen ||| excluded))=true)
    (hpos : 0 < h) : next L=x := by
  have free : x ∉ L := by
    intro hx
    have he := (hist x).2 (Or.inr hx)
    simp_all
  have mem : x ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (L.headD 0) ∧ m.primeFactors.card ≠ (L.headD 0).primeFactors.card} := by
    rw [head]; exact ⟨valid.1,free,valid.2.2⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨x,mem⟩
  intro y hy
  change 0 < y ∧ y ∉ L ∧ 1 < y.gcd (L.headD 0) ∧ y.primeFactors.card ≠ (L.headD 0).primeFactors.card at hy
  rw [head] at hy
  by_contra! small
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hy.2.2.1.ne'
  have ph := hg.trans (Nat.gcd_dvd_right y h)
  have py := hg.trans (Nat.gcd_dvd_left y h)
  have hbit := List.all_eq_true.mp checked p ((Nat.mem_primeFactorsList hpos.ne').mpr ⟨hp,ph⟩)
  simp only [beq_iff_eq] at hbit
  have bits := congrArg (fun a : ℕ => a.testBit y) hbit
  obtain ⟨j,hj⟩ := py
  have jle : j ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm j p,← hj]; omega)
  have mark := geometric_bit (p:=p) (k:=(x-1)/p+1) (j:=j) hp.pos (by omega)
  rw [← hj] at mark
  have never : seen.testBit y=false := by
    cases hh : seen.testBit y with
    | false => rfl
    | true => exact (False.elim (((hist y).mp hh).elim (by omega) hy.2.1))
  have ex : excluded.testBit y=false := by
    cases hh : excluded.testBit y with
    | false => rfl
    | true => exact (hy.2.2.2 (classes y small hh)).elim
  simp [Nat.testBit_or,small,mark,never,ex] at bits

lemma replay (P : ℕ → Prop) [DecidablePred P] (test : ℕ → ℕ → ℕ → Bool)
    (sound : ∀ n seen h x, (∀ y, seen.testBit y=true ↔ y=0 ∨ y ∈ terms n) →
      (terms n).headD 0=h → 0 < h → test seen h x=true → 0 < x ∧ next (terms n)=x)
    (L : List ℕ) (n seen h : ℕ) (hist : ∀ y, seen.testBit y=true ↔ y=0 ∨ y ∈ terms n)
    (head : (terms n).headD 0=h) (hh : 0 < h)
    (cert : (L.foldr (fun x rest pos used prev =>
      (test used prev x && decide (x=pos+3 ↔ P (pos+3))) &&
        rest (pos+1) (used ||| 2^x) x) (fun _ _ _ => true)) n seen h=true) :
    ∀ i, n+3 ≤ i → i < n+L.length+3 → (a i=i ↔ P i) := by
  induction L generalizing n seen h with
  | nil => intro i ha hb; simp at hb; omega
  | cons x xs ih =>
    simp only [List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨hx,he⟩ := sound n seen h x hist head hh cert.1.1
    have hist' (y : ℕ) : (seen ||| 2^x).testBit y=true ↔ y=0 ∨ y ∈ terms (n+1) := by
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hist,terms,
        List.mem_cons,he]
      tauto
    have rest := ih (n+1) (seen ||| 2^x) x hist' (by simp [terms,he]) hx cert.2
    intro i ha hb
    rcases Nat.eq_or_lt_of_le ha with h0|h0
    · subst i
      rw [at_step,he]
      exact cert.1.2
    · exact rest i (by omega) (by simp at hb; omega)

lemma replay_marks (C : Array ℕ) (B : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (sizes : ∀ i : Fin B, ∀ w : Fin C.size, (C[w.val]!).testBit i.val=true →
      i.val.primeFactors.card=w.val) (L : List ℕ)
    (cert : (L.foldr (fun x rest pos used prev =>
      (decide (0 < x ∧ x ≤ B ∧ used.testBit x=false ∧ 1 < x.gcd prev ∧
        x.primeFactors.card ≠ prev.primeFactors.card ∧ prev.primeFactors.card < C.size) &&
        prev.primeFactorsList.all (fun p =>
          let mask := ((2^(p*((x-1)/p+1))-1)/(2^p-1)) &&& (2^x-1)
          let blocked := used ||| C[prev.primeFactors.card]!
          (mask ||| blocked) == blocked) && decide (x=pos+3 ↔ P (pos+3))) &&
        rest (pos+1) (used ||| 2^x) x) (fun _ _ _ => true)) 0 7 2=true) :
    ∀ i, 3 ≤ i → i < L.length+3 → (a i=i ↔ P i) := by
  let test := fun (used prev x : ℕ) =>
    decide (0 < x ∧ x ≤ B ∧ used.testBit x=false ∧ 1 < x.gcd prev ∧
      x.primeFactors.card ≠ prev.primeFactors.card ∧ prev.primeFactors.card < C.size) &&
    prev.primeFactorsList.all (fun p =>
      let mask := ((2^(p*((x-1)/p+1))-1)/(2^p-1)) &&& (2^x-1)
      let blocked := used ||| C[prev.primeFactors.card]!
      (mask ||| blocked) == blocked)
  have sound (n used prev x : ℕ) (hist : ∀ y, used.testBit y=true ↔ y=0 ∨ y ∈ terms n)
      (head : (terms n).headD 0=prev) (hp : 0 < prev) (hs : test used prev x=true) :
      0 < x ∧ next (terms n)=x := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hx,hb,hu,hg,hw,hw'⟩,ht⟩ := hs
    refine ⟨hx,next_from_masks (terms n) used prev x C[prev.primeFactors.card]! hist head
      (fun y hy hy' => sizes ⟨y,hy.trans_le hb⟩ ⟨_,hw'⟩ hy') ⟨hx,hu,hg,hw⟩ ht hp⟩
  have seed (y : ℕ) : (7:ℕ).testBit y=true ↔ y=0 ∨ y ∈ terms 0 := by
    by_cases hy : y < 3
    · interval_cases y <;> decide
    · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ y by omega)
      rw [Nat.testBit_lt_two_pow (by omega)]
      simp [terms]; omega
  simpa using replay P test sound L 0 7 2 seed rfl (by decide) cert

lemma entry_le_sum {v : ℕ} {L : List ℕ} (hv : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · simp
    · exact (ih h).trans (by simp)

lemma pick {L : List ℕ} (hh : 1 < L.headD 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd (L.headD 0) ∧
      (next L).primeFactors.card ≠ (L.headD 0).primeFactors.card := by
  let h := L.headD 0
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (L.sum+h+1)
  have hpos : 0 < h := by change 1 < h at hh; omega
  have fresh : q ∉ h.primeFactors := by
    intro hmem
    have := Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hmem).2.1
    omega
  have big : L.sum < h*q := by
    have := Nat.mul_le_mul_right q hpos
    simp only [Nat.one_mul] at this
    omega
  apply Nat.sInf_mem (s:={x : ℕ | 0 < x ∧ x ∉ L ∧ 1 < x.gcd (L.headD 0) ∧
    x.primeFactors.card ≠ (L.headD 0).primeFactors.card})
  refine ⟨h*q,by omega,fun hv => big.not_ge (entry_le_sum hv),?_,?_⟩
  · rw [Nat.gcd_eq_right (dvd_mul_right h q)]
    exact hh
  · change (h*q).primeFactors.card ≠ h.primeFactors.card
    rw [Nat.primeFactors_mul hpos.ne' hprime.ne_zero,hprime.primeFactors,Finset.union_singleton,
      Finset.card_insert_of_notMem fresh]
    omega

lemma head_big (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := pick ih
    exact h.2.2.1.trans_le (Nat.gcd_le_left _ h.1)

lemma novel (k : ℕ) : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < (next (terms k)).gcd ((terms k).headD 0) ∧
    (next (terms k)).primeFactors.card ≠ ((terms k).headD 0).primeFactors.card := pick (head_big k)

lemma eligible {L : List ℕ} {v : ℕ} (hv : 0 < v) (hf : v ∉ L) (hg : 1 < v.gcd (L.headD 0))
    (hw : v.primeFactors.card ≠ (L.headD 0).primeFactors.card) : next L ≤ v :=
  Nat.sInf_le ⟨hv,hf,hg,hw⟩

lemma eligible_prime_factor {L : List ℕ} {p v : ℕ} (hp : p.Prime) (hv : 0 < v) (hf : v ∉ L)
    (ph : p ∣ L.headD 0) (pv : p ∣ v)
    (hw : v.primeFactors.card ≠ (L.headD 0).primeFactors.card) : next L ≤ v :=
  eligible hv hf (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd pv ph))) hw

lemma history_good (n : ℕ) : (terms n).Nodup ∧ ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨List.nodup_cons.mpr ⟨(novel n).2.1,ih.1⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact (novel n).1
    · exact ih.2 x h

lemma one_seen (n : ℕ) : 1 ∈ terms n := by
  induction n with
  | zero => decide
  | succ n ih => exact List.mem_cons_of_mem _ ih

lemma prime_predecessor (k : ℕ) {p : ℕ} (hp : p.Prime) (he : next (terms k)=p) :
    p ∣ (terms k).headD 0 ∧ 2*p ≤ (terms k).headD 0 := by
  have hs := novel k
  rw [he] at hs
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hs.2.2.1.ne'
  have eq := ((Nat.dvd_prime hp).mp (hd.trans (Nat.gcd_dvd_left _ _))).resolve_left hq.ne_one
  have div : p ∣ (terms k).headD 0 := eq ▸ hd.trans (Nat.gcd_dvd_right _ _)
  have diff : (terms k).headD 0 ≠ p := by
    intro h
    rw [h] at hs
    exact hs.2.2.2 rfl
  obtain ⟨d,hd⟩ := div
  have pos := head_big k
  have ht : 2 ≤ d := by
    by_contra! hb
    interval_cases d <;> simp_all
  exact ⟨⟨d,hd⟩,by rw [hd]; have := Nat.mul_le_mul_left p ht; omega⟩

lemma pow_of_single {x p : ℕ} (hw : x.primeFactors.card=1) (hp : p.Prime) (hd : p ∣ x) :
    ∃ e, x=p^e := by
  obtain ⟨q,e,hq,_,he⟩ := (isPrimePow_nat_iff x).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hw)
  rw [← he] at hd
  have eq := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
  exact ⟨e,eq ▸ he.symm⟩

/-- A prime cannot first occur as a term after one of its own positive powers. -/
lemma pure_base_seen {p : ℕ} (hp : p.Prime) (k : ℕ) {y : ℕ}
    (hy : y ∈ terms k) (hw : y.primeFactors.card=1) (hdiv : p ∣ y) : p ∈ terms k := by
  induction k generalizing y with
  | zero =>
    change y ∈ [2,1] at hy
    rcases List.mem_cons.mp hy with rfl|hy
    · have he := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one
      simp [terms,he]
    · have he : y=1 := by simpa using hy
      exact (hp.not_dvd_one (he ▸ hdiv)).elim
  | succ k ih =>
    change p ∈ next (terms k) :: terms k
    rcases List.mem_cons.mp hy with rfl|hy
    · by_cases old : p ∈ terms k
      · exact List.mem_cons_of_mem _ old
      have spec := novel k
      obtain ⟨e,he⟩ := pow_of_single hw hp hdiv
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd spec.2.2.1.ne'
      have qh := hd.trans (Nat.gcd_dvd_right _ _)
      have qv := hd.trans (Nat.gcd_dvd_left _ _)
      rw [he] at qv
      have eq := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow qv)).resolve_left hq.ne_one
      have upper := eligible_prime_factor hp hp.pos old (eq ▸ qh) dvd_rfl (by
        rw [hp.primeFactors,Finset.card_singleton,← hw]; exact spec.2.2.2)
      exact List.mem_cons.mpr (Or.inl (le_antisymm upper (Nat.le_of_dvd spec.1 hdiv)).symm)
    · exact List.mem_cons_of_mem _ (ih hy hw hdiv)

lemma separated_powers {p q x y : ℕ} (hq : q.Prime) (px : p ≤ x) (py : p ≤ y)
    (bx : x < q*p) (by' : y < q*p) (hx : ∃ e, x=q^e) (hy : ∃ e, y=q^e) : x=y := by
  obtain ⟨e,rfl⟩ := hx
  obtain ⟨f,rfl⟩ := hy
  rcases lt_trichotomy e f with lt|eq|lt
  · have hs := Nat.pow_le_pow_right hq.pos (show e+1 ≤ f by omega)
    rw [pow_succ'] at hs
    exact (by'.not_ge ((Nat.mul_le_mul_left q px).trans hs)).elim
  · rw [eq]
  · have hs := Nat.pow_le_pow_right hq.pos (show f+1 ≤ e by omega)
    rw [pow_succ'] at hs
    exact (bx.not_ge ((Nat.mul_le_mul_left q py).trans hs)).elim

/-- A prime following a mixed term which itself followed a pure power is strictly
below its index. All but at most one of q,2q,...,(p-1)q had to precede the mixed term. -/
lemma prime_after_pure (k : ℕ) {p : ℕ} (hp : p.Prime) (he : next (terms (k+1))=p)
    (pure : ((terms k).headD 0).primeFactors.card=1) : p < k+4 := by
  classical
  let z := next (terms k)
  let w := (terms k).headD 0
  have zspec := novel k
  have pabs : p ∉ terms (k+1) := he ▸ (novel (k+1)).2.1
  have wmem : w ∈ terms k := by cases k <;> simp [w,terms]
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd zspec.2.2.1.ne'
  have qw : q ∣ w := hd.trans (Nat.gcd_dvd_right _ _)
  have qz : q ∣ z := hd.trans (Nat.gcd_dvd_left _ _)
  have pz : p ∣ z := (prime_predecessor (k+1) hp he).1
  have ne : q ≠ p := by
    rintro rfl
    exact pabs (List.mem_cons_of_mem _ (pure_base_seen hq k wmem pure qw))
  have prod_le : q*p ≤ z := Nat.le_of_dvd zspec.1
    (((Nat.coprime_primes hq hp).mpr ne).mul_dvd_of_dvd_of_dvd qz pz)
  let T := (Finset.Ico 1 p).image (fun d => q*d)
  let U := (terms k).toFinset
  have analyze {y : ℕ} (hy : y ∈ T \ U) : p ≤ y ∧ y < q*p ∧ ∃ e, y=q^e := by
    obtain ⟨hyT,hyU⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hyT
    have db := Finset.mem_Ico.mp hd
    have yb := Nat.mul_lt_mul_of_pos_left db.2 hq.pos
    have yz := yb.trans_le prod_le
    have yp := Nat.mul_pos hq.pos db.1
    have free : q*d ∉ terms k := fun hv => hyU (List.mem_toFinset.mpr hv)
    have same : (q*d).primeFactors.card=1 := by
      by_contra hh
      have hne : (q*d).primeFactors.card ≠ w.primeFactors.card := pure ▸ hh
      exact yz.not_ge (eligible_prime_factor hq yp free qw (dvd_mul_right q d) hne)
    have free' : q*d ∉ terms (k+1) := by
      change q*d ∉ z :: terms k
      simpa [yz.ne] using free
    have diff : (q*d).primeFactors.card ≠ z.primeFactors.card := by
      rw [same,← pure]
      exact Ne.symm zspec.2.2.2
    have low := eligible_prime_factor (L:=terms (k+1)) hq yp free' qz (dvd_mul_right q d) diff
    exact ⟨he ▸ low,yb,pow_of_single same hq (dvd_mul_right q d)⟩
  have one_gap : (T \ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xl,xu,xe⟩ := analyze hx
    obtain ⟨yl,yu,ye⟩ := analyze hy
    exact separated_powers hq xl yl xu yu xe ye
  have one_out : 1 ∉ T := by
    intro hx
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hx
    exact hq.not_dvd_one (he ▸ dvd_mul_right q d)
  have subset : insert 1 (T ∩ U) ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr (one_seen k),Finset.inter_subset_right⟩
  have bound := Finset.card_le_card subset
  have out : 1 ∉ T ∩ U := fun h => one_out (Finset.mem_inter.mp h).1
  rw [Finset.card_insert_of_notMem out] at bound
  have uc : U.card=k+2 := (List.toFinset_card_of_nodup (history_good k).1).trans (length_terms k)
  have tc : T.card=p-1 := by simp [T,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
  have sum := Finset.card_sdiff_add_card_inter T U
  have := hp.pos
  omega

/-- Missing primes below the new composite displace earlier values above it.
A strict surplus places the composite above its index. -/
lemma composite_rank (k : ℕ) (x : ℕ) (he : next (terms k)=x) (hcomp : ¬x.Prime)
    (surplus :
      (((terms k).toFinset).filter (fun v => x < v)).card <
      ((Finset.Icc 1 x).filter (fun p => p.Prime ∧
        (((terms k).toFinset.filter Nat.Prime).sup id) < p)).card) : k+3 < x := by
  classical
  let S := (terms k).toFinset
  let G := S.filter (fun v => v ≤ x)
  let H := S.filter (fun v => x < v)
  let P := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ (S.filter Nat.Prime).sup id < p)
  have nx : x ∉ S := by
    intro hx
    exact (novel k).2.1 (he.symm ▸ List.mem_toFinset.mp hx)
  have px : 0 < x := he ▸ (novel k).1
  have dis : Disjoint G P := by
    apply Finset.disjoint_left.mpr
    intro p hg hh
    have hp := (Finset.mem_filter.mp hh).2
    have pm : p ∈ S := (Finset.mem_filter.mp hg).1
    exact hp.2.not_ge (Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨pm,hp.1⟩))
  have xfree : x ∉ G ∪ P := by
    intro hx
    rcases Finset.mem_union.mp hx with hg|hp
    · exact nx (Finset.mem_filter.mp hg).1
    · exact hcomp (Finset.mem_filter.mp hp).2.1
  have sub : insert x (G ∪ P) ⊆ Finset.Icc 1 x := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hu
    · exact Finset.mem_Icc.mpr ⟨px,le_rfl⟩
    rcases Finset.mem_union.mp hu with hy|hy
    · have hh := Finset.mem_filter.mp hy
      exact Finset.mem_Icc.mpr ⟨(history_good k).2 y (List.mem_toFinset.mp hh.1),hh.2⟩
    · exact (Finset.mem_filter.mp hy).1
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem xfree,Finset.card_union_of_disjoint dis] at bound
  have split : G.card+H.card=S.card := by
    simpa only [G,H,not_le] using Finset.card_filter_add_card_filter_not (s:=S) (fun v => v ≤ x)
  have size : S.card=k+2 := (List.toFinset_card_of_nodup (history_good k).1).trans (length_terms k)
  change H.card < P.card at surplus
  simp at bound
  omega

set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
lemma finite_3000 (i : ℕ) (hi : 1 ≤ i) (hb : i ≤ 3000) :
    a i=i ↔ i ∈ ({1,2,22,26,36,38,1991,2023,2159,2189,2627} : Finset ℕ) := by
  let C : Array ℕ := #[0x3,
    0x20a08a00020000820808000820028000008a20800220a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800928008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820828020220800228008000820808220800200a00800a00828228020800808020028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200228020000208800820020220008808028000000a08220008008020208200808000220808220008020a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208028220a20800208828200000a00220820228000808a00020228820080800020200a20a00028008028a00208021008028020808a20808200000a00028000208200200a28820028000808008020028820000820820200a00200a20020028820000200828228220008808808220800808008008228a00800828808228800200800020228200000008828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828128220020808208820208220200808800008a20008a20028028a00a00200800220220808822808020200808220028208a00820a20828208020a08200820020a01208808808008a20208828028020220208820828228820800228800220a20a083080a8228800800a28028228820a00a09a20228a2020a828928228a21aa8b2bbc,
    0x10a002ab4f33920e242a6b0c8b0526eba010a16b18c0ecb829230c992c0ef862861babd292c390a12926aaad88a9e6942a441290a10ec021b87b29a4cbcc10a2a49852ab2ea200987929a4d02ab681c10241679eaa6b1ae2a42291220031ef29988bbe490232a1ad025aa480ba27a8186ebcc341241b898ce18a902b612af28932410a0e89290e634a049382101a4336a2638c8a0509b1ccb0bb2c9a0a650e8b833433a02641c2343281b89aaf2aa04296db8c84c9a5a6318ba042cbb8e96888630daeb9e03383c328d88bba4221b06aadae706490a9e1ba0a5294696b2a5b2d8ce162908b87a890c10aa9291ea10d84f0ae00132110020b20616b3e70a988d96ea53866badbc40a0323b8eba936ab8a94b0e5b2488f3e29209c188500d38e82314182caab1fc8083891818e336204bb0f80428db4e36bb0a9a90420ecb00be790106a846b0aae5386ac13a11483e28adaa513eb438eb9248ae90c0c138f381ae9326b63a8bb8128f26e34830a99d0ef8ca10bb4da8124cbce92a2c5081907ba03632a39052f93a6b629e210406b3e264132718126b92e32bbcb9848adbeab233c6b0509606502b9e3bc9a461e09c9acc9a58ad3a2b52aefb0f28d9829431ebb080eb1ce203a0708d9cb22697138d8a18879ee36332dba40cbaf410bbc6b8106a18f96b3ad99d84b2e03483e738d8ed3e29cb9439301af34e0493831a5ada1e496b3cfa8d0ae9a7323766ba50c79e2311bc3b8b94f9d638b2c59852cf3fb9423ef9990cd1a6867b439072ff3ef153b879857cb1fe1e21cf9951df9e53d32c7dd71de1574d440,
    0x5e1555d5480cc61d11b5194707092d910434516948415130354c43066d301019d59404408651c0f44d6195550755001291583cd615e1131d64484d20930330d5d43012d541154476600964925d5493206dd2098015194641d435d60555f02009445440036d14d5c421da1535545c011619143209e5864145012754d50869504560d3cc57174c65190b55b64058d659c0951943075d05048234c44c341759a11745488485759b03501c1464365401555156920134930521806445d3134071417541cc21100164c700cd505440535d24515121181830d560645358d0b10941524924012950d746015451e1554c6605cd25b01517d60d6cd75d41f0484408d5611208158078105201b1574d04414464950750907024d3140c1505761615a4d20715d42865d35540035d7446c5631c4855b40c05935520214904d545419d1134d74006965951b14d4102c1151e05241740515255a0c10847140d35510f3512440c465160d04941540545509914974c54621001354d44825565930310d5512d164c80574945440da406051095615cd319401d1964d0c065940d14d40044515524154d00014f21491925d46040165990170165134125520554055004d01520754846144d75140315d44c0d526141d14860525565580014904d24535141030d44014565954700944424025945174954108525120154146844c7450091596454c525050134940105525500504d40914521184154c64044544900214545124525100044954104465124514904144d050001048445045201440141441044240041040441000040040000000,
    0x40200000000040040040001044000041408400041200044001041000050040000241005000040100040000200001040401000040040040001000450040040001044000040009001044010000000441000140000040001001000048000441040201041000400001040040008001044040000140001004201040000041040010040001000001000000000005040000040040041000204041001001004000040000041040000040048041004001040008000044010040041401000040040008001001040440100041000201040000408004040041040001000400040040040004011040040001040200040001001000000000000040000000040101001000044041000401040040040000401001000040040401000041000048000040010040000041000000000000001000040001000041004000041000400000240040000001004000040000041004000040408001040000040041000040000040000401001000040100040040200040000001000041040000001000000040040000004001040000001040010040040000000040040000000005000040000041000200000000441000040040000001040000040040000004000040008001000040040001000000000040000001000000040000040000000041000400000000040040001000000000040001004000000000000040000040000001000000040000000000000040000040000000040000000000040000000001000000040000000000000040000000000000000000000000000040000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
  let L : List ℕ := [
    6,3,12,4,10,5,15,9,18,8,14,7,21,27,24,16,20,25,30,22,11,33,42,26,13,39,60,28,32,34,17,51,
    66,36,64,38,19,57,78,40,70,35,49,56,84,44,90,45,81,48,102,46,23,69,105,50,110,52,114,54,120,55,121,77,
    126,58,29,87,132,62,31,93,138,63,140,65,125,75,130,68,128,72,150,74,37,111,156,76,154,80,165,85,170,82,41,123,
    168,86,43,129,174,88,180,92,182,91,169,104,186,94,47,141,195,95,190,96,198,98,204,99,210,100,220,106,53,159,222,108,
    228,112,230,115,240,116,234,117,231,119,238,118,59,177,243,135,246,122,61,183,252,124,256,134,67,201,255,136,258,142,71,213,
    264,143,260,144,266,133,273,147,270,145,280,146,73,219,276,148,282,152,285,153,289,187,286,158,79,237,294,160,290,155,300,162,
    306,164,308,161,315,171,312,166,83,249,318,172,310,175,322,176,330,178,89,267,336,184,340,185,345,189,342,188,348,192,350,194,
    97,291,354,196,343,203,357,207,360,200,364,202,101,303,366,206,103,309,372,208,370,205,380,209,361,247,390,212,374,214,107,321,
    378,216,396,218,109,327,399,217,385,215,410,224,402,225,408,221,429,242,406,226,113,339,414,232,418,236,420,235,430,244,426,248,
    434,245,435,250,438,254,127,381,444,259,455,265,440,253,460,262,131,393,450,261,456,268,442,272,462,274,137,411,465,275,470,278,
    139,417,468,279,474,284,476,287,483,288,480,292,490,295,495,297,492,296,494,298,149,447,498,302,151,453,504,301,516,304,506,299,
    520,305,510,314,157,471,522,316,512,320,518,324,525,325,530,326,163,489,528,319,550,328,532,323,561,333,534,332,540,334,167,501,
    546,329,560,335,555,351,552,338,558,341,572,344,564,346,173,519,570,352,574,356,580,355,585,363,582,358,179,537,588,362,181,543,
    594,368,529,391,595,365,590,375,600,369,606,376,598,377,609,371,602,382,191,573,612,384,610,386,193,579,615,387,618,388,616,392,
    620,394,197,591,624,398,199,597,627,405,625,395,630,400,636,404,638,407,660,412,642,416,644,413,651,403,650,415,645,423,654,422,
    211,633,663,425,646,424,658,427,665,437,684,428,666,432,670,436,672,441,678,446,223,669,690,445,680,448,682,451,693,459,696,452,
    700,454,227,681,702,458,229,687,705,475,710,464,708,466,233,699,714,469,728,472,720,477,726,473,715,481,740,478,239,717,729,486,
    730,482,241,723,732,484,738,488,742,496,744,500,735,485,750,502,251,753,741,507,754,493,748,508,756,497,770,505,760,513,759,517,
    792,514,257,771,762,524,774,526,263,789,765,515,780,531,777,511,798,536,782,527,806,533,819,539,805,535,790,538,269,807,786,542,
    271,813,795,545,810,544,804,548,812,551,836,554,277,831,816,549,822,556,814,562,281,843,825,565,820,566,283,849,828,567,826,553,
    840,568,830,575,850,576,834,578,846,584,852,586,293,879,855,589,868,581,854,592,858,559,860,596,870,603,861,621,874,604,876,608,
    880,583,902,605,885,635,890,614,307,921,882,622,311,933,888,626,313,939,894,628,884,611,897,637,903,623,910,632,900,634,317,951,
    906,639,912,640,915,648,918,629,935,649,924,652,920,655,930,656,936,657,942,662,331,993,945,675,940,664,938,668,946,671,957,667,
    841,725,950,674,337,1011,948,676,952,679,966,686,954,688,960,685,970,692,962,689,975,695,980,694,347,1041,969,697,984,698,349,1047,
    978,704,986,706,353,1059,987,707,994,712,988,703,1026,711,990,716,996,718,359,1077,1002,722,1008,721,1001,737,1005,745,1010,724,1012,713,
    961,775,1015,749,1022,734,367,1101,1014,736,1020,731,1032,746,373,1119,1023,747,1035,755,1030,752,1024,758,379,1137,1038,764,1034,766,383,1149,
    1044,768,1036,763,1050,772,1040,767,1062,776,1054,778,389,1167,1056,781,1045,779,1064,784,1060,785,1065,783,1068,788,1066,793,1092,791,1071,799,
    1105,800,1070,794,397,1191,1074,796,1078,802,401,1203,1080,801,1086,808,1090,815,1085,833,1106,818,409,1227,1095,803,1100,824,1098,832,1102,817,
    1118,838,419,1257,1104,837,1110,835,1120,842,421,1263,1113,847,1122,844,1116,848,1128,856,1130,845,1131,864,1134,862,431,1293,1140,865,1150,851,
    1173,867,1146,866,433,1299,1155,869,1144,871,1170,872,1148,875,1160,878,439,1317,1158,873,1164,886,443,1329,1176,889,1162,892,1166,891,1182,896,
    1178,893,1197,909,1185,895,1180,898,449,1347,1188,904,1190,901,1224,908,1194,914,457,1371,1200,905,1210,913,1221,925,1220,916,1196,922,461,1383,
    1206,926,463,1389,1209,899,1218,917,1204,928,1212,927,1230,932,1222,923,1235,931,1232,934,467,1401,1236,944,1239,959,1246,956,1240,955,1245,963,
    1242,943,1265,965,1260,958,479,1437,1248,949,1274,964,1254,968,1258,972,1266,974,487,1461,1272,976,1270,982,491,1473,1275,981,1278,992,1276,979,
    1287,999,1281,973,1288,989,1290,985,1295,995,1300,998,499,1497,1284,1000,1292,1003,1298,1004,1302,1006,503,1509,1305,1017,1308,1016,1310,1018,509,1527,
    1311,1007,1330,1025,1320,1028,1314,1029,1309,1037,1326,1027,1365,1043,1316,1042,521,1563,1332,1046,523,1569,1335,1053,1338,1048,1334,1052,1340,1055,1350,1058,
    1342,1067,1331,1089,1344,1057,1358,1072,1356,1076,1360,1075,1370,1082,541,1623,1353,1083,1362,1084,1364,1088,1368,1094,547,1641,1374,1096,1378,1079,1404,1107,
    1380,1081,1410,1108,1386,1099,1400,1112,1390,1114,557,1671,1392,1073,1369,1147,1395,1115,1420,1124,1394,1126,563,1689,1398,1125,1407,1127,1414,1111,1419,1133,
    1430,1132,1406,1121,1416,1136,1422,1138,569,1707,1425,1135,1435,1141,1428,1139,1462,1142,571,1713,1434,1143,1440,1145,1450,1152,1426,1154,577,1731,1443,1157,
    1456,1156,1442,1168,1446,1161,1449,1169,1463,1159,1464,1172,1452,1174,587,1761,1455,1165,1460,1175,1470,1179,1476,1184,1474,1177,1485,1195,1480,1186,593,1779,
    1479,1189,1508,1183,1482,1192,1484,1198,599,1797,1488,1202,601,1803,1491,1207,1496,1199,1518,1208,1490,1205,1495,1215,1494,1214,607,1821,1500,1216,1498,1211,
    1505,1225,1510,1226,613,1839,1506,1228,1512,1233,1515,1250,1520,1234,617,1851,1524,1238,619,1857,1530,1241,1533,1251,1542,1244,1526,1252,1534,1256,1540,1243,
    1551,1269,1545,1255,1550,1262,631,1893,1548,1247,1566,1264,1554,1253,1547,1261,1560,1268,1558,1271,1581,1296,1562,1280,1564,1219,1590,1282,641,1923,1572,1286,
    643,1929,1575,1267,1582,1294,647,1941,1578,1304,1570,1285,1580,1306,653,1959,1584,1312,1586,1313,1599,1323,1596,1273,1608,1318,659,1977,1602,1322,661,1983,
    1605,1315,1595,1325,1610,1324,1598,1328,1606,1336,1612,1333,1634,1346,673,2019,1614,1341,1617,1337,1624,1348,1620,1345,1615,1343,1632,1352,1626,1354,677,2031,
    1635,1355,1630,1366,683,2049,1638,1339,1677,1359,1644,1372,1628,1375,1640,1376,1650,1377,1653,1349,1672,1382,691,2073,1656,1357,1652,1351,1645,1363,1692,1384,
    1660,1385,1662,1388,1666,1379,1659,1393,1680,1396,1668,1402,701,2103,1665,1405,1670,1408,1674,1412,1686,1413,1683,1397,1694,1418,709,2127,1695,1415,1690,1391,
    1716,1417,1729,1387,1710,1424,1698,1431,1704,1432,1700,1411,1734,1436,1702,1403,1708,1421,1722,1438,719,2157,1725,1445,1705,1441,1738,1444,1720,1448,1730,1454,
    727,2181,1740,1458,1736,1457,1767,1467,1743,1477,1750,1465,1755,1469,1742,1466,733,2199,1746,1468,1748,1472,1752,1478,739,2217,1749,1503,1758,1486,743,2229,
    1764,1492,1760,1475,1770,1502,751,2253,1776,1504,1768,1513,1780,1514,757,2271,1782,1507,1771,1519,1778,1516,1786,1501,1824,1521,1785,1525,1790,1522,761,2283,
    1788,1528,1794,1532,1798,1536,1800,1535,1810,1538,769,2307,1806,1539,1812,1544,1802,1537,1827,1557,1815,1529,1804,1517,1681,1763,1845,1555,1820,1546,773,2319,
    1818,1552,1826,1556,1830,1565,1840,1541,1876,1561,1834,1568,1836,1574,787,2361,1833,1573,1846,1576,1842,1587,1848,1588,1850,1585,1855,1589,1862,1577,1881,1593,
    1854,1592,1860,1594,797,2391,1866,1600,1870,1604,1872,1611,1869,1603,1890,1616,1878,1618,809,2427,1884,1622,811,2433,1887,1591,1849,1892,1636,1880,1625,1885,
    1651,1898,1642,821,2463,1896,1629,1902,1646,823,2469,1905,1647,1908,1643,1953,1631,1904,1648,1886,1633,1932,1654,827,2481,1911,1664,1900,1655,1910,1658,829,
    2487,1914,1639,1925,1661,1947,1701,1918,1673,1946,1676,1920,1675,1930,1678,839,2517,1926,1682,1924,1684,1938,1649,1940,1685,1935,1715,1950,1688,1956,1696,1958,
    1691,1976,1703,1965,1719,1962,1706,853,2559,1968,1712,1960,1687,1974,1714,857,2571,1980,1718,859,2577,1986,1724,1970,1726,863,2589,1989,1717,1955,1679,1978,
    1728,1972,1711,2001,1737,1992,1732,1988,1744,1990,1735,1995,1745,2010,1754,877,2631,1998,1739,2035,1727,2002,1756,2004,1762,881,2643,2013,1769,2030,1757,2016,
    1766,883,2649,2022,1772,2006,1751,2040,1765,2015,1775,2020,1774,887,2661,2028,1773,2034,1784,2014,1792,2024,1793,2046,1791,2037,1799,2044,1796,2048,1808,2050,
    1795,2055,1781,2054,1807,2067,1809,2052,1805,2060,1814,907,2721,2058,1813,2065,1825,2070,1816,2064,1822,911,2733,2076,1828,2068,1832,2072,1838,919,2757,2079,
    1837,2090,1835,2080,1844,2074,1819,2091,1853,2108,1829,2124,1852,2082,1856,2086,1841,2093,1817,2139,1863,2085,1865,2100,1858,929,2787,2088,1864,2094,1868,2106,
    1859,2112,1874,937,2811,2109,1843,2128,1882,941,2823,2115,1875,2110,1888,2114,1883,2121,1897,2135,1891,2170,1894,947,2841,2118,1899,2130,1895,2120,1906,953,
    2859,2136,1912,2132,1916,2134,1903,2145,1915,2140,1922,2142,1917,2148,1928,2146,1934,967,2901,2154,1936,2150,1942,971,2913,2160,1944,2156,1939,2163,1957,2166,
    1919,2185,1909,2158,1937,2184,1948,2162,1927,2209,2021,2193,1921,2210,1945,2175,1943,2204,1952,2172,1954,977,2931,2178,1964,2180,1966,983,2949,2187,1971,2190,
    1975,2200,1969,2211,1991,2222,1982,991,2973,2196,1984,2198,1967,2205,1981,2212,1994,997,2991,2202,1996,2208,2000,2214,2007,2220,1961,2226,2008,2230,1985,2235,
    2005,2240,2009,2233,2023,2244,2012,2232,2018,1009,3027,2223,1963,2197,2041,2236,2026,1013,3039,2238,2025,2247,2033,2242,2032,2250,2036,2254,2038,1019,3057,2256,
    2042,1021,3063,2262,2043,2265,2045,2255,2057,2261,2051,2268,2056,2260,2062,1031,3093,2274,2061,2277,2047,2300,2066,1033,3099,2280,2071,2289,2097,2286,2078,1039,
    3117,2292,2084,2266,2092,2270,2075,2275,2095,2290,2096,2278,2077,2294,2098,1049,3147,2295,2105,2310,2101,2288,2102,1051,3153,2298,2104,2282,2107,2296,2116,2314,
    2119,2301,2133,2316,2122,1061,3183,2322,2126,1063,3189,2325,2125,2320,2059,2343,2123,2332,2138,1069,3207,2328,2144,2318,2147,2337,2151,2331,2149,2324,2152,2330,
    2155,2340,2164,2334,2168,2338,2171,2366,2174,1087,3261,2346,2159,2380,2165,2345,2177,2352,2169,2355,2195,2350,2176,2354,2167,2364,2182,1091,3273,2358,2186,1093,
    3279,2370,2188,2356,2192,2360,2183,2405,2215,2365,2189,2376,2194,1097,3291,2373,2191,2387,2201,2414,2206,1103,3309,2379,2241,2382,2216,2378,2117,2409,2259,2385,
    2173,2438,2218,1109,3327,2388,2224,2390,2225,2400,2228,2392,2231,2415,2219,2394,2234,1117,3351,2397,2227,2431,2249,2418,2246,1123,3369,2406,2248,2398,2252,2408,
    2258,1129,3387,2412,2264,2410,2245,2420,2272,2422,2276,2424,2284,2430,2285,2440,2257,2442,2299,2451,2279,2494,2291,2436,2302,1151,3453,2445,2304,2444,2303,2401,
    2317,2450,2305,2460,2306,1153,3459,2448,2308,2454,2312,2464,2321,2475,2313,2457,2327,2470,2315,2465,2329,2466,2326,1163,3489,2472,2336,2478,2342,1171,3513,2484,
    2323,2530,2335,2480,2263,2482,2344,2486,2348,2490,2349,2496,2353,2522,2362,1181,3543,2499,2359,2485,2375,2505,2367,2502,2363,2516,2368,2492,2372,2506,2374,1187,
    3561,2508,2384,2510,2386,1193,3579,2514,2396,2520,2395,2535,2403,2526,2402,1201,3603,2532,2404,2534,2416,2538,2421,2541,2429,2548,2426,1213,3639,2544,2428,2540,
    2413,2546,2432,2542,2419,2583,2439,2550,2425,2555,2435,2565,2455,2570,2434,1217,3651,2553,2369,2576,2443,2562,2446,1223,3669,2556,2452,2552,2407,2610,2456,2568,
    2458,1229,3687,2574,2453,2585,2491,2632,2462,1231,3693,2580,2468,2584,2474,1237,3711,2586,2476,2590,2471,2604,2449,2607,2493,2595,2495,2600,2483,2613,2479,2664,
    2488,2596,2497,2618,2498,1249,3747,2598,2500,2616,2504,2620,2489,2622,2461,2668,2507,2691,2509,2626,2512,2628,2511,2625,2513,2639,2523,2634,2518,1259,3777,2640,
    2515,2630,2524,2646,2527,2660,2525,2635,2533,2652,2528,2650,2536,2658,2529,2655,2537,2666,2554,1277,3831,2667,2547,2670,2545,2665,2501,2684,2519,2695,2560,2674,
    2558,1279,3837,2676,2564,2678,2561,2717,2563,2706,2566,1283,3849,2679,2592,2680,2572,2682,2578,1289,3867,2685,2575,2690,2582,1291,3873,2688,2569,2702,2588,2686,
    2567,2703,2597,2709,2601,2694,2594,1297,3891,2697,2573,2728,2602,1301,3903,2700,2605,2710,2606,1303,3909,2712,2599,2714,2608,2698,2603,2736,2612,2716,2611,2730,
    2587,2756,2614,1307,3921,2715,2615,2720,2624,2718,2619,2724,2636,2726,2581,2755,2641,2774,2638,1319,3957,2739,2629,2750,2642,1321,3963,2742,2637,2745,2623,2795,
    2645,2737,2653,2751,2673,2748,2644,2740,2648,2754,2654,1327,3981,2760,2656,2758,2662,2766,2672,2770,2675,2765,2681,2772,2651,2794,2692,2778,2696,2780,2704,2769,
    2627,2775,2701,2812,2708,2782,2722,1361,4083,2784,2727,2790,2705,2800,2723,2786,2732,2788,2669,2805,2725,2810,2734,1367,4101,2793,2744,2796,2738,2802,2746,1373,
    4119,2808,2743,2821,2759,2852,2752,2806,2762,1381,4143,2814,2747,2829,2763,2820,2735,2830,2764,2822,2768,2826,2776,2828,2779,2835,2781,2832,2773,2914,2792,2834,
    2798,1399,4197,2838,2761,2849,2783,2860,2785,2840,2804,2842,2807,2856,2771,2890,2815,2850,2799,2844,2816,2862,2809,2915,2825,2865,2817,2847,2853,2868,2818,1409,
    4227,2871,2813,2900,2824,2870,2836,2874,2846,1423,4269,2877,2863,2884,2848,2880,2845,2895,2855,2905,2875,2898,2854,1427,4281,2886,2858,1429,4287,2892,2864,2882,
    2827,2904,2866,1433,4299,2907,2831,2926,2869,2945,2883,2910,2872,2912,2873,2924,2839,2958,2876,2920,2878,1439,4317,2919,2889,2922,2888,2928,2867,2961,2891,2940,
    2885,2925,2899,2938,2894,1447,4341,2934,2896,2930,2902,1451,4353,2937,2893,2948,2881,2967,2916,2946,2906,1453,4359,2952,2908,2950,2918,1459,4377,2955,2935,2960,
    2923,3002,2932,2954,2933,2968,2936,2964,2942,1471,4413,2970,2943,2976,2944,2980,2956,2982,2911,3034,2962,1481,4443,2985,2965,2975,2941,2992,2959,3003,2947,2996,
    2966,1483,4449,2988,2972,2990,2921,3036,2974,1487,4461,2994,2978,1489,4467,3000,2979,3006,2984,3010,2986,1493,4479,3009,2997,3012,2998,1499,4497,3015,2995,3020,
    3004,3014,2981,3058,3008,3016,2929,3030,3005,3040,2983,3021,3033,3018,3022,1511,4533,3024,2989,3038,3007,3069,3025,3045,2987,3074,3028,3026,3032,3042,2951,3055,
    2977,3068,3029,3081,3051,3048,3044,3050,3035,3060,3043,3094,3017,3052,3031,3059,3013,3082,3046,1523,4569,3054,3056,3066,2993,3075,3065,3070,3062,1531,4593,3078,
    3064,3080,3047,3102,3072,3084,3076,3090,3085,3100,3086,1543,4629,3096,3053,3124,3088,3108,3071,3145,3077,3111,3087,3105,3095,3110,3092,3114,3098,1549,4647,3120,
    3104,3116,3097,3135,3091,3146,3106,1553,4659,3126,3112,3122,3073,3115,3101,3129,3123,3132,3103,3190,3113,3157]
  let P := fun j : ℕ => j ∈ ({1,2,22,26,36,38,1991,2023,2159,2189,2627} : Finset ℕ)
  have sizes : ∀ y : Fin 4659, ∀ w : Fin C.size, (C[w.val]!).testBit y.val=true →
      y.val.primeFactors.card=w.val := by decide +kernel
  have res := replay_marks C 4659 P sizes L (by decide +kernel)
  have hlen : L.length=2998 := by decide +kernel
  by_cases h : 3 ≤ i
  · exact res i h (by rw [hlen]; omega)
  · interval_cases i
    · rw [a_eq 1 0 (by decide) (by decide)]
      decide
    · rw [a_eq 2 0 (by decide) (by decide)]
      decide

/-- At a late prime output, bound the preceding term when the two-back term is mixed.
The prime-power two-back case satisfies the required index inequality unconditionally. -/
def H1 : Prop :=
  ∀ k : ℕ, 3000 < k+4 → ((terms k).headD 0).primeFactors.card ≠ 1 →
    (next (terms (k+1))).Prime → next (terms k) < 2*(k+4)

/-- At a late composite output x, the previously seen values above x are fewer than
the primes up to x exceeding every previously seen prime value. -/
def H2 : Prop :=
  ∀ k : ℕ, 3000 < k+3 → let x := next (terms k)
    ¬x.Prime → (((terms k).toFinset).filter (fun y => x < y)).card <
      ((Finset.Icc 1 x).filter (fun p => p.Prime ∧
        (((terms k).toFinset.filter Nat.Prime).sup id) < p)).card

theorem main : H1 → H2 → OMA.R_oeis_a372975_R1.H2 := by
  intro h₁ h₂
  ext i
  change (1 ≤ i ∧ a i=i) ↔ i ∈ ({1,2,22,26,36,38,1991,2023,2159,2189,2627} : Finset ℕ)
  have listed (h : i ∈ ({1,2,22,26,36,38,1991,2023,2159,2189,2627} : Finset ℕ)) :
      1 ≤ i ∧ i ≤ 3000 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  constructor
  · rintro ⟨hi,fix⟩
    by_cases early : i ≤ 3000
    · exact (finite_3000 i hi early).mp fix
    obtain ⟨k,rfl⟩ : ∃ k, i=k+4 := ⟨i-4,by omega⟩
    have step : next (terms (k+1))=k+4 := (at_step (k+1)).symm.trans fix
    by_cases hp : (k+4).Prime
    · by_cases pure : ((terms k).headD 0).primeFactors.card=1
      · exact (Nat.lt_irrefl _ (prime_after_pure k hp step pure)).elim
      have cap := h₁ k (by omega) pure (step ▸ hp)
      have lb := (prime_predecessor (k+1) hp step).2
      change 2*(k+4) ≤ next (terms k) at lb
      omega
    · have surplus := h₂ (k+1) (by omega) (step ▸ hp)
      rw [step] at surplus
      exact (Nat.lt_irrefl _ (composite_rank (k+1) (k+4) step hp surplus)).elim
  · intro h
    have bound := listed h
    exact ⟨bound.1,(finite_3000 i bound.1 bound.2).mpr h⟩

end OMA.R_oeis_a372975_R1_H2_R1
