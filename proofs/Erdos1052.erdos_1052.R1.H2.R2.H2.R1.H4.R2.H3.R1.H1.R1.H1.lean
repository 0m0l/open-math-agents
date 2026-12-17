import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1

/-!
Primitive prime factors in nonsquare residue classes modulo five.
-/

-- Uses the product balance from merged reduction Erdos1052.erdos_1052.R1
-- and the residue lemma from its merged R1.H2.R2 reduction; Apache-2.0.

open Finset

private theorem seed_iff (q u : ℕ) (hu : Odd u) :
    q ∣ 4^u+1 ↔ (-4 : ZMod q)^u = 1 := by
  rw [← ZMod.natCast_eq_zero_iff (4^u+1) q]
  push_cast
  rw [hu.neg_pow]
  constructor <;> intro h <;> linear_combination -h

private theorem seed_mono {u v : ℕ} (hu : Odd u) (hv : Odd v) (hd : u ∣ v)
    {q : ℕ} (hq : q ∣ 4^u+1) : q ∣ 4^v+1 := by
  apply (seed_iff q v hv).mpr
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr ((seed_iff q u hu).mp hq)).trans hd)

private theorem seed_mod_four {q u : ℕ} (hq : q.Prime) (hu : Odd u)
    (hd : q ∣ 4^u+1) : q%4=1 := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R2.prime_dvd_two_pow_even_add_one_mod_four
    hq (dvd_mul_right 2 u) (by have := hu.pos; omega)
  simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using hd

private theorem val_lte {q x m : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ x+1) (hm : Odd m) :
    (x^m+1).factorization q = (x+1).factorization q + m.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : ¬ q ∣ x := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  simpa only [Nat.factorization_def _ hq, one_pow] using
    (padicValNat.pow_add_pow (p := q) (x := x) (y := 1) ho hd hx hm)

private theorem layer_order {l q j Q : ℕ} (hl : l.Prime) (ol : Odd l)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ Q)
    (he : (4^(l^j)+1)*Q = 4^(l^(j+1))+1) :
    orderOf (-4 : ZMod q) = l^(j+1) ∧ l < q ∧ ¬ q ∣ 4^(l^j)+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : q ∣ 4^(l^(j+1))+1 := by
    rw [← he]; exact dvd_mul_of_dvd_right hd _
  have h4 := seed_mod_four hq ol.pow hn
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have hprev : ¬ q ∣ 4^(l^j)+1 := by
    intro hp
    have hQ : Q ≠ 0 := by intro h; simp [h] at he
    have hv := val_lte hq oq hp ol
    rw [← pow_mul, ← pow_succ, ← he,
      Nat.factorization_mul (by positivity) hQ, Finsupp.add_apply] at hv
    have hvQ := hq.factorization_pos_of_dvd hQ hd
    have hvl : 0 < l.factorization q := by omega
    have hq_l := (Nat.prime_dvd_prime_iff_eq hq hl).mp (by
      first
      | exact Nat.dvd_of_factorization_pos hvl.ne'
      | exact Nat.dvd_of_factorization_pos hvl)
    subst l
    have hf : ∀ k : ℕ, (4 : ZMod q)^(q^k) = 4 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hz := (ZMod.natCast_eq_zero_iff (4^(q^j)+1) q).mpr hp
    push_cast at hz
    rw [hf j] at hz
    have hz5 : (5 : ZMod q) = 0 := by linear_combination hz
    have hd5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp
      (by exact_mod_cast hz5)
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp hd5)
  have hord : orderOf (-4 : ZMod q) = l^(j+1) := by
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow hl
    · intro h
      exact hprev ((seed_iff q (l^j) ol.pow).mpr
        (orderOf_dvd_iff_pow_eq_one.mp h))
    · exact orderOf_dvd_iff_pow_eq_one.mpr
        ((seed_iff q (l^(j+1)) ol.pow).mp hn)
  have hnz : (-4 : ZMod q) ≠ 0 := by
    intro h
    have hh := (seed_iff q (l^(j+1)) ol.pow).mp hn
    rw [h, zero_pow (pow_ne_zero (j+1) hl.ne_zero)] at hh
    exact zero_ne_one hh
  have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1)
    (ZMod.orderOf_dvd_card_sub_one hnz)
  rw [hord] at hle
  have hlle : l ≤ l^(j+1) := by
    simpa using (Nat.pow_le_pow_right hl.pos (show 1 ≤ j+1 by omega))
  exact ⟨hord, by omega, hprev⟩

private def oddQ (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => oddQ x k + x^(2*k+1)*(x-1)

private theorem oddQ_mul (x k : ℕ) (hx : 1 ≤ x) :
    (x+1)*oddQ x k = x^(2*k+1)+1 := by
  induction k with
  | zero => simp [oddQ]
  | succ k ih =>
    have h : (x+1)*(x-1)+1=x^2 := by
      obtain ⟨a,ha⟩ : ∃ a : ℕ, x=a+1 := ⟨x-1,by omega⟩
      rw [ha]
      simp only [Nat.add_sub_cancel]
      ring
    calc
      (x+1)*oddQ x (k+1) =
          (x+1)*oddQ x k + x^(2*k+1)*((x+1)*(x-1)) := by
        rw [oddQ]
        ring
      _ = x^(2*k+1)*((x+1)*(x-1)+1)+1 := by
        rw [ih]
        ring
      _ = x^(2*(k+1)+1)+1 := by
        rw [h, ← pow_add, show 2*k+1+2=2*(k+1)+1 by omega]

private theorem oddQ_at_neg_one {m x : ℕ} (hx : 1 ≤ x)
    (h : (x : ZMod m) = -1) (k : ℕ) :
    (oddQ x k : ZMod m) = (2*k+1 : ℕ) := by
  induction k with
  | zero => simp [oddQ]
  | succ k ih =>
    rw [oddQ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hx, ih, h]
    rw [(show Odd (2*k+1) by exact ⟨k,rfl⟩).neg_one_pow]
    push_cast
    ring

private theorem square_five (a : ℕ) :
    IsSquare (a : ZMod 5) ↔ ¬ (a%5=2 ∨ a%5=3) := by
  have h : ∀ i : Fin 5,
      IsSquare (i.val : ZMod 5) ↔ ¬ (i.val=2 ∨ i.val=3) := by
    change ∀ i : Fin 5,
      (∃ r : ZMod 5, (i.val : ZMod 5) = r*r) ↔
        ¬ (i.val=2 ∨ i.val=3)
    decide
  have hr := h ⟨a%5, Nat.mod_lt _ (by decide)⟩
  simpa using hr

private theorem nonsquare_factor {Q : ℕ} (h : ¬ IsSquare (Q : ZMod 5)) :
    ∃ q ∈ Q.primeFactors, (q%5=2 ∨ q%5=3) ∧
      Odd (Q.factorization q) := by
  classical
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact h (by simp)
  by_contra hn
  apply h
  have hs : IsSquare
      (∏ q ∈ Q.primeFactors, (q : ZMod 5)^Q.factorization q) := by
    apply Finset.isSquare_prod
    intro q hq
    by_cases hbad : q%5=2 ∨ q%5=3
    · have hno : ¬ Odd (Q.factorization q) :=
        fun ho => hn ⟨q,hq,hbad,ho⟩
      have hev : Even (Q.factorization q) := by
        simp only [Nat.odd_iff] at hno
        exact Nat.even_iff.mpr (by omega)
      exact hev.isSquare_pow _
    · exact ((square_five q).mpr hbad).pow _
  have hp := congrArg (fun a : ℕ => (a : ZMod 5))
    (Nat.prod_primeFactors_pow_factorization hQ)
  push_cast at hp
  rwa [← hp] at hs

private theorem val_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    n.factorization q =
      ∑ r ∈ n.primeFactors, (1+r^n.factorization r).factorization q := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hh := congrArg (fun a : ℕ => a.factorization q) h
  have hnd : ¬q ∣ 2 :=
    fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  rw [Nat.factorization_prod (fun r _ => by positivity),
    Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hh
  exact hh.symm

private theorem five_source_zero {q e : ℕ} (hq : q.Prime) (h4 : q%4=1)
    (h5 : q%5=2 ∨ q%5=3) (he : Odd e) : ¬ q ∣ 1+5^e := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnon : ¬ IsSquare (5 : ZMod q) := by
    have hrec : IsSquare (5 : ZMod q) ↔ IsSquare (q : ZMod 5) := by
      simpa only [Nat.cast_ofNat] using
        (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
          (p := q) (q := 5) h4 (by decide : (5:ℕ) ≠ 2))
    exact fun hs => (square_five q).mp (hrec.mp hs) h5
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1+5^e) q).mpr hd
  push_cast at hz
  obtain ⟨a,ha⟩ := he
  have hneg : IsSquare (-1 : ZMod q) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  obtain ⟨b,hb⟩ := hneg
  have hpow : (5 : ZMod q)^e = -1 := by linear_combination hz
  have h5nz : (5 : ZMod q) ≠ 0 := by
    intro hzero
    rw [hzero,zero_pow (by omega : e ≠ 0)] at hpow
    exact neg_ne_zero.mpr one_ne_zero hpow.symm
  apply hnon
  refine ⟨b / (5 : ZMod q)^a, ?_⟩
  rw [ha,pow_succ,show 2*a=a+a by omega,pow_add] at hpow
  have hnz : (5 : ZMod q)^a ≠ 0 := pow_ne_zero a h5nz
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hnz hnz)).2
  rw [mul_comm (5 : ZMod q)]
  exact hpow.trans hb

private theorem layer_witness {t l j : ℕ} (ht : Odd t) (hl : l.Prime)
    (hld : l ∣ t) (h5 : l%5=2 ∨ l%5=3) (hj : j < t.factorization l) :
    ∃ q : ℕ, q.Prime ∧ (q%5=2 ∨ q%5=3) ∧
      orderOf (-4 : ZMod q) = l^(j+1) ∧ l<q ∧ q ∣ 4^t+1 ∧
      (q ∣ t ∨ Odd ((4^t+1).factorization q)) := by
  have ol := ht.of_dvd_nat hld
  have ol' := ol
  obtain ⟨k,hk⟩ := ol'
  let x := 4^(l^j)
  let Q := oddQ x k
  have hx : 1 ≤ x := by
    dsimp [x]
    exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4 : ℕ)) _)
  have he : (4^(l^j)+1)*Q = 4^(l^(j+1))+1 := by
    have h := oddQ_mul x k hx
    rw [← hk] at h
    change (4^(l^j)+1)*Q = (4^(l^j))^l+1 at h
    rwa [← pow_mul, ← pow_succ] at h
  have hx5 : (x : ZMod 5) = -1 := by
    dsimp [x]
    push_cast
    rw [show (4 : ZMod 5) = -1 by decide,
      (show Odd (l^j) from ol.pow).neg_one_pow]
  have hQ5 : (Q : ZMod 5) = (l : ZMod 5) := by
    dsimp [Q]
    rw [oddQ_at_neg_one hx hx5, ← hk]
  obtain ⟨q,hq,hq5,hqodd⟩ := nonsquare_factor (Q:=Q) (by
    rw [hQ5]
    exact fun hs => (square_five l).mp hs h5)
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqne5 : q ≠ 5 := by omega
  obtain ⟨ho,hlt,hprev⟩ :=
    layer_order hl ol hqp hqne5 (Nat.dvd_of_mem_primeFactors hq) he
  have hd : l^(j+1) ∣ t :=
    (hl.pow_dvd_iff_le_factorization ht.pos.ne').mpr (by omega)
  have hs : q ∣ 4^(l^(j+1))+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
  have hst := seed_mono ol.pow ht hd hs
  refine ⟨q,hqp,hq5,ho,hlt,hst,?_⟩
  by_cases hqt : q ∣ t
  · exact Or.inl hqt
  · right
    obtain ⟨m,hm⟩ := hd
    have hmd : m ∣ t := ⟨l^(j+1),by simpa [mul_comm] using hm⟩
    have hmo := ht.of_dvd_nat hmd
    have hqm : ¬q ∣ m := fun h => hqt (h.trans hmd)
    have h4 := seed_mod_four hqp ht hst
    have hv := val_lte hqp (Nat.odd_iff.mpr (by omega)) hs hmo
    rw [← pow_mul, ← hm, Nat.factorization_eq_zero_of_not_dvd hqm,
      add_zero] at hv
    rw [← he, Nat.factorization_mul (by positivity) (by
      intro h; simp [h] at he), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hprev, zero_add] at hv
    exact hv.symm ▸ hqodd

private theorem power_layer_inj {l r i j : ℕ} (hl : l.Prime) (hr : r.Prime)
    (he : l^(i+1)=r^(j+1)) : l=r ∧ i=j := by
  have h := congrArg Nat.primeFactors he
  rw [Nat.primeFactors_prime_pow (by omega) hl,
    Nat.primeFactors_prime_pow (by omega) hr] at h
  have hlr := Finset.singleton_inj.mp h
  subst r
  have h := congrArg (fun a : ℕ => a.factorization l) he
  simp only [hl.factorization_pow,Finsupp.single_eq_same] at h
  exact ⟨rfl, by omega⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1.H1 := by
  classical
  intro n t hn ha ht h5o
  let P := t.primeFactors.filter (fun l => l%5=2 ∨ l%5=3)
  let G := n.primeFactors.filter (fun p =>
    (p%20=13 ∨ p%20=17) ∧ p∣4^t+1 ∧ (Odd (n.factorization p) ∨
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠5 ∧ r≠p ∧
        Odd ((1+r^n.factorization r).factorization p)))
  change P.Nonempty → (∑ l∈P,t.factorization l)+1 ≤ P.card+G.card
  intro hpne
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,ha]
    exact Nat.mul_ne_zero (by decide) ht.pos.ne'
  let I := P.sigma (fun l => range (t.factorization l))
  have hw : ∀ z : {z // z ∈ I}, ∃ q : ℕ, q.Prime ∧
      (q%5=2 ∨ q%5=3) ∧
      orderOf (-4 : ZMod q) = z.val.1^(z.val.2+1) ∧
      z.val.1<q ∧ q ∣ 4^t+1 ∧
      (q ∣ t ∨ Odd ((4^t+1).factorization q)) := by
    intro z
    obtain ⟨hz1,hz2⟩ := Finset.mem_sigma.mp z.property
    obtain ⟨hl,hmod⟩ := Finset.mem_filter.mp hz1
    exact layer_witness ht (Nat.prime_of_mem_primeFactors hl)
      (Nat.dvd_of_mem_primeFactors hl) hmod (Finset.mem_range.mp hz2)
  choose f hf using hw
  have hinj : Function.Injective f := by
    intro a b hab
    have ha1 := (Finset.mem_filter.mp
      (Finset.mem_sigma.mp a.property).1).1
    have hb1 := (Finset.mem_filter.mp
      (Finset.mem_sigma.mp b.property).1).1
    have he : a.val.1^(a.val.2+1) = b.val.1^(b.val.2+1) :=
      (hf a).2.2.1.symm.trans
        ((congrArg (fun q : ℕ => orderOf (-4 : ZMod q)) hab).trans
          (hf b).2.2.1)
    obtain ⟨h1,h2⟩ := power_layer_inj
      (Nat.prime_of_mem_primeFactors ha1)
      (Nat.prime_of_mem_primeFactors hb1) he
    apply Subtype.ext
    rcases a with ⟨⟨l,i⟩,h⟩
    rcases b with ⟨⟨r,j⟩,h'⟩
    dsimp at h1 h2
    subst r
    subst j
    rfl
  let J := I.attach.image f
  have hcJ : J.card = ∑ l∈P,t.factorization l := by
    dsimp [J,I]
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_attach,Finset.card_sigma]
    simp
  let m := P.min' hpne
  have hm : m ∈ P := Finset.min'_mem P hpne
  have hsub : J ⊆ P.erase m ∪ G := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hq,hq5,_,hlt,hs,hpar⟩ := hf z
    have h4 := seed_mod_four hq ht hs
    have hq2 : f z ≠ 2 := by omega
    have hqne5 : f z ≠ 5 := by omega
    have hmle := Finset.min'_le P z.val.1
      (Finset.mem_sigma.mp z.property).1
    by_cases hqt : f z ∣ t
    · apply Finset.mem_union_left
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq,hqt,ht.pos.ne'⟩,hq5⟩⟩
    · apply Finset.mem_union_right
      have hvodd := hpar.resolve_left hqt
      have hb := val_balance hn hq hq2
      have hseed : (1+2^n.factorization 2).factorization (f z) =
          (4^t+1).factorization (f z) := by
        rw [ha,pow_mul,add_comm] <;> norm_num
      have hpos : 0 < n.factorization (f z) := by
        have hsle := Finset.single_le_sum
          (f:=fun r => (1+r^n.factorization r).factorization (f z))
          (fun _ _ => Nat.zero_le _) h2mem
        rw [← hb,hseed] at hsle
        exact hvodd.pos.trans_le hsle
      have hqmem : f z ∈ n.primeFactors := by
        rw [← Nat.support_factorization,Finsupp.mem_support_iff]
        omega
      refine Finset.mem_filter.mpr ⟨hqmem,by omega,hs,?_⟩
      by_cases ho : Odd (n.factorization (f z))
      · exact Or.inl ho
      · right
        by_contra hx
        have heven : Even (∑ r ∈ n.primeFactors.erase 2,
            (1+r^n.factorization r).factorization (f z)) := by
          apply Finset.even_sum
          intro r hr
          obtain ⟨hr2,hrm⟩ := Finset.mem_erase.mp hr
          by_cases h5 : r=5
          · subst r
            rw [Nat.factorization_eq_zero_of_not_dvd
              (five_source_zero hq h4 hq5 h5o)]
            exact ⟨0,rfl⟩
          by_cases hqeq : r=f z
          · subst r
            have hnd : ¬ f z ∣ 1+(f z)^n.factorization (f z) := by
              intro hd
              have hd' : f z ∣ (f z)^n.factorization (f z) :=
                dvd_pow_self _ hpos.ne'
              exact hq.not_dvd_one ((Nat.dvd_add_left hd').mp hd)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd]
            exact ⟨0,rfl⟩
          · have hno : ¬ Odd
                ((1+r^n.factorization r).factorization (f z)) :=
              fun h => hx ⟨r,hrm,hr2,h5,hqeq,h⟩
            simp only [Nat.odd_iff] at hno
            exact Nat.even_iff.mpr (by omega)
        have hsplit := Finset.sum_erase_add n.primeFactors
          (fun r => (1+r^n.factorization r).factorization (f z)) h2mem
        rw [← hb,hseed] at hsplit
        have hodd := heven.add_odd hvodd
        rw [hsplit] at hodd
        exact ho hodd
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hcJ,Finset.card_erase_of_mem hm] at hc
  have hpos := Finset.card_pos.mpr hpne
  omega
