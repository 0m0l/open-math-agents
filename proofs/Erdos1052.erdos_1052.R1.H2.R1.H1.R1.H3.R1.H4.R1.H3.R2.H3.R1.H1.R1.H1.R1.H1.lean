import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1_H1_R1
/- References:
   Repository reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1, for the path bound and uniqueness of simple suppliers.
   Repository reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H3.R1, for the forest construction pattern.
-/

/-! Bound the abundance contribution of simple primes by charging each path to its terminal prime. -/

namespace E1052Four
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)

private def wt (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)

private theorem forest {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h7 : n.factorization 7 ≠ 1) (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ∃ L ⊆ P, (∀ p ∈ L, 13 ≤ p ∧ p % 3 = 1 ∧ p.Prime ∧ (p+1).primeFactors ⊆ insert 2 S) ∧
      (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ ∏ p ∈ L, wt p := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have simp_exp (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hS : p ∉ S) : n.factorization p = 1 := by
    by_contra h
    have := fact_pos hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact hS ((hs p).mpr ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have data (p) (hp : p ∈ P) : p.Prime ∧ 13 ≤ p ∧ p % 3 = 1 ∧ p ∉ S := by
    obtain ⟨he,ho⟩ := mem_filter.mp hp
    obtain ⟨h2,hm⟩ := mem_erase.mp he
    have pp := Nat.prime_of_mem_primeFactors hm
    have ex := simp_exp p hm h2 ho
    have h3 := hmod p hm h2 ex
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have ne7 : p ≠ 7 := by rintro rfl; exact h7 ex
    exact ⟨pp, by have := pp.two_le; omega,h3,ho⟩
  have hprime (p) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(data p hp).1,by have := (data p hp).2.1; omega⟩
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have base (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v∈S), v^n.factorization v) : c ∈ S := by
    obtain ⟨v,hv,hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv',hvn⟩ := mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  obtain ⟨g,hg⟩ := exists_child S
  let L := P.filter fun p => g p ∉ P
  have pbound := path_bound g wt _ P rfl (fun p hp => by have := (data p hp).2.1; omega) (by
    intro p hp hc
    have le := two_mul_le (hprime _ hc).1 (hprime _ hc).2 (hprime _ hp).1 (hprime _ hp).2 (hg p).1
    have := (data _ hc).2.1
    omega) (by
    intro p hp q hq hc eq
    obtain ⟨cp,h2⟩ := hprime _ hc
    exact hf.2.2.1 _ cp h2 (data _ hc).2.2.2 p hp q hq (hg p).1 (eq.symm ▸ (hg q).1)) (by
    intro p hp
    have pb : (13:ℚ) ≤ p := by exact_mod_cast (data p hp).2.1
    unfold wt
    apply (le_div_iff₀ (by linarith)).mpr
    have pp : (0:ℚ) < p := by linarith
    field_simp
    nlinarith) (by
    intro p hp hc
    have cb : (13:ℚ) ≤ g p := by exact_mod_cast (data _ hc).2.1
    have pb : (13:ℚ) ≤ p := by exact_mod_cast (data _ hp).2.1
    have le := two_mul_le (hprime _ hc).1 (hprime _ hc).2 (hprime _ hp).1 (hprime _ hp).2 (hg p).1
    have lc : 2 * (g p : ℚ) ≤ (p:ℚ) + 1 := by exact_mod_cast le
    have cpos : (0:ℚ) < g p := by linarith
    have cp : (0:ℚ) < (g p:ℚ) - 1 := by linarith
    have pp : (0:ℚ) < (p:ℚ) - 1 := by linarith
    have hu : wt p ≤ (g p:ℚ) / ((g p:ℚ)-1) := by
      unfold wt
      apply (div_le_div_iff₀ pp cp).mpr
      nlinarith
    calc
      _ ≤ (1+1/(g p:ℚ)) * ((g p:ℚ) / ((g p:ℚ)-1)) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = wt (g p) := by unfold wt; field_simp)
  refine ⟨L,filter_subset _ _,?_,pbound⟩
  intro p hp
  obtain ⟨hpP,hnot⟩ := mem_filter.mp hp
  obtain ⟨pp,pb,pm,_⟩ := data p hpP
  have hg1 : g p = 1 := by
    by_contra e
    obtain ⟨hgp,hg2,hgS⟩ := (hg p).2.2.1 e
    exact hnot (hf.1 _ hgp hg2 hgS p hpP (hg p).1)
  refine ⟨pb,pm,pp,?_⟩
  intro d hd
  obtain ⟨dp,dd,_⟩ := Nat.mem_primeFactors.mp hd
  by_cases d2 : d = 2
  · simp [d2]
  · exact mem_insert_of_mem ((hg p).2.1 hg1 d dp d2 dd)

private theorem geom_le {x : ℚ} (hx : 0 ≤ x) (h : x < 1) (m : ℕ) :
    ∑ i ∈ range m, x^i ≤ 1 / (1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  have eq := geom_sum_mul x m
  have pos := pow_nonneg hx m
  linarith

-- For fixed odd part, the residue modulo three selects the parity of the binary exponent.
private theorem smooth_sum {R L : Finset ℕ} (hR : 2 ∉ R)
    (hb : ∀ b ∈ R, 1 < b)
    (hL : ∀ p ∈ L, 13 ≤ p ∧ p % 3 = 1 ∧ p.Prime ∧ (p+1).primeFactors ⊆ insert 2 R) :
    (∑ p ∈ L, 1 / ((p:ℚ)+1)) ≤ 1/24 + (2/3) * ((∏ b ∈ R, (b:ℚ)/((b:ℚ)-1)) - 1) := by
  classical
  let m := L.sup (fun p => (insert 2 R).sup (fun b => (p+1).factorization b)) + 1
  let k (p : ℕ) := (p+1).factorization 2
  let e (p : ℕ) (b : R) : Fin m := ⟨min ((p+1).factorization b) (m-1), by dsimp [m]; omega⟩
  have hlt (p : ℕ) (hp : p ∈ L) (b : ℕ) (hb : b ∈ insert 2 R) : (p+1).factorization b < m := by
    exact Nat.lt_succ_of_le ((le_sup (f := fun b => (p+1).factorization b) hb).trans (le_sup (f := fun q => (insert 2 R).sup (fun b => (q+1).factorization b)) hp))
  have eval_e (p : ℕ) (hp : p ∈ L) (b : R) : (e p b).val = (p+1).factorization b :=
    min_eq_left (by have := hlt p hp b (mem_insert_of_mem b.property); omega)
  let d (u : R → Fin m) : ℕ := ∏ b : R, (b.val)^((u b).val)
  let W (u : R → Fin m) : ℚ := ∏ b : R, (1/(b.val:ℚ))^((u b).val)
  have hd_pos (u) : 0 < d u := Finset.prod_pos fun b _ => pow_pos (by have := hb b b.property; omega) _
  have hw_eq (u) : W u = 1/(d u:ℚ) := by
    simp [W, d, Nat.cast_prod]
  have hw_nonneg (u) : 0 ≤ W u := by rw [hw_eq]; positivity
  have hm : 0 < m := by dsimp [m]; omega
  letI : NeZero m := ⟨hm.ne'⟩
  have he0 : W 0 = 1 := by simp [W]
  have decomp (p : ℕ) (hp : p ∈ L) : p+1 = 2^k p * d (e p) := by
    calc
      p+1 = ∏ b ∈ (p+1).primeFactors, b^(p+1).factorization b := Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ b ∈ insert 2 R, b^(p+1).factorization b := by
        apply Finset.prod_subset (hL p hp).2.2.2
        intro b _ bh
        have bz : (p+1).factorization b = 0 := by
          by_contra nz
          exact bh ((Nat.support_factorization (p+1)) ▸ Finsupp.mem_support_iff.mpr nz)
        simp [bz]
      _ = _ := by
        rw [prod_insert hR]
        congr 1
        unfold d
        simp_rw [eval_e p hp]
        exact (prod_coe_sort R _).symm
  have hk (p : ℕ) (hp : p∈L) : 1 ≤ k p := by
    obtain ⟨pb,_,pp,_⟩ := hL p hp
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using (show 2 ∣ p+1 by omega))
  let j (p : ℕ) := (k p - 1)/2
  have kin (p : ℕ) (hp : p∈L) : k p = 2*j p+1 ∨ k p = 2*j p+2 := by
    have := hk p hp
    dsimp [j]
    omega
  have parity (i : ℕ) : 2^(2*i+1) % 3 = 2 ∧ 2^(2*i+2) % 3 = 1 := by
    have h4 : (4^i : ℕ) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    constructor
    · rw [pow_add, pow_mul, show (2:ℕ)^2=4 by decide, Nat.mul_mod (4^i) (2^1), h4]; decide
    · rw [pow_add, pow_mul, show (2:ℕ)^2=4 by decide, Nat.mul_mod (4^i) 4, h4]
  have inj (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q ∈ L) (hj : j p = j q) (he : e p = e q) : p = q := by
    have dp := decomp p hp
    have dq := decomp q hq
    have pm := (hL p hp).2.1
    have qm := (hL q hq).2.1
    have par := parity (j q)
    rw [he] at dp
    rcases kin p hp with kp|kp <;> rcases kin q hq with kq|kq <;> rw [kp,hj] at dp <;> rw [kq] at dq
    · omega
    · have ep := congrArg (fun x : ℕ => x % 3) dp
      have eq := congrArg (fun x : ℕ => x % 3) dq
      rw [Nat.mul_mod,par.1] at ep
      rw [Nat.mul_mod,par.2] at eq
      omega
    · have ep := congrArg (fun x : ℕ => x % 3) dp
      have eq := congrArg (fun x : ℕ => x % 3) dq
      rw [Nat.mul_mod,par.2] at ep
      rw [Nat.mul_mod,par.1] at eq
      omega
    · omega
  have weight (p : ℕ) (hp : p∈L) : 1 / ((p:ℚ)+1) ≤ (1/2) * (1/4)^j p * W (e p) := by
    have ec := congrArg (fun x : ℕ => (x:ℚ)) (decomp p hp)
    push_cast at ec
    have kl : 2*j p+1 ≤ k p := by rcases kin p hp with h|h <;> omega
    have pl := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) kl
    rw [ec,hw_eq]
    have hdc : (0:ℚ) < d (e p) := by exact_mod_cast hd_pos _
    calc
      _ ≤ 1 / (2^(2*j p+1) * (d (e p):ℚ)) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right pl hdc.le)
      _ = _ := by rw [pow_add, pow_mul]; norm_num [one_div, mul_inv_rev, mul_comm, mul_left_comm, ← inv_pow]
  have jbig (p : ℕ) (hp : p∈L) (he : e p = 0) : 2 ≤ j p := by
    have d0 : d 0 = 1 := by simp [d]
    have dp := decomp p hp
    rw [he,d0,mul_one] at dp
    have pb := (hL p hp).1
    by_contra h
    have cases : k p = 1 ∨ k p = 2 ∨ k p = 3 ∨ k p = 4 := by have := kin p hp; omega
    rcases cases with hh|hh|hh|hh <;> rw [hh] at dp <;> norm_num at dp <;> have := (hL p hp).2.1 <;> omega
  let box := range m ×ˢ (univ : Finset (R → Fin m))
  let f (p : ℕ) := (if e p = 0 then j p-2 else j p, e p)
  let c (u : R → Fin m) : ℚ := if u = 0 then 1/32 else W u / 2
  let B (x : ℕ × (R → Fin m)) : ℚ := (1/4)^x.1 * c x.2
  have fmem (p : ℕ) (hp : p∈L) : f p ∈ box := by
    have h := hlt p hp 2 (mem_insert_self _ _)
    change k p < m at h
    have hh := kin p hp
    simp only [f,box, mem_product, mem_range, mem_univ, and_true]
    split <;> omega
  have fi : Set.InjOn f L := by
    intro p hp q hq eq
    have he : e p = e q := congrArg Prod.snd eq
    have hj := congrArg Prod.fst eq
    dsimp [f] at hj
    rw [he] at hj
    apply inj p hp q hq _ he
    split at hj
    · have := jbig p hp (he.trans (by assumption : e q = 0))
      have := jbig q hq (by assumption)
      omega
    · exact hj
  have mainBound : (∑ p ∈ L, 1/((p:ℚ)+1)) ≤ ∑ x ∈ box, B x := by
    calc
      _ ≤ ∑ p ∈ L, B (f p) := by
        apply sum_le_sum
        intro p hp
        have h := weight p hp
        by_cases he : e p = 0
        · simp only [B,f,c,he,if_pos rfl]
          rw [he,he0,mul_one,show j p = j p-2+2 by have := jbig p hp he; omega,pow_add] at h
          norm_num at h ⊢
          linarith
        · dsimp only [B,f,c]
          rw [if_neg he, if_neg he]
          linarith only [h, show (1/2:ℚ)*(1/4)^j p*W (e p) = (1/4)^j p*(W (e p)/2) by ring]
      _ = ∑ x ∈ L.image f, B x := (sum_image fi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by simpa only [image_subset_iff] using fmem) (by
        intro x _ _
        apply mul_nonneg (by positivity)
        unfold c
        split <;> positivity [hw_nonneg x.2])
  have total : ∑ u : R → Fin m, W u ≤ ∏ b ∈ R, (b:ℚ)/((b:ℚ)-1) := by
    rw [show (∑ u : R → Fin m, W u) = ∏ b : R, ∑ i : Fin m, (1/(b.val:ℚ))^i.val from (Fintype.prod_sum (fun (b : R) (i : Fin m) => (1/(b.val:ℚ))^i.val)).symm,
      prod_coe_sort R (fun b : ℕ => ∑ i : Fin m, (1/(b:ℚ))^i.val)]
    apply prod_le_prod (fun b _ => sum_nonneg fun _ _ => by positivity)
    intro b bh
    have hl : (1:ℚ) < b := by exact_mod_cast hb b bh
    rw [Fin.sum_univ_eq_sum_range]
    have z := geom_le (x:=1/(b:ℚ)) (by positivity) (by rw [div_lt_one (by positivity)]; exact hl) m
    have eq : (1:ℚ)/(1-1/(b:ℚ)) = (b:ℚ)/((b:ℚ)-1) := by field_simp
    rw [← eq]
    simpa using z
  have splitc : ∑ u : R → Fin m, c u = 1/32 + ((∑ u : R → Fin m,W u)-1)/2 := by
    rw [← add_sum_erase univ c (mem_univ 0), ← add_sum_erase univ W (mem_univ 0),he0]
    simp only [c,if_pos rfl,add_sub_cancel_left]
    congr 1
    rw [sum_div (s := univ.erase (0 : R → Fin m)) (f := W)]
    apply sum_congr rfl
    intro u hu
    simp [ne_of_mem_erase hu]
  apply mainBound.trans
  dsimp only [box]
  rw [sum_product]
  simp_rw [B, ← mul_sum]
  rw [← sum_mul]
  have g := geom_le (x:=1/4) (by norm_num) (by norm_num) m
  have cpos : 0 ≤ ∑ u : R → Fin m, c u := sum_nonneg fun u _ => by unfold c; split <;> positivity [hw_nonneg u]
  have mul := mul_le_mul_of_nonneg_right g cpos
  apply mul.trans
  rw [splitc]
  linarith

private theorem prod_sub_bound (L : Finset ℕ) (b : ℕ → ℚ)
    (hb : ∀ p ∈ L, 0 ≤ b p ∧ b p ≤ 1) :
    1 - ∑ p ∈ L, b p ≤ ∏ p ∈ L, (1 - b p) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert p L hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have bp := hb p (mem_insert_self _ _)
    have bs (x) (hx : x ∈ L) := hb x (mem_insert_of_mem hx)
    have bd := mul_le_mul_of_nonneg_left (ih bs) (sub_nonneg.mpr bp.2)
    have np := mul_nonneg bp.1 (sum_nonneg fun x hx => (bs x hx).1)
    nlinarith

private theorem weight_cap {L : Finset ℕ} (hL : ∀ p ∈ L, 13 ≤ p)
    (hs : (∑ p ∈ L, 1/((p:ℚ)+1)) ≤ 6/25) :
    (∏ p ∈ L, wt p) ≤ (250/187:ℚ)^2 := by
  let b (p : ℕ) : ℚ := (21/20)/((p:ℚ)+1)
  have hb (p) (hp : p ∈ L) : 0 ≤ b p ∧ b p ≤ 1 := by
    have pb : (13:ℚ) ≤ p := by exact_mod_cast hL p hp
    refine ⟨by unfold b; positivity, ?_⟩
    unfold b
    rw [div_le_one (by positivity)]
    linarith
  have hlow : (187/250:ℚ) ≤ ∏ p ∈ L, (1 - b p) := by
    apply le_trans _ (prod_sub_bound L b hb)
    dsimp [b]
    simp_rw [div_eq_mul_inv, one_mul] at hs ⊢
    rw [← mul_sum]
    linarith
  have hpt (p) (hp : p ∈ L) : wt p * (1 - b p)^2 ≤ 1 := by
    have pb : (13:ℚ) ≤ p := by exact_mod_cast hL p hp
    have pos : 0 < (p:ℚ)-1 := by linarith
    have pp : 0 < (p:ℚ)+1 := by positivity
    unfold wt b
    rw [div_mul_eq_mul_div, div_le_one pos]
    have eq : ((p:ℚ)+1)*(1-(21/20)/((p:ℚ)+1))^2 = (p:ℚ)+1-21/10+(21/20)^2/((p:ℚ)+1) := by field_simp; ring
    rw [eq]
    have ee : (21/20:ℚ)^2/((p:ℚ)+1) ≤ 1/10 := by rw [div_le_iff₀ pp]; linarith
    linarith
  have wtpos (p) (hp : p ∈ L) : 0 ≤ wt p := by
    have pb : (13:ℚ) ≤ p := by exact_mod_cast hL p hp
    exact div_nonneg (by positivity) (by linarith)
  have pr : (∏ p ∈ L, wt p) * (∏ p ∈ L, (1-b p))^2 ≤ 1 := by
    calc
      _ = ∏ p ∈ L, wt p * (1-b p)^2 := by rw [prod_mul_distrib, prod_pow]
      _ ≤ ∏ _p ∈ L, (1:ℚ) := prod_le_prod (fun p hp => mul_nonneg (wtpos p hp) (sq_nonneg _)) hpt
      _ = 1 := prod_const_one
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 187/250) hlow 2
  have hm := (mul_le_mul_of_nonneg_left sq (prod_nonneg wtpos)).trans pr
  have cap := (le_div_iff₀ (by norm_num : (0:ℚ)<(187/250)^2)).mpr hm
  norm_num at cap ⊢
  exact cap

private theorem support_cap {R : Finset ℕ} {z : ℕ}
    (hz : z ∈ R) (hzB : 257 ≤ z) (hc : R.card ≤ 3)
    (hr : ∀ r ∈ R, r.Prime ∧ 7 ≤ r) :
    (∏ r ∈ R, (r:ℚ)/((r:ℚ)-1)) ≤ (257/256)*(7/6)*(11/10) := by
  classical
  let f (r : ℕ) : ℚ := (r:ℚ)/((r:ℚ)-1)
  have fcap (r k : ℕ) (hk : 1 < k) (hkr : k ≤ r) : f r ≤ (k:ℚ)/((k:ℚ)-1) := by
    have kb : (1:ℚ)<k := by exact_mod_cast hk
    have rb : (k:ℚ)≤r := by exact_mod_cast hkr
    unfold f
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  change ∏ r ∈ R, f r ≤ _
  rw [← mul_prod_erase R f hz]
  have cz := card_erase_add_one hz
  have rz := fcap z 257 (by decide) hzB
  have hp (r : ℕ) (hr' : r ∈ R.erase z) (h7 : r ≠ 7) : f r ≤ 11/10 := by
    have ⟨rp,rb⟩ := hr r (mem_of_mem_erase hr')
    have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    have rn : r ≠ 9 := by rintro rfl; norm_num at rp
    exact (fcap r 11 (by decide) (by omega)).trans (by norm_num)
  have hf0 (r) (hh : r ∈ R) : 0 ≤ f r := by
    have rb : (7:ℚ) ≤ r := by exact_mod_cast (hr r hh).2
    exact div_nonneg (by positivity) (by linarith)
  have rest : (∏ r ∈ R.erase z, f r) ≤ (7/6)*(11/10) := by
    by_cases hm : 7 ∈ R.erase z
    · rw [← mul_prod_erase _ f hm]
      have cc := card_erase_add_one hm
      have bb := prod_le_prod (s := (R.erase z).erase 7) (g := fun _ => (11/10:ℚ))
        (fun r hr => hf0 r (mem_of_mem_erase (mem_of_mem_erase hr)))
        (fun r hr => hp r (mem_of_mem_erase hr) (ne_of_mem_erase hr))
      rw [prod_const] at bb
      have bc := bb.trans (pow_le_pow_right₀ (by norm_num) (by omega : ((R.erase z).erase 7).card ≤ 1))
      have c7 : f 7 = 7/6 := by norm_num [f]
      rw [c7]
      simpa only [pow_one] using mul_le_mul_of_nonneg_left bc (by norm_num : (0:ℚ) ≤ 7/6)
    · have bb := prod_le_prod (s := R.erase z) (g := fun _ => (11/10:ℚ))
        (fun r hr => hf0 r (mem_of_mem_erase hr)) (fun r hr => hp r hr (by rintro rfl; exact hm hr))
      rw [prod_const] at bb
      exact bb.trans ((pow_le_pow_right₀ (by norm_num) (by omega : (R.erase z).card ≤ 2)).trans (by norm_num))
  have h := mul_le_mul rz rest (prod_nonneg fun r h => hf0 r (mem_of_mem_erase h)) (by positivity)
  nlinarith

end E1052Four

open E1052Four Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2 (two_factor_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1_H1_R1 (factor_le_pow)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro n
  dsimp only
  intro hn S hS _ hcard h3 _ ha hsimple _ _ _ _ hodd h5 hv5 _ h7 _ _ _ hq
  exfalso
  obtain ⟨z,hz,_,hzB,_⟩ := hodd
  obtain ⟨q,_,_,_,_,hqB,_,hno5,_⟩ := hq
  let P := (n.primeFactors.erase 2).filter fun p => p ∉ S
  let R := S.erase 5
  have hn0 := hn.2.ne'
  have zR : z ∈ R := mem_erase.mpr ⟨by omega,hz⟩
  have rc : R.card ≤ 3 := by have := card_erase_add_one h5; dsimp [R]; omega
  have rdata (r) (hr : r ∈ R) : r.Prime ∧ 7 ≤ r := by
    obtain ⟨rp,r2,rd⟩ := (hS r).mp (mem_of_mem_erase hr)
    have r3 : r ≠ 3 := by rintro rfl; exact h3 ((dvd_pow_self 3 (by decide)).trans rd)
    have r5 := ne_of_mem_erase hr
    have ro := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    exact ⟨rp,by have := rp.two_le; dsimp [R] at r5; omega⟩
  obtain ⟨L,hLP,hL,hpath⟩ := forest hn hS h7 hsimple
  have hsub (p) (hp : p ∈ L.erase q) : 13 ≤ p ∧ p % 3 = 1 ∧ p.Prime ∧ (p+1).primeFactors ⊆ insert 2 R := by
    have hl := mem_of_mem_erase hp
    obtain ⟨pb,pm,pp,hs⟩ := hL p hl
    have ⟨he,hnS⟩ := mem_filter.mp (hLP hl)
    have pe : n.factorization p = 1 := by
      have pos := fact_pos (mem_of_mem_erase he)
      by_contra heq
      exact hnS ((hS p).mpr ⟨pp,ne_of_mem_erase he,(pp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
    refine ⟨pb,pm,pp,?_⟩
    intro b hb
    rcases mem_insert.mp (hs hb) with rfl|hbS
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply mem_erase.mpr
      refine ⟨?_,hbS⟩
      rintro rfl
      apply hno5 p (mem_erase.mpr ⟨ne_of_mem_erase hp,mem_erase.mpr ⟨by omega,he⟩⟩)
      rw [pe,pow_one,add_comm]
      exact Nat.dvd_of_mem_primeFactors hb
  have bulk := smooth_sum (R := R) (by intro h; have := (rdata 2 h).2; omega)
    (fun r hr => by have := (rdata r hr).2; omega) hsub
  have sc := support_cap zR hzB rc rdata
  have sumL : (∑ p ∈ L, 1/((p:ℚ)+1)) ≤ 6/25 := by
    by_cases hqL : q ∈ L
    · rw [← add_sum_erase _ _ hqL]
      have hqc : (199:ℚ) ≤ q := by exact_mod_cast hqB
      have qcap : (1:ℚ)/((q:ℚ)+1) ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · rw [erase_eq_of_notMem hqL] at bulk
      linarith
  have hpc := hpath.trans (weight_cap (fun p hp => (hL p hp).1) sumL)
  let f (r : ℕ) : ℚ := 1+1/(r:ℚ)^n.factorization r
  have f0 (r : ℕ) : 0 ≤ f r := by unfold f; positivity
  have rprod : (∏ r ∈ S, f r) ≤ (26/25)*(50/49)^3 := by
    rw [← mul_prod_erase S f h5]
    have hval : f 5 = 26/25 := by simp [f,hv5]; norm_num
    rw [hval]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have cap := prod_le_prod (s := R) (g := fun _ => (50/49:ℚ)) (fun r _ => f0 r) (by
      intro r hr
      have ⟨rp,rb⟩ := rdata r hr
      have exp := (rp.pow_dvd_iff_le_factorization hn0).mp ((hS r).mp (mem_of_mem_erase hr)).2.2
      have b : (7:ℚ) ≤ r := by exact_mod_cast rb
      have t : (49:ℚ) ≤ (r:ℚ)^2 := by nlinarith
      have u := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<49) t
      exact (factor_le_pow r (by omega) exp).trans (by linarith))
    rw [prod_const] at cap
    exact cap.trans (pow_le_pow_right₀ (by norm_num) rc)
  have inside : S ⊆ n.primeFactors.erase 2 := by
    intro r hr
    obtain ⟨rp,r2,rd⟩ := (hS r).mp hr
    exact mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨rp,(dvd_pow_self r (by decide)).trans rd,hn0⟩⟩
  have fs : ((n.primeFactors.erase 2).filter fun r => r ∈ S) = S := by
    ext r
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hr => inside hr)
  have split := prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ S) f
  rw [fs] at split
  have feq : (∏ p ∈ P, f p) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨he,hnS⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase he)
    have pos := fact_pos (mem_of_mem_erase he)
    have pe : n.factorization p = 1 := by
      by_contra hh
      exact hnS ((hS p).mpr ⟨pp,ne_of_mem_erase he,(pp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
    simp [f,pe]
  change (∏ r ∈ S, f r) * ∏ r ∈ P, f r = _ at split
  rw [feq] at split
  have eq := weight_eq hn
  rw [fact2_eq n] at eq
  change (1+1/(2:ℚ)^padicValNat 2 n) * (∏ r ∈ n.primeFactors.erase 2, f r) = 2 at eq
  rw [← split] at eq
  have bcap := two_factor_le (show 125 ≤ padicValNat 2 n by omega)
  have ocap := mul_le_mul rprod hpc (prod_nonneg fun _ _ => by positivity) (by norm_num)
  have cap := mul_le_mul bcap ocap (mul_nonneg (prod_nonneg fun _ _ => f0 _) (prod_nonneg fun _ _ => by positivity)) (by norm_num)
  rw [eq] at cap
  norm_num at cap
