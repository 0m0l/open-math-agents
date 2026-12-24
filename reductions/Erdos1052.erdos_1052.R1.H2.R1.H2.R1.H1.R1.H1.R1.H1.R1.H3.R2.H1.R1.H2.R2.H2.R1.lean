import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2

/- The odd repeated prime 3967 cannot occur in this branch.
The pair normalization and the Euler product bound come from the imported reductions.
We use only the stated hypotheses and a bounded arithmetic certificate. -/

namespace Unitary3967
open Finset OMAWitegTwoSmall
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem from_certificate (q : ℕ) (hp : q.Prime) (lo : 2100 ≤ q) (hi : q < 1000000)
    (h : ∀ p : ℕ, p.Prime → p ∣ q+1 → p ∈ (2 :: 223 :: 607 :: 3967 :: ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ))) : q ∈ ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ) := by
  let band : List ℕ := [7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287]
  let alphabet : List ℕ := 2 :: 223 :: 607 :: 3967 :: band
  let good (m : ℕ) : Bool :=
    decide (m ≤ 2100 ∨ m-1 ∈ band ∨
      ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,181,271] : List ℕ).any
         (fun d => decide (1 < d ∧ d < m-1 ∧ d ∣ m-1)) = true)
  let visit : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true) (fun _ prev m => good m && alphabet.all (fun q =>
      if m*q ≤ 1000000 then prev (m*q) else true))
  have certificate : visit 20 1 = true := by
    dsimp only [visit,good,alphabet,band]
    decide +kernel
  have cover (f m u : ℕ) (hv : visit f m = true) (hu : 0 < u)
      (hf : u < 2^f) (hm : m*u ≤ 1000000)
      (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∈ alphabet) : good (m*u) = true := by
    induction f generalizing m u with
    | zero => simp only [pow_zero] at hf; omega
    | succ f ih =>
      change (good m && alphabet.all (fun q =>
          if m*q ≤ 1000000 then visit f (m*q) else true)) = true at hv
      rw [Bool.and_eq_true] at hv
      by_cases hu1 : u = 1
      · simpa only [hu1, mul_one] using hv.1
      obtain ⟨r, hr, rd⟩ := Nat.exists_prime_and_dvd hu1
      have mem := h r hr rd
      obtain ⟨v, rfl⟩ := rd
      rw [← mul_assoc] at hm ⊢
      have hp := Nat.pos_of_mul_pos_left hu
      have hsmall : m*r ≤ 1000000 := (Nat.le_mul_of_pos_right _ hp).trans hm
      have hn := List.all_eq_true.mp hv.2 r mem
      rw [if_pos hsmall] at hn
      apply ih (m*r) v hn hp _ hm
      · exact fun p pp pd => h p pp (pd.trans (dvd_mul_left v r))
      · rw [pow_succ'] at hf
        have := Nat.mul_le_mul_right v hr.two_le
        omega
  have hc := cover 20 1 (q+1) certificate (by omega) (by norm_num; omega) (by omega) h
  simp only [one_mul, good, Nat.add_sub_cancel, decide_eq_true_eq] at hc
  rcases hc with he|he|he
  · omega
  · exact he
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp he
    have ⟨h1,h2,h3⟩ := of_decide_eq_true hd
    rcases (Nat.dvd_prime hp).mp h3 with h4|h4 <;> omega

theorem exclude31 {n z p : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z) ∧
  2100≤(3967:ℕ) ∧ 3967≤(24989:ℕ) ∧ 54525953≤z ∧
  (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
  (∀ q : ℕ, q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization 3967))
    (hm : p ∈ n.primeFactors) (hne : p ≠ 3967) : ¬31 ∣ (1+p^(n.factorization p)) := by
  have ⟨wp,_,sq⟩ := (m.2.1 3967).mpr (Or.inl rfl)
  have wm := support m wp ((dvd_pow_self 3967 (by decide : 2≠0)).trans sq)
  have hdiv : 3967+1 ∣ 1+3967^(n.factorization 3967) := by
    simpa only [one_pow,Nat.add_comm] using odd.nat_add_dvd_pow_add_pow (x:=3967) (y:=1)
  intro hd
  have hz := m.2.2.2.2.1
  exact collision m hm wm hne (by decide : Nat.Prime 31) (by decide) (by decide)
    (by omega) hd ((by decide : 31 ∣ 3967+1).trans hdiv)

theorem smaller {p q : ℕ} (hp : p.Prime) (hlo : 2100 ≤ p) (hq : q.Prime)
    (hne : q ≠ 2) (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  have cp := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hne)
  have even : 2 ∣ p+1 := by
    have ho := hp.eq_two_or_odd
    omega
  exact Nat.le_of_dvd (by omega) (cp.mul_dvd_of_dvd_of_dvd even hd)

theorem census {n z : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z) ∧
  2100≤(3967:ℕ) ∧ 3967≤(24989:ℕ) ∧ 54525953≤z ∧
  (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
  (∀ q : ℕ, q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization 3967)) (p : ℕ)
    (pm : p ∈ n.primeFactors) (pw : p ≠ 3967) (lo : 2100 ≤ p) (hi : p < 1000000) :
    p ∈ ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hz := m.2.2.2.2.1
    have pp := Nat.prime_of_mem_primeFactors pm
    apply from_certificate p pp lo hi
    intro q qp hd
    by_cases q2 : q = 2
    · simp [q2]
    have hlt := smaller pp lo qp q2 hd
    rw [successor m pp (by omega) pw (by omega) pm] at hd
    have qm := odd_enters m qp q2 (hd.trans (component_dvd m pm))
    have q31 : q ≠ 31 := by
      rintro rfl
      exact exclude31 m odd pm pw hd
    have qbad : q ∉ ([3,5,7,19] : List ℕ) := fun h => saturated m lo pm h hd
    by_cases qlo : 2100 ≤ q
    · by_cases qw : q = 3967
      · simp [qw]
      have hb := ih q (by omega) qm qw qlo (by omega)
      exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 223 (List.mem_cons_of_mem 607
        (List.mem_cons_of_mem 3967 hb)))
    · have opts := m.2.2.2.2.2.2 q qp (Nat.dvd_of_mem_primeFactors qm) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at qbad
      have : q = 223 ∨ q = 607 := by omega
      rcases this with rfl|rfl <;> simp


set_option maxRecDepth 8192 in
theorem base_ok (wp : Nat.Prime 3967) {u : ℕ} (hu : u ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,
   3967,7934,15868,31736,63472,126944,253888,507776] : List ℕ).toFinset) :
    u ≤ 1000000 ∧ u ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ u → q = 2 ∨ q = 3967 := by
  have hc : ∀ b ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,
   3967,7934,15868,31736,63472,126944,253888,507776] : List ℕ).toFinset, b ≤ 1000000 ∧ b ≠ 0 ∧ b ∣ 2^19 * 3967 := by decide
  obtain ⟨h1,h2,h3⟩ := hc u hu
  refine ⟨h1, h2, fun q qp qd => ?_⟩
  rcases qp.dvd_mul.mp (qd.trans h3) with hl|hr
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow hl))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp wp).mp hr)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem smooth_mass (wp : Nat.Prime 3967) {z : ℕ} (zp : z.Prime) (hz : 54525953 ≤ z)
    (Y : Finset ℕ) (hs : ∀ p ∈ Y, 1000000 ≤ p ∧
      ∀ q : ℕ, q.Prime → q ∣ p+1 → q = 2 ∨ q = 3967 ∨ q = z) :
    (∑ p ∈ Y, 1/(p:ℚ)) ≤ 41/10000000 := by
  let N : Finset ℕ := {2,3967,z}
  let V := Y.image (fun p => p+1)
  have hN : ∀ q ∈ N, Nat.Prime q := by
    intro q hq
    simp only [N,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact Nat.prime_two
    · exact wp
    · exact zp
  have hu : ∀ u ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,
   3967,7934,15868,31736,63472,126944,253888,507776] : List ℕ).toFinset ∪ V,
      u ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ u → q ∈ N := by
    intro u hu
    simp only [N,mem_insert,mem_singleton]
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨_,nz,hq⟩ := base_ok wp hu
      exact ⟨nz,fun q qp qd => (hq q qp qd).imp_right Or.inl⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      exact ⟨by omega,(hs p hp).2⟩
  have dis : Disjoint ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,
   3967,7934,15868,31736,63472,126944,253888,507776] : List ℕ).toFinset V := by
    apply Finset.disjoint_left.mpr
    intro a ha hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have := (hs p hp).1
    have := (base_ok wp ha).1
    omega
  have total := smooth_recip N hN _ hu
  have bsum : (∑ u ∈ ([1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,
   3967,7934,15868,31736,63472,126944,253888,507776] : List ℕ).toFinset, 1/(u:ℚ)) = 4160741505/2079850496 := by decide +kernel
  have vsum : (∑ u ∈ V, 1/(u:ℚ)) = ∑ p ∈ Y, 1/((p:ℚ)+1) := by
    dsimp only [V]
    rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
    simp
  have nz1 : (2:ℕ) ∉ ({3967,z}:Finset ℕ) := by simp; omega
  have nz2 : (3967:ℕ) ∉ ({z}:Finset ℕ) := by simp; omega
  rw [sum_union dis,bsum,vsum] at total
  dsimp only [N] at total
  rw [prod_insert nz1, prod_insert nz2, prod_singleton] at total
  norm_num at total
  simp only [← one_div] at total
  have hzr : (54525953:ℚ) ≤ z := by exact_mod_cast hz
  have hfrac : (z:ℚ)/((z:ℚ)-1) ≤ 54525953/54525952 := by
    rw [div_le_iff₀ (by linarith : (0:ℚ)<z-1)]
    linarith
  have mass : (∑ p ∈ Y, 1/(p:ℚ)) ≤ (1000001/1000000) * ∑ p ∈ Y, 1/((p:ℚ)+1) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hr : (1000000:ℚ) ≤ p := by exact_mod_cast (hs p hp).1
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0<(p:ℚ)) (by linarith : 0<(p:ℚ)+1)]
    linarith
  linarith only [total,hfrac,mass]

theorem assigned_bound (T X : Finset ℕ)
    (hT : ∀ p ∈ T, 1000000 ≤ p)
    (hX : ∀ p ∈ X, 1000000 ≤ p)
    (f : ℕ → ℕ) (hf : Set.InjOn f (X : Set ℕ))
    (hm : ∀ p ∈ X, f p ∈ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)) ∪ T ∧ 2 * f p ≤ p+1) :
    (∑ p ∈ X, 1 / (p:ℚ)) ≤ 13/1000000 + (501/1000) * ∑ q ∈ T, 1 / (q:ℚ) := by
  let price (q : ℕ) : ℚ := if q < 1000000 then 1/1000000 else (501/1000)*(1/(q:ℚ))
  have rr : ∀ q ∈ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)), q < 1000000 := by decide +kernel
  have apart : Disjoint (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)) T := Finset.disjoint_left.mpr
    (fun q hq ht => (rr q hq).not_ge (hT _ ht))
  have sm : ∑ q ∈ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)), price q = 13/1000000 := by
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)/1000000) (fun q hq => if_pos (rr q hq))]
    rw [sum_const,show (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)).card = 13 by decide +kernel,nsmul_eq_mul]
    norm_num
  have big : ∑ q ∈ T, price q = 501/1000 * ∑ q ∈ T, 1 / (q:ℚ) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun q hq => if_neg (not_lt.mpr (hT q hq)))
  have sub : X.image f ⊆ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)) ∪ T := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (hm p hp).1
  calc
    _ ≤ ∑ p ∈ X, price (f p) := by
      refine sum_le_sum fun p hp => ?_
      have hp' : (1000000:ℚ) ≤ p := by exact_mod_cast hX p hp
      dsimp only [price]
      split
      · exact one_div_le_one_div_of_le (by norm_num) hp'
      · rename_i hq
        have hq' : (1000000:ℚ) ≤ f p := by exact_mod_cast le_of_not_gt hq
        have he : (2:ℚ) * (f p : ℚ) ≤ p+1 := by exact_mod_cast (hm p hp).2
        rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0<(p:ℚ)) (by linarith : 0<(f p:ℚ))]
        linarith only [he,hp']
    _ = ∑ q ∈ X.image f, price q := (sum_image hf).symm
    _ ≤ ∑ q ∈ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)) ∪ T, price q := sum_le_sum_of_subset_of_nonneg sub
      (by intro i _ _; dsimp only [price]; split <;> positivity)
    _ = _ := by rw [sum_union apart,sm,big]

set_option maxHeartbeats 1600000 in
theorem tail {n z : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z) ∧
  2100≤(3967:ℕ) ∧ 3967≤(24989:ℕ) ∧ 54525953≤z ∧
  (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
  (∀ q : ℕ, q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization 3967))
    (T : Finset ℕ) (hT : ∀ p, p ∈ T ↔ p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 1000000 ≤ p) :
    (∑ p ∈ T, 1 / (p:ℚ)) ≤ 35/1000000 := by
  classical
  let linked (p : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ p+1 ∧ q ≠ 2 ∧ q ≠ 3967 ∧ q ≠ z
  let X := T.filter linked
  have hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 1000000 ≤ p :=
    fun p hp => (hT p).mp (mem_filter.mp hp).1
  have ex : ∀ p ∈ X, ∃ q : ℕ, q.Prime ∧ q ∣ p+1 ∧ q ≠ 2 ∧ q ≠ 3967 ∧ q ≠ z :=
    fun p hp => (mem_filter.mp hp).2
  choose! f hf using ex
  have fi : Set.InjOn f (X : Set ℕ) := by
    intro p hp r hr eq
    obtain ⟨pp,pd,pz,pl⟩ := hx p hp
    obtain ⟨rp,rd,rz,rl⟩ := hx r hr
    have pm := support m pp pd
    have rm := support m rp rd
    obtain ⟨qp,d,q2,qw,qz⟩ := hf p hp
    have d' : f p ∣ r+1 := eq.symm ▸ (hf r hr).2.1
    rw [successor m pp (by omega) (by omega) pz pm] at d
    rw [successor m rp (by omega) (by omega) rz rm] at d'
    exact Classical.byContradiction (fun ne => collision m pm rm ne qp q2 qw qz d d')
  have get : ∀ p ∈ X, f p ∈ (insert 223 (insert 607 ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset)) ∪ T ∧ 2*f p ≤ p+1 := by
    intro p hp
    obtain ⟨pp,pd,pz,pl⟩ := hx p hp
    have pm := support m pp pd
    obtain ⟨qp,d,q2,qw,qz⟩ := hf p hp
    refine ⟨?_,smaller pp (by omega) qp q2 d⟩
    rw [successor m pp (by omega) (by omega) pz pm] at d
    have qm := odd_enters m qp q2 (d.trans (component_dvd m pm))
    have qd := Nat.dvd_of_mem_primeFactors qm
    by_cases g : 1000000 ≤ f p
    · exact mem_union_right _ ((hT _).mpr ⟨qp,qd,qz,g⟩)
    apply mem_union_left
    simp only [mem_insert,List.mem_toFinset]
    by_cases hq : 2100 ≤ f p
    · exact Or.inr (Or.inr (census m odd _ qm qw hq (by omega)))
    · have qbad : f p ∉ ([3,5,7,19] : List ℕ) := fun h => saturated m (by omega) pm h d
      have q31 : f p ≠ 31 := by
        intro eq
        rw [eq] at d
        exact exclude31 m odd pm (by omega) d
      have opts := m.2.2.2.2.2.2 _ qp qd (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at qbad
      have : f p = 223 ∨ f p = 607 := by omega
      exact this.imp_right Or.inl
  have bd := assigned_bound T X (fun p hp => ((hT p).mp hp).2.2.2)
    (fun p hp => (hx p hp).2.2.2) f fi get
  have zp := ((m.2.1 z).mpr (Or.inr rfl)).1
  have du := smooth_mass ((m.2.1 3967).mpr (Or.inl rfl)).1 zp m.2.2.2.2.1 (T.filter fun p => ¬linked p) (by
    intro p hp
    obtain ⟨ht,hl⟩ := mem_filter.mp hp
    refine ⟨((hT p).mp ht).2.2.2, fun q qp qd => ?_⟩
    by_contra! hn
    exact hl ⟨q,qp,qd,hn⟩)
  have total : (∑ p ∈ X, 1/(p:ℚ)) + (∑ p ∈ T.filter (fun p => ¬linked p), 1/(p:ℚ))
      = ∑ p ∈ T, 1/(p:ℚ) := sum_filter_add_sum_filter_not T linked _
  linarith only [bd,du,total]

theorem exact_product {K K' a : ℕ} {P : Finset ℕ}
    (hK : 0 < K) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * K * ∏ p ∈ P, p) :
    ((2^(a:ℕ)+1 : ℚ) / 2^a) * ((K':ℚ)/K) * ∏ p ∈ P, (1+1/(p:ℚ)) = 2 := by
  have eq := congrArg (fun k : ℕ => (k:ℚ)) E
  push_cast at eq
  have pp : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := by
    refine prod_pos fun p hp => ?_
    exact_mod_cast (hP p hp).1.pos
  have dv : (∏ p ∈ P, (1+1/(p:ℚ))) =
      (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp' : (0:ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    rw [add_div,div_self hp'.ne']
  rw [dv, div_mul_div_comm,div_mul_div_comm,eq,div_eq_iff (by positivity),pow_succ]
  ring

theorem repeated_bound {z K K' : ℕ} (hz : 54525953 ≤ z)
    (hk : (K' : ℚ) / K ≤ ∏ q ∈ ({z,3967} : Finset ℕ), (1+1/(q:ℚ)^2)) :
    (K' : ℚ)/K ≤ 1000001/1000000 := by
  have u : z ∉ ({3967}:Finset ℕ) := by simp; omega
  rw [prod_insert u,prod_singleton] at hk
  have low : (54525953:ℚ) ≤ z := by exact_mod_cast hz
  have hb : 1/(z:ℚ)^2 ≤ 1/54525953^2 :=
    one_div_le_one_div_of_le (by norm_num) (by gcongr)
  refine hk.trans ?_
  calc
    _ ≤ (1+1/54525953^2)*(1+1/(3967:ℚ)^2) := by push_cast; gcongr
    _ ≤ _ := by norm_num

theorem absurd_product {a K K' : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (hK : 0 < K) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * K * ∏ p ∈ P, p)
    (rep : (K' : ℚ)/K ≤ 1000001/1000000)
    (sim : (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (8388608/4196191)*(1000000/999558)) :
    False := by
  have bin : ((2:ℚ)^a+1)/2^a ≤ 1048577/1048576 := by
    have lb : (2:ℚ)^20 ≤ (2:ℚ)^a := by gcongr; norm_num
    rw [div_le_iff₀ (by positivity)]
    linarith
  have all : (2:ℚ) < 2 := by
    calc
      (2:ℚ) = _ := (exact_product hK hP E).symm
      _ ≤ (1048577/1048576)*(1000001/1000000)*((8388608/4196191)*(1000000/999558)) :=
        mul_le_mul (mul_le_mul bin rep (by positivity) (by norm_num)) sim
          (by positivity) (by norm_num)
      _ < 2 := by norm_num
  exact (lt_irrefl _) all

set_option maxHeartbeats 1500000 in
theorem simple_bound {n z : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z) ∧
  2100≤(3967:ℕ) ∧ 3967≤(24989:ℕ) ∧ 54525953≤z ∧
  (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
  (∀ q : ℕ, q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization 3967))
    (P : Finset ℕ)
    (mem : ∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ ({z,3967} : Finset ℕ)) :
    (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ (8388608/4196191)*(1000000/999558) := by
  let B := P.filter (fun p => ¬p < 2100)
  let T := B.filter (fun p => ¬p < 1000000)
  have hT : ∀ p, p ∈ T ↔ p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 1000000 ≤ p := by
    intro p
    simp only [T,B,mem_filter,mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨⟨pp,_,pd,hn⟩,_⟩,hi⟩
      exact ⟨pp,pd,by omega,by omega⟩
    · rintro ⟨pp,pd,pz,pl⟩
      exact ⟨⟨⟨pp,by omega,pd,by omega⟩,by omega⟩,by omega⟩
  have sub : B.filter (fun p => p < 1000000) ⊆ ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset := by
    intro p hp
    simp only [B,mem_filter,mem,mem_insert,mem_singleton] at hp
    obtain ⟨⟨⟨pp,_,pd,hn⟩,lo⟩,hi⟩ := hp
    exact List.mem_toFinset.mpr (census m odd p (support m pp pd) (by omega) (by omega) hi)
  have sb : (∑ p ∈ B, 1/(p:ℚ)) ≤ 442/1000000 := by
    have a : (∑ p ∈ ([7933,8191,16381,19423,63463,126943,131071,155383,262111,524221,524287] : List ℕ).toFinset, 1/(p:ℚ)) ≤ 407/1000000 := by decide +kernel
    have b : (∑ p ∈ B.filter (fun p => p < 1000000), 1/(p:ℚ)) ≤ 407/1000000 :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans a
    rw [← sum_filter_add_sum_filter_not B (fun p => p < 1000000)]
    exact (add_le_add b (tail m odd T hT)).trans (by norm_num)
  have big : (∏ p ∈ B, (1 + 1/(p:ℚ))) ≤ 1000000/999558 := by
    have b := one_sub_sum_mul_prod_le B (fun p => 1/(p:ℚ)) (by intros; positivity)
    have d : (1-442/1000000) * (∏ p ∈ B, (1 + 1/(p:ℚ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left sb 1) (by positivity)).trans b
    linarith
  have hsub : P.filter (fun p => p < 2100) ⊆ ({3,5,7,19,31,223,607} : Finset ℕ) := by
    intro p hp
    obtain ⟨ph,pl⟩ := mem_filter.mp hp
    obtain ⟨pp,p2,pd,_⟩ := (mem p).mp ph
    have := m.2.2.2.2.2.2 _ pp pd pl
    simp only [mem_insert,mem_singleton]
    omega
  have hs : (∏ p ∈ P.filter (fun p => p < 2100), (1+1/(p:ℚ))) ≤ 8388608/4196191 := by
    refine (Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans ?_
    decide +kernel
  rw [← prod_filter_mul_prod_filter_not P (fun p => p < 2100)]
  exact mul_le_mul hs big (by positivity) (by norm_num)

theorem eliminate {n z : ℕ} (m : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z) ∧
  2100≤(3967:ℕ) ∧ 3967≤(24989:ℕ) ∧ 54525953≤z ∧
  (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
  (∀ q : ℕ, q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))) (odd : Odd (n.factorization 3967))
    (ha : 20 ≤ padicValNat 2 n) : False := by
  have hS : ∀ p, p ∈ ({z,3967}:Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    intro p
    rw [m.2.1,mem_insert,mem_singleton,or_comm]
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  obtain ⟨K,K',P,hP,hK,_,hk,E,mem⟩ := setup7 m.1 hS h2
  have kp : 0 < K := by
    by_contra! he
    have e : K = 0 := by omega
    have bad := hK 2 Nat.prime_two (by rw [e]; exact dvd_zero _)
    exact ((hS 2).mp bad).2.1 rfl
  exact absurd_product ha kp hP E (repeated_bound m.2.2.2.2.1 hk)
    (simple_bound m odd P mem)

end Unitary3967

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H2_R1
open Finset

/-- The two possible values congruent to one modulo four. -/
def H1 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → Odd (n.factorization w) → (w = 7933 ∨ w = 16381) →
    (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) → a ≤ A

/-- The Mersenne value, for which no odd prime is used by w+1. -/
def H2 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → Odd (n.factorization w) → w = 8191 →
    (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) → a ≤ A

/-- The value whose successor uses up 607. -/
def H3 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → Odd (n.factorization w) → w = 19423 →
    (∀ q,q.Prime → q∣n → 2100≤q → q<w → q∈([3967,7933,8191,16381,19423] : List ℕ)) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n z w t b a S h nsq hS hsize hprod d3 d5 d7 d19 d31 d223 d607 tiny ext excess
    ht hb ha t25 t30 t36 t77 hd hz3 hz wl wh wn wz bal odd hwlist below
  have c : w = 3967 ∨ (w = 7933 ∨ w = 16381) ∨ w = 8191 ∨ w = 19423 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwlist
    rcases hwlist with hw|hw|hw|hw|hw
    · exact Or.inl hw
    · exact Or.inr (Or.inl (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inl (Or.inr hw))
    · exact Or.inr (Or.inr (Or.inr hw))
  rcases c with hw|hw|hw|hw
  · subst w
    have hs : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3967 ∨ q=z := by
      intro q
      rw [← hS]
      simp only [S,mem_insert,mem_singleton,or_comm]
    have hsmall : ∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n := by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact d3
      · exact d5
      · exact d7
      · exact d19
      · exact d31
      · exact d223
      · exact d607
    have high : 20 ≤ a := by
      have bp : 0 < b := by obtain ⟨k,hk⟩ := hb; rw [hk]; exact Nat.succ_pos _
      rw [ha]
      exact le_trans (by decide : 20 ≤ (2:ℕ)^20)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.le_mul_of_pos_right _ bp))
    exact (Unitary3967.eliminate (n:=n) (z:=z) ⟨h,hs,wl,wh,hz,hsmall,tiny⟩ odd high).elim
  · exact (hA n z w t b h nsq hS hsize hprod d3 d5 d7 d19 d31 d223 d607 tiny ext excess
      ht hb ha t25 t30 t36 t77 hd hz3 hz wl wh wn wz bal odd hw below).trans (le_max_left _ _)
  · exact (hB n z w t b h nsq hS hsize hprod d3 d5 d7 d19 d31 d223 d607 tiny ext excess
      ht hb ha t25 t30 t36 t77 hd hz3 hz wl wh wn wz bal odd hw below).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · exact (hC n z w t b h nsq hS hsize hprod d3 d5 d7 d19 d31 d223 d607 tiny ext excess
      ht hb ha t25 t30 t36 t77 hd hz3 hz wl wh wn wz bal odd hw below).trans
      ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H2_R1
