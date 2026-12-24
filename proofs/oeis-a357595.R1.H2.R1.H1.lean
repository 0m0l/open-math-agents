import OMAReductions.R_oeis_a357595_R1_H2_R1

-- Step oeis-a357595.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a357595.R1.H2.R1
-- Credit: @vavo

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

namespace JumpBounds

-- A fixed sieve avoiding the small primes has arbitrarily small survivor density.
private lemma sieve (K : ℕ) : ∃ M : ℕ, 0 < M ∧ K * M.totient ≤ M ∧
    ∀ t : ℕ, 0 < t → t ≤ K → M.Coprime t := by
  let f (p : Nat.Primes) : ℝ := 1 / (p.val : ℝ)
  have big : ∃ s : Finset Nat.Primes, (K : ℝ) + (K+1) < ∑ p ∈ s, f p := by
    by_contra! small
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (show 0 ≤ f from fun p => by simp [f]) small)
  obtain ⟨s,hs⟩ := big
  let S := s.filter fun p => K < p.val
  have small : ∑ p ∈ s with ¬ K < p.val, f p ≤ (K : ℝ) + 1 := by
    let T := s.filter fun p => ¬ K < p.val
    have card : T.card ≤ (range (K+1)).card :=
      card_le_card_of_injOn Subtype.val (fun p hp => mem_range.mpr
        (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hp).2)))
        Nat.Primes.coe_nat_injective.injOn
    calc
      _ ≤ ∑ _p ∈ T, (1 : ℝ) := sum_le_sum fun p _ => by
        have h : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
        exact (div_le_self (by norm_num) h)
      _ ≤ _ := by rw [card_range] at card; simp; exact_mod_cast card
  have lower : (K : ℝ) ≤ ∑ p ∈ S, f p := by
    unfold S
    linarith [sum_filter_add_sum_filter_not s (fun p => K < p.val) f]
  let P (u : Finset Nat.Primes) := ∏ p ∈ u, p.val
  have bound (u : Finset Nat.Primes) :
      ((P u).totient : ℝ) * (1 + ∑ p ∈ u, f p) ≤ P u := by
    induction u using Finset.induction_on with
    | empty => simp [P]
    | @insert p u hp ih =>
      have cop : p.val.Coprime (P u) := Nat.Coprime.prod_right fun q hq =>
        p.property.coprime_iff_not_dvd.mpr fun h =>
          hp ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp h) : p = q).symm ▸ hq)
      have hP : P (insert p u) = p.val * P u := prod_insert hp
      have one : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
      have frac : ((p.val : ℝ) - 1) * f p ≤ 1 := by
        unfold f
        rw [← mul_div_assoc, mul_one]
        exact (div_le_iff₀ (by linarith : (0 : ℝ) < p.val)).mpr (by linarith)
      have non : 0 ≤ ∑ q ∈ u, f q := sum_nonneg fun q _ => by unfold f; positivity
      rw [hP, Nat.totient_mul cop, Nat.totient_prime p.property, sum_insert hp]
      push_cast [Nat.cast_sub p.property.one_le]
      have h : ((p.val : ℝ) - 1) * (1 + (f p + ∑ q ∈ u, f q)) ≤
          p.val * (1 + ∑ q ∈ u, f q) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (P u).totient),
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) p.val)]
  refine ⟨P S, prod_pos fun p _ => p.property.pos, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ 1 + ∑ p ∈ S, f p by linarith)
      (Nat.cast_nonneg (α := ℝ) (P S).totient)).trans (bound S)
    rw [mul_comm]
    exact_mod_cast h
  · intro t ht hK
    exact (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_of_lt_prime ht.ne' (lt_of_le_of_lt hK (mem_filter.mp hp).2) p.property).symm).symm

private noncomputable def b (i : ℕ) := (pre i).length + (pre i).getLastD 0
private noncomputable def p (i : ℕ) := (Nat.gcd (a i) (b i)).minFac
private noncomputable def J (i : ℕ) := i + 1 + a i

private lemma greedy {i : ℕ} (hi : 0 < i) :
    (p i).Prime ∧ p i ∣ a i ∧
      ∀ x, 0 < x → x < a i → p i ∣ x → x ∈ pre i ∨ x = b i := by
  obtain ⟨_,pos,len⟩ := inv i
  have ne : pre i ≠ [] := fun h => by simp [h] at len; omega
  have hj : 2 ≤ b i := by
    obtain ⟨l,z,h⟩ := (List.eq_nil_or_concat (pre i)).resolve_left ne
    have hz := pos z (by simp [h])
    unfold b
    rw [len,h]
    simp
    omega
  let S := {x : ℕ | 0 < x ∧ x ∉ pre i ∧ x ≠ b i ∧ 1 < Nat.gcd x (b i)}
  have eq : a i = sInf S := by unfold a OMA.S_oeis_a357595.next; rw [if_neg ne]; rfl
  have mem : a i ∈ S := eq.symm ▸ (show sInf S ∈ S from Nat.sInf_mem (adm_nonempty (pre i) hj))
  have prime : (p i).Prime := Nat.minFac_prime (ne_of_gt mem.2.2.2)
  have div := Nat.minFac_dvd (Nat.gcd (a i) (b i))
  refine ⟨prime, dvd_trans div (Nat.gcd_dvd_left _ _), ?_⟩
  intro x hx hlt hd
  by_contra! hn
  have hg := Nat.dvd_gcd hd (dvd_trans div (Nat.gcd_dvd_right _ _))
  have le : sInf S ≤ x := Nat.sInf_le (show x ∈ S from
    ⟨hx,hn.1,hn.2,prime.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) hg)⟩)
  omega

private lemma prefix_mono {i l : ℕ} (hil : i ≤ l) : pre i ⊆ pre l := by
  induction hil with
  | refl => exact List.Subset.refl _
  | step _ ih => rw [pre_succ]; intro x hx; exact List.mem_append_left _ (ih hx)

private lemma repeat_bound (s : Finset ℕ) (z : ℕ)
    (hs : ∀ i ∈ s, 0 < i ∧ J i = z) : s.card ≤ 2 * (s.image p).card := by
  apply card_le_mul_card_image
  intro q hq
  let t := s.filter fun i => p i = q
  obtain ⟨i,hi,he⟩ := mem_image.mp hq
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  let m := t.min' ht
  have hm := mem_filter.mp (show m ∈ t from min'_mem _ _)
  have mh := hs m hm.1
  have sub : t.image a ⊆ {a m,b m} := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases (show m ≤ j from min'_le _ _ hj).eq_or_lt with rfl | lt
    · simp
    have jh := hs j (mem_filter.mp hj).1
    have less : a j < a m := by unfold J at mh jh; omega
    have d : p m ∣ a j := by rw [hm.2, ← (mem_filter.mp hj).2]; exact (greedy jh.1).2.1
    rcases (greedy mh.1).2.2 _ (a_pos _) less d with h | h
    · exact (a_not_mem j (prefix_mono lt.le h)).elim
    · simp [h]
  have hle := card_le_card sub
  rw [card_image_of_injective _ a_inj] at hle
  exact hle.trans (by simpa using card_insert_le (a m) ({b m} : Finset ℕ))

-- For distinct primes above K the first K positive multiples are disjoint.
private lemma charge (N K : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < i ∧ i < 2*N ∧ K < p i ∧ K * p i < a i) :
    (s.image p).card * (K-1) ≤ 2*N := by
  let pool := (pre (2*N)).toFinset
  let block (q : ℕ) := (Icc 1 K).image fun t => t*q
  let used (q : ℕ) := block q ∩ pool
  have large (q) (hq : q ∈ s.image p) : K-1 ≤ (used q).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨pos,lt,gt,big⟩ := hs i hi
    have sub : block (p i) ⊆ insert (b i) (used (p i)) := by
      intro x hx
      have hx' := hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨tpos,tle⟩ := mem_Icc.mp ht
      have h := (greedy pos).2.2 _ (Nat.mul_pos tpos (by omega : 0 < p i))
        ((Nat.mul_le_mul_right _ tle).trans_lt big) (dvd_mul_left _ _)
      rcases h with h | h
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx',List.mem_toFinset.mpr (prefix_mono lt.le h)⟩)
      · exact mem_insert.mpr (Or.inl h)
    have le := (card_le_card sub).trans (card_insert_le _ _)
    unfold block at le
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < p i) h),
      Nat.card_Icc] at le
    omega
  have dis : Set.PairwiseDisjoint (↑(s.image p)) used := by
    intro q hq r hr ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨u,hu,he⟩ := mem_image.mp (mem_inter.mp hy).1
    have hq' := (greedy (hs i hi).1).1
    have hr' := (greedy (hs j hj).1).1
    have hd : p i ∣ u * p j := he.symm ▸ dvd_mul_left _ _
    rcases hq'.dvd_mul.mp hd with d | d
    · have le := Nat.le_of_dvd (mem_Icc.mp hu).1 d
      exact (hs i hi).2.2.1.not_ge (le.trans (mem_Icc.mp hu).2)
    · exact ne ((Nat.prime_dvd_prime_iff_eq hq' hr').mp d)
  calc
    _ = ∑ _q ∈ s.image p, (K-1) := by simp
    _ ≤ ∑ q ∈ s.image p, (used q).card := sum_le_sum large
    _ = ((s.image p).biUnion used).card := (card_biUnion dis).symm
    _ ≤ pool.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    _ ≤ _ := (List.toFinset_card_le _).trans (inv _).2.2.le

private lemma residue (M N z : ℕ) (hm : 0 < M) (hn : M ≤ N) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < 2*N ∧ J i = z ∧ M.Coprime (a i)) :
    s.card * M ≤ 3*N * M.totient := by
  let t := (range (2*N/M+1)) ×ˢ ((range M).filter M.Coprime)
  have h : s.card ≤ t.card := by
    apply card_le_card_of_injOn (fun i => (i/M, a i % M))
    · intro i hi
      obtain ⟨lt,_,cop⟩ := hs i hi
      have co : M.Coprime (a i % M) := by
        unfold Nat.Coprime at *
        rw [Nat.gcd_comm, ← Nat.gcd_rec]
        exact cop
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),co⟩⟩
    · intro i hi j hj he
      obtain ⟨div,mod⟩ := Prod.mk.inj he
      have eq : i+1+a i = j+1+a j := (hs i hi).2.1.trans (hs j hj).2.1.symm
      have hmod : i % M = j % M :=
        (Nat.ModEq.refl (n := M) 1).add_right_cancel
          ((show a i ≡ a j [MOD M] from mod).add_right_cancel (congrArg (fun x => x % M) eq))
      have h₁ := Nat.div_add_mod i M
      rw [div,hmod, Nat.div_add_mod] at h₁
      exact h₁.symm
  unfold t at h
  rw [card_product,card_range] at h
  change s.card ≤ (2*N/M+1)*M.totient at h
  calc
    _ ≤ (2*N/M+1)*M.totient*M := Nat.mul_le_mul_right _ h
    _ = ((2*N/M)*M + M)*M.totient := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self (2*N) M; omega)

private lemma fiber (N K M z : ℕ) (hk : 2 ≤ K) (hm : 0 < M)
    (sieve_le : K * M.totient ≤ M)
    (co : ∀ t : ℕ, 0 < t → t ≤ K → M.Coprime t)
    (hn : K * (M+K+1) ≤ N) :
    K * ((Ico N (2*N)).filter fun i => J i = z).card ≤ 13*N := by
  let s := (Ico N (2*N)).filter fun i => J i = z
  let small := s.filter fun i => p i ≤ M+K
  let heavy := s.filter fun i => M+K < p i ∧ K * p i < a i
  let light := s.filter fun i => M+K < p i ∧ a i ≤ K * p i
  have size : M+K+1 ≤ N := (Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans hn
  have info (i) (hi : i ∈ s) : 0 < i ∧ J i = z := by
    obtain ⟨h,hz⟩ := mem_filter.mp hi
    have := (mem_Ico.mp h).1
    exact ⟨by omega,hz⟩
  have sm : K * small.card ≤ 2*N := by
    have sub : small.image p ⊆ range (M+K+1) := by
      intro q h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    have c := card_le_card sub
    rw [card_range] at c
    have h := repeat_bound small z (fun i hi => info i (mem_filter.mp hi).1)
    nlinarith [Nat.mul_le_mul_left K (h.trans (Nat.mul_le_mul_left 2 c))]
  have hv : K * heavy.card ≤ 8*N := by
    have h := repeat_bound heavy z (fun i hi => info i (mem_filter.mp hi).1)
    have c := charge N K heavy (by
      intro i hi
      obtain ⟨a₁,a₂,a₃⟩ := mem_filter.mp hi
      exact ⟨(info i a₁).1,(mem_Ico.mp (mem_filter.mp a₁).1).2,by omega,a₃⟩)
    have hk' := Nat.mul_le_mul_left (heavy.image p).card (show K ≤ 2*(K-1) by omega)
    nlinarith [Nat.mul_le_mul_left K h]
  have li : K * light.card ≤ 3*N := by
    have h := residue M N z hm (by omega) light (by
      intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
      obtain ⟨pos,hz⟩ := info i h₁
      refine ⟨(mem_Ico.mp (mem_filter.mp h₁).1).2,hz,?_⟩
      obtain ⟨pr,⟨t,ht⟩,_⟩ := greedy pos
      have cp := (Nat.coprime_of_lt_prime hm.ne' (show M < p i by omega) pr).symm
      rw [ht]
      apply cp.mul_right
      apply co
      · by_contra! le
        have := a_pos i
        rw [show t = 0 by omega,mul_zero] at ht
        omega
      · rw [ht,mul_comm] at h₃
        exact Nat.le_of_mul_le_mul_right h₃ pr.pos)
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith [Nat.mul_le_mul_left K h, Nat.mul_le_mul_left (3*N) sieve_le]
  have sub : s ⊆ small ∪ heavy ∪ light := by
    intro i hi
    simp only [small,heavy,light,mem_union,mem_filter,hi,true_and]
    omega
  have c := card_le_card sub
  have le : s.card ≤ small.card + heavy.card + light.card := by
    have := card_union_le small heavy
    have := card_union_le (small ∪ heavy) light
    omega
  change K*s.card ≤ _
  nlinarith [Nat.mul_le_mul_left K le]

end JumpBounds

open JumpBounds

theorem OMA.solution : OMA.R_oeis_a357595_R1_H2_R1.H1 := by
  intro k hk
  let K := 13*k
  obtain ⟨M,hm,hl,co⟩ := sieve K
  refine ⟨K*(M+K+1),fun N hn => ?_⟩
  let s := Ico N (2*N)
  change k * ((s ×ˢ s).filter fun x => J x.1 = J x.2).card ≤ N^2
  rw [card_filter, sum_product, mul_sum]
  have size : s.card = N := by unfold s; rw [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ _i ∈ s, N := by
      apply sum_le_sum
      intro i _
      have h := fiber N K M (J i) (by unfold K; omega) hm hl co hn
      rw [card_filter] at h
      have swap (y : ℕ) : J i = y ↔ y = J i := eq_comm
      simp only [swap,s]
      unfold K at h
      rw [mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (by decide)
    _ = _ := by simp [size,pow_two]
