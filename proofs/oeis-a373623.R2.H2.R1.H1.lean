import OMAReductions.R_oeis_a373623_R2_H2_R1

/-!
A bound on the position of an even integer in OEIS A373623.
The split by controlling primes follows the suggestion in the parent reduction.
For a value above 8M, a full interval of odd multiples has already appeared.
We bound their overlaps by counting common multiples, then use Cauchy–Schwarz.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

namespace A373623Bound

private theorem incidence (O P : Finset ℕ) (A : ℕ → Finset ℕ)
    (ha : ∀ p ∈ P, A p ⊆ O) :
    (∑ p ∈ P, (A p).card) ^ 2 ≤
      O.card * ∑ p ∈ P, ∑ q ∈ P, (A p ∩ A q).card := by
  let f (y p : ℕ) : ℕ := if y ∈ A p then 1 else 0
  have one (p : ℕ) (hp : p ∈ P) : ∑ y ∈ O, f y p = (A p).card := by
    have h : O.filter (· ∈ A p) = A p := filter_mem_eq_inter .. |>.trans
      (inter_eq_right.mpr (ha p hp))
    simp only [f, sum_boole, h, Nat.cast_id]
  have two (p q : ℕ) (hp : p ∈ P) :
      ∑ y ∈ O, f y p * f y q = (A p ∩ A q).card := by
    have h : O.filter (· ∈ A p ∩ A q) = A p ∩ A q := by
      rw [filter_mem_eq_inter, inter_eq_right.mpr]
      exact inter_subset_left.trans (ha p hp)
    rw [← h, card_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ A p <;> simp [f, hy]
  have hsum : ∑ y ∈ O, ∑ p ∈ P, f y p = ∑ p ∈ P, (A p).card := by
    rw [sum_comm]
    exact sum_congr rfl one
  have hsquare : ∑ y ∈ O, (∑ p ∈ P, f y p)^2 =
      ∑ p ∈ P, ∑ q ∈ P, (A p ∩ A q).card := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    simpa only [mul_comm] using two p q hp
  have h := sum_mul_sq_le_sq_mul_sq O (fun _ => 1) (fun y => ∑ p ∈ P, f y p)
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.cast_id, mul_one, hsum, hsquare] using h

private theorem overlap_bound {M : ℕ} (hm : 0 < M)
    (O P : Finset ℕ) (A : ℕ → Finset ℕ) (ho : O.card ≤ M)
    (ha : ∀ p ∈ P, A p ⊆ O)
    (hover : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (8*M+1) * (A p ∩ A q).card ≤ 4 * (A p).card * (A q).card) :
    ∑ p ∈ P, (A p).card < 2*M := by
  let B := 8*M+1
  let S := ∑ p ∈ P, (A p).card
  let T := ∑ p ∈ P, ∑ q ∈ P, (A p ∩ A q).card
  have h1 : S^2 ≤ M*T := (incidence O P A ha).trans (Nat.mul_le_mul_right _ ho)
  have h2 : B*T ≤ B*S + 4*S*S := by
    have row (p : ℕ) (hp : p ∈ P) :
        B * ∑ q ∈ P, (A p ∩ A q).card ≤ B * (A p).card + 4 * (A p).card * S := by
      calc
        _ ≤ ∑ q ∈ P, ((if q = p then B * (A q).card else 0) +
              4 * (A p).card * (A q).card) := by
          rw [mul_sum]
          refine sum_le_sum fun q hq => ?_
          by_cases h : p = q
          · subst q
            simp
          · simpa only [if_neg (Ne.symm h), zero_add] using hover p hp q hq h
        _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos hp, ← mul_sum]
    calc
      _ ≤ ∑ p ∈ P, (B * (A p).card + 4 * (A p).card * S) := by
        unfold T
        rw [mul_sum]
        exact sum_le_sum row
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  have h3 : (8*M+1)*S^2 ≤ M*((8*M+1)*S + 4*S*S) := calc
    _ ≤ B*(M*T) := Nat.mul_le_mul_left _ h1
    _ = M*(B*T) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h2
  change S < 2*M
  by_contra! h
  have hs : 0 < S := by omega
  have h4 : (4*M+1)*S ≤ M*(8*M+1) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    nlinarith only [h3]
  nlinarith only [h4, Nat.mul_le_mul_left (4*M+1) h, hm]

private def block (p k : ℕ) : Finset ℕ :=
  (range k).image fun i => (2*i+1)*p

private theorem block_card (p k : ℕ) (hp : 0 < p) : (block p k).card = k := by
  unfold block
  rw [card_image_of_injective, card_range]
  intro i j h
  have := Nat.mul_right_cancel hp h
  omega

private theorem block_inter {p q k l B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hql : B ≤ 2*l*q) :
    B * (block p k ∩ block q l).card ≤ 4 * (block p k).card * (block q l).card := by
  let X := block p k ∩ block q l
  have pq := Nat.mul_pos hp.pos hq.pos
  have fact (y : ℕ) (hy : y ∈ X) : p*q ∣ y ∧ 0 < y ∧ y ≤ 2*k*p := by
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hy
    obtain ⟨i, hi, hi'⟩ := mem_image.mp h₁
    obtain ⟨j, _, hj'⟩ := mem_image.mp h₂
    have hid := mem_range.mp hi
    refine ⟨((Nat.coprime_primes hp hq).2 hne).mul_dvd_of_dvd_of_dvd
      (hi' ▸ dvd_mul_left p (2*i+1)) (hj' ▸ dvd_mul_left q (2*j+1)), ?_⟩
    rw [← hi']
    exact ⟨Nat.mul_pos (by omega) hp.pos, Nat.mul_le_mul_right _ (by omega)⟩
  have hc : X.card ≤ (Icc 1 (2*k*p/(p*q))).card := by
    apply card_le_card_of_injOn fun y => y/(p*q)
    · intro y hy
      obtain ⟨hd, hy0, hy1⟩ := fact y hy
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hy0 hd) pq, Nat.div_le_div_right hy1⟩
    · intro y hy z hz h
      have e := congrArg (fun u => p*q*u) h
      simpa only [Nat.mul_div_cancel' (fact y hy).1, Nat.mul_div_cancel' (fact z hz).1] using e
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have h := (Nat.le_div_iff_mul_le pq).mp hc
  rw [block_card p k hp.pos, block_card q l hq.pos]
  apply Nat.le_of_mul_le_mul_right _ pq
  calc
    _ = B * (X.card * (p*q)) := mul_assoc _ _ _
    _ ≤ (2*l*q)*(2*k*p) := Nat.mul_le_mul hql h
    _ = _ := by ring

/-- A controlling prime for a large value forces all smaller odd multiples into O. -/
private theorem count_large {M : ℕ} (hm : 0 < M) (O E : Finset ℕ) (ho : O.card ≤ M)
    (he : ∀ x ∈ E, 8*M < x ∧ ∃ p : ℕ, p.Prime ∧
      ∃ k : ℕ, x = 2*k*p ∧ block p k ⊆ O) :
    E.card < 2*M := by
  choose! f hf using fun x hx => (he x hx).2
  let P := E.image f
  let F (p : ℕ) := E.filter fun x => f x = p
  have peak : ∀ p ∈ P, ∃ k, p.Prime ∧ 8*M+1 ≤ 2*k*p ∧
      block p k ⊆ O ∧ (F p).card ≤ k := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    have hn : (F (f u)).Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
    let z := (F (f u)).max' hn
    obtain ⟨hz, heq⟩ := mem_filter.mp (max'_mem _ hn)
    have hz' := hf z hz
    rw [heq] at hz'
    obtain ⟨hprime, k, hk, hb⟩ := hz'
    refine ⟨k, hprime, hk ▸ (he z hz).1, hb, ?_⟩
    let T := (range k).image fun i => 2*(i+1)*f u
    have sub : F (f u) ⊆ T := by
      intro x hx
      obtain ⟨hx', hfx⟩ := mem_filter.mp hx
      have hxz : x ≤ z := le_max' _ x hx
      obtain ⟨j, hj, _⟩ := (hf x hx').2
      rw [hfx] at hj
      have hj0 : 0 < j := by
        have hx0 := (he x hx').1
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hj
        omega
      rw [hj, hk] at hxz
      have := Nat.le_of_mul_le_mul_right hxz hprime.pos
      refine mem_image.mpr ⟨j-1, mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hj0, ← hj]
    exact (card_le_card sub).trans (card_image_le.trans (card_range k).le)
  choose! K hK using peak
  let A (p : ℕ) := block p (K p)
  have h := overlap_bound hm O P A ho (fun p hp => (hK p hp).2.2.1)
    (fun p hp q hq hn => block_inter (hK p hp).1 (hK q hq).1 hn (hK q hq).2.1)
  have hsum : ∑ p ∈ P, (F p).card = E.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun x hx => mem_image_of_mem f hx
  rw [← hsum]
  refine lt_of_le_of_lt (sum_le_sum fun p hp => ?_) h
  unfold A
  rw [block_card _ _ (hK p hp).1.pos]
  exact (hK p hp).2.2.2

private noncomputable abbrev v (j : ℕ) := (terms j).headD 0

private theorem after_odd {m K j : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (miss : m ∉ terms K) (hj : j < K) (ho : Odd (v j)) : v (j+1) < m := by
  have ht := (invariant j).2.2
  change v j % 2 ≠ _ at ht
  have h2 : 2 ∣ target (terms j) := by
    have := Nat.odd_iff.mp ho
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hgd := Nat.dvd_gcd (even_iff_two_dvd.mp hm) h2
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (show 0 < m by omega)) hgd
  have hfree : m ∉ terms j := by
    intro h
    rcases mem_terms.mp h with h | h | ⟨i, hi, he⟩
    · omega
    · omega
    exact miss (mem_terms.mpr (Or.inr (Or.inr ⟨i, by omega, he⟩)))
  have hle : v (j+1) ≤ m := (selected j).2 ⟨by omega, hfree, hg⟩
  exact lt_of_le_of_ne hle fun h => miss (h ▸ past hj)

private theorem odd_count {m K : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (miss : m ∉ terms K) :
    (((range (K+1)).image v).filter Odd).card ≤ m-2 := by
  let J := (range K).filter fun j => Odd (v j)
  have bound : J.card ≤ (Icc 3 (m-1)).card := by
    apply card_le_card_of_injOn (fun j => v (j+1))
    · intro j hj
      obtain ⟨hr, ho⟩ := mem_filter.mp hj
      have h := after_odd hm hm4 miss (mem_range.mp hr) ho
      have h3 : 2 < v (j+1) := head_gt_two _
      exact mem_Icc.mpr ⟨h3, Nat.le_pred_of_lt h⟩
    · intro i _ j _ h
      exact Nat.succ.inj (v_inj h)
  have sub : ((range (K+1)).image v).filter Odd ⊆ insert (v K) (J.image v) := by
    intro x hx
    obtain ⟨hh, ho⟩ := mem_filter.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hh
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.mp hj)) with rfl | h
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_image_of_mem v (mem_filter.mpr ⟨mem_range.mpr h, ho⟩))
  rw [Nat.card_Icc] at bound
  have b := (card_le_card sub).trans (card_insert_le ..)
  have b' : (J.image v).card ≤ J.card := card_image_le
  omega

private theorem controlling_prime {m K j : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (miss : m ∉ terms K) (hj : j < K)
    (he : Even (v (j+1))) (hbig : 8*(m-2) < v (j+1)) :
    ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, v (j+1) = 2*k*p ∧
      block p k ⊆ ((range (K+1)).image v).filter Odd := by
  have hprev : ¬ Odd (v j) := by
    intro h
    have := after_odd hm hm4 miss hj h
    omega
  have ht : ¬ 2 ∣ target (terms j) := by
    have h := (invariant j).2.2
    change v j % 2 ≠ _ at h
    rw [Nat.odd_iff] at hprev
    intro d
    have := Nat.mod_eq_zero_of_dvd d
    omega
  have hg : 1 < (v (j+1)).gcd (target (terms j)) := (selected j).1.2.2
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hpx : p ∣ v (j+1) := hd.trans (Nat.gcd_dvd_left ..)
  have hpt : p ∣ target (terms j) := hd.trans (Nat.gcd_dvd_right ..)
  have hodd := hp.odd_of_ne_two (fun h => ht (h ▸ hpt))
  obtain ⟨d, hd⟩ := hpx
  rw [hd, Nat.even_mul] at he
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (he.resolve_left (Nat.not_even_iff_odd.mpr hodd))
  have heq : v (j+1) = 2*k*p := by rw [hd,hk,mul_comm p]
  refine ⟨p, hp, k, heq, ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have hpos : 0 < 2*i+1 := by omega
  have hy0 := Nat.mul_pos hpos hp.pos
  have hyp : p ∣ (2*i+1)*p := dvd_mul_left _ _
  have hge := Nat.le_of_dvd hy0 hyp
  have hyodd : Odd ((2*i+1)*p) := (show Odd (2*i+1) by exact ⟨i,rfl⟩).mul hodd
  have hmem : (2*i+1)*p ∈ terms j := by
    by_contra hn
    have hg' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hy0) (Nat.dvd_gcd hyp hpt)
    have hle : v (j+1) ≤ (2*i+1)*p := (selected j).2 ⟨hy0, hn, hp.one_lt.trans_le hg'⟩
    rw [heq] at hle
    have := Nat.le_of_mul_le_mul_right hle hp.pos
    omega
  refine mem_filter.mpr ⟨?_, hyodd⟩
  have h₂ := hp.one_lt
  have h₃ := Nat.odd_iff.mp hyodd
  rcases mem_terms.mp hmem with h | h | ⟨a, ha, eq⟩
  · omega
  · omega
  exact mem_image.mpr ⟨a, mem_range.mpr (by omega), eq⟩

private theorem prefix_bound {m K : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (miss : m ∉ terms K) : K+1 < 7*(m-2)-1 := by
  let M := m-2
  let V := (range (K+1)).image v
  let O := V.filter Odd
  let E := V.filter (fun x => Even x ∧ 8*M < x)
  let T := (Icc 2 (4*M)).image (fun j => 2*j)
  have hV : V.card = K+1 := by
    unfold V
    rw [card_image_of_injective _ v_inj,card_range]
  have hO : O.card ≤ M := odd_count hm hm4 miss
  have hM : 0 < M := by unfold M; omega
  have hT : T.card ≤ 4*M-1 := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  have hE : E.card < 2*M := by
    apply count_large hM O E hO
    intro x hx
    obtain ⟨hVx, he, hg⟩ := mem_filter.mp hx
    refine ⟨hg, ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hVx
    cases j with
    | zero => exact False.elim ((show ¬Even (3 : ℕ) by decide) he)
    | succ j =>
      exact controlling_prime hm hm4 miss (Nat.lt_of_succ_lt_succ (mem_range.mp hj)) he hg
  have sub : V ⊆ O ∪ T ∪ E := by
    intro x hx
    by_cases he : Even x
    · by_cases h : 8*M < x
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx, he, h⟩))
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hgt : 2 < v j := head_gt_two _
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp he
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨r, mem_Icc.mpr ⟨by omega, by omega⟩, hr.symm⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_filter.mpr ⟨hx, Nat.not_even_iff_odd.mp he⟩))))
  have h := (card_le_card sub).trans (card_union_le (O ∪ T) E)
  have h' := card_union_le O T
  change K+1 < 7*M-1
  omega

end A373623Bound

open A373623Bound

theorem OMA.solution : OMA.R_oeis_a373623_R2_H2_R1.H1 := by
  intro m he hm
  let K := 7*(m-2)-2
  have used : m ∈ terms K := by
    by_contra miss
    have := prefix_bound he hm miss
    unfold K at this
    omega
  rcases mem_terms.mp used with h | h | ⟨j, hj, h⟩
  · omega
  · omega
  exact ⟨j+3, by omega, by unfold K at hj; omega, (a_tail j).trans h⟩
