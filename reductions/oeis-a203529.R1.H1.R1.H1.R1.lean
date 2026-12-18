import OMAReductions.R_oeis_a203529_R1_H1_R1

namespace OMA.R_oeis_a203529_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a203529

private theorem card_double_pairs (q : ℕ) (s : Finset ℕ) :
    ((s ×ˢ s).filter fun z => q ∣ z.2+z.1).card =
      2*((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1).card + (s.filter fun x => q ∣ x+x).card := by
  let L := (s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1
  let U := (s ×ˢ s).filter fun z => z.1 < z.2 ∧ q ∣ z.2+z.1
  let E := (s ×ˢ s).filter fun z => z.1 = z.2 ∧ q ∣ z.2+z.1
  have hU : U = L.image Prod.swap := by
    ext ⟨a,b⟩
    simp only [U,L,mem_filter,mem_product,mem_image,Prod.exists,Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,hlt,hd⟩
      exact ⟨b,a,⟨⟨hb,ha⟩,hlt,by simpa [Nat.add_comm] using hd⟩,rfl,rfl⟩
    · rintro ⟨_,_,⟨⟨hb,ha⟩,hlt,hd⟩,rfl,rfl⟩
      exact ⟨⟨ha,hb⟩,hlt,by simpa [Nat.add_comm] using hd⟩
  have hE : E = (s.filter fun x => q ∣ x+x).image (fun x => (x,x)) := by
    ext ⟨a,b⟩
    simp only [E,mem_filter,mem_product,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,_⟩,rfl,hd⟩
      exact ⟨a,⟨ha,hd⟩,rfl,rfl⟩
    · rintro ⟨x,⟨hx,hd⟩,rfl,rfl⟩
      exact ⟨⟨hx,hx⟩,rfl,hd⟩
  have hLU : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro ⟨a,b⟩ ha hb
    have ht := (mem_filter.mp ha).2.1
    have hu := (mem_filter.mp hb).2.1
    omega
  have hLUE : Disjoint (L ∪ U) E := by
    rw [Finset.disjoint_left]
    intro ⟨a,b⟩ hab he
    have hEq := (mem_filter.mp he).2.1
    rcases mem_union.mp hab with h | h
    · have ht := (mem_filter.mp h).2.1
      omega
    · have ht := (mem_filter.mp h).2.1
      omega
  have hsplit : ((s ×ˢ s).filter fun z => q ∣ z.2+z.1) = (L ∪ U) ∪ E := by
    ext ⟨a,b⟩
    simp only [L,U,E,mem_union,mem_filter,mem_product]
    constructor
    · rintro ⟨hab,hd⟩
      rcases lt_trichotomy b a with h | h | h
      · exact Or.inl (Or.inl ⟨hab,h,hd⟩)
      · exact Or.inr ⟨hab,h.symm,hd⟩
      · exact Or.inl (Or.inr ⟨hab,h,hd⟩)
    · rintro ((h | h) | h) <;> exact ⟨h.1,h.2.2⟩
  rw [hsplit,card_union_of_disjoint hLUE,card_union_of_disjoint hLU,hU,hE,
    card_image_of_injective _ Prod.swap_injective,
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  change L.card + L.card + _ = 2*L.card + _
  omega

private theorem residue_product (q : ℕ) (s : Finset ℕ) (r t : ℕ) :
    ((s ×ˢ s).filter fun z => z.1 % q = r ∧ z.2 % q = t).card =
      (s.filter fun x => x % q = r).card * (s.filter fun x => x % q = t).card := by
  rw [← card_product]
  congr 1
  ext z
  rcases z with ⟨a,b⟩
  simp only [mem_filter,mem_product]
  tauto

private theorem pair_formula (q : ℕ) (hqCases : q = 4 ∨ q = 8) (s : Finset ℕ) :
    2*((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1).card + (s.filter fun x => q ∣ x+x).card =
      ∑ r ∈ range q, (s.filter fun x => x % q = r).card * (s.filter fun x => x % q = ((q-r)%q)).card := by
  have hq : 0 < q := by omega
  rw [← card_double_pairs]
  have hc := card_eq_sum_card_fiberwise
    (f := fun z : ℕ × ℕ => z.1 % q)
    (s := (s ×ˢ s).filter fun z => q ∣ z.2+z.1)
    (t := range q) (by intro z _; exact mem_range.mpr (Nat.mod_lt _ hq))
  rw [hc]
  apply sum_congr rfl
  intro r hr
  rw [← residue_product]
  congr 1
  ext ⟨a,b⟩
  simp only [mem_filter,mem_product]
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  have hr' := mem_range.mp hr
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod b a q]
  by_cases he : a % q = r
  · rw [he]
    have heq : (b + r) % q = 0 ↔ b % q = (q-r)%q := by
      rcases hqCases with rfl | rfl <;> omega
    simp [heq]
  · simp [he]

private theorem floor_sum_four (n : ℕ) :
    (8 : ℤ) * ↑(∑ j ∈ range n, j/4) =
      (n : ℤ)^2-4*n+(↑(n%4) : ℤ)*(4-↑(n%4)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add]
    have hdiv : (n : ℤ) = 4*↑(n/4) + ↑(n%4) := by omega
    have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases he : n % 4 <;>
      have hs : ((n+1)%4 : ℕ) = (n%4+1)%4 := by omega
    all_goals
      rw [he] at hs
      norm_num at hs
      rw [hs]
      simp only [Nat.cast_add, Nat.cast_one]
      norm_num at ih hdiv ⊢
      nlinarith only [ih, hdiv]

private theorem floor_sum_eight (n : ℕ) :
    (16 : ℤ) * ↑(∑ j ∈ range n, j/8) =
      (n : ℤ)^2-8*n+(↑(n%8) : ℤ)*(8-↑(n%8)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add]
    have hdiv : (n : ℤ) = 8*↑(n/8) + ↑(n%8) := by omega
    have hmod : n % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases he : n % 8 <;>
      have hs : ((n+1)%8 : ℕ) = (n%8+1)%8 := by omega
    all_goals
      rw [he] at hs
      norm_num at hs
      rw [hs]
      simp only [Nat.cast_add, Nat.cast_one]
      norm_num at ih hdiv ⊢
      nlinarith only [ih, hdiv]

private theorem freq_sum (q : ℕ) (hq : 0 < q) (s : Finset ℕ) :
    s.card = ∑ r ∈ range q, (s.filter fun x => x % q = r).card := by
  apply card_eq_sum_card_fiberwise (f := fun x => x % q)
  intro x _
  exact mem_range.mpr (Nat.mod_lt x hq)

private theorem diag_count (q : ℕ) (hq : q = 4 ∨ q = 8) (s : Finset ℕ) :
    (s.filter fun x => q ∣ x+x).card = (s.filter fun x => x % q = 0).card + (s.filter fun x => x % q = (q/2)).card := by
  classical
  have he : ∀ x : ℕ, q ∣ x+x ↔ x % q = 0 ∨ x % q = q/2 := by
    intro x
    rcases hq with rfl | rfl <;> omega
  simp only [he,Finset.filter_or]
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx hy
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  omega

private theorem odd_product {q total a b : ℤ} (ht : 0 ≤ total)
    (ha : 3*total ≤ 2*q*a) (hb : 3*total ≤ 2*q*b) :
    9*total^2 ≤ 4*q^2*a*b := by
  have hs : 0 ≤ 2*q*a := by linarith
  calc
    9*total^2 = (3*total)*(3*total) := by ring
    _ ≤ (2*q*a)*(3*total) :=
      mul_le_mul_of_nonneg_right ha (by linarith)
    _ ≤ (2*q*a)*(2*q*b) := mul_le_mul_of_nonneg_left hb hs
    _ = 4*q^2*a*b := by ring

private theorem even_product {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) : -1 ≤ a*b := by
  have h' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases h' with rfl | rfl | rfl
  · simpa only [neg_mul,one_mul,neg_le_neg_iff] using hb.2
  · norm_num
  · simpa only [one_mul] using hb.1

private theorem histogram_four (s : Finset ℕ) (k : ℤ)
    (ht : 32 ≤ 4*k - (s.card : ℤ))
    (hhalf : 2*(4*k - (s.card : ℤ)) ≤ 4*k)
    (hodd : ∀ r : ℕ, r < 4 → r % 2 = 1 →
      3*(4*k - (s.card : ℤ)) ≤ 8*(k - ((s.filter fun x => x % 4 = r).card : ℤ)))
    (heven : ∀ r : ℕ, r < 4 → r % 2 = 0 →
      -1 ≤ k - ((s.filter fun x => x % 4 = r).card : ℤ) ∧ k - ((s.filter fun x => x % 4 = r).card : ℤ) ≤ 1) :
    (∑ j ∈ range s.card, j/4) ≤ ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2+z.1).card := by
  let n : ℤ := s.card
  let a (r : ℕ) : ℤ := (s.filter fun x => x % 4 = r).card
  let d (r : ℕ) : ℤ := k-a r
  let total := 4*k-n
  change 32 ≤ total at ht
  change 2*total ≤ 4*k at hhalf
  change ∀ r : ℕ, r < 4 → r % 2 = 1 → 3*total ≤ 2*4*d r at hodd
  change ∀ r : ℕ, r < 4 → r % 2 = 0 → -1 ≤ d r ∧ d r ≤ 1 at heven
  have hs := congrArg (fun x : ℕ => (x : ℤ)) (freq_sum 4 (by decide) s)
  norm_num [Finset.sum_range_succ, Nat.cast_add] at hs
  change n = a 0 + a 1 + a 2 + a 3 at hs
  have hc := congrArg (fun x : ℕ => (x : ℤ)) (pair_formula 4 (by simp) s)
  rw [diag_count 4 (by simp)] at hc
  norm_num [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul] at hc
  have hc' : 2*(((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2+z.1).card : ℤ) = a 0 ^ 2 + a 2 ^ 2 + 2*a 1*a 3 - a 0 - a 2 := by
    dsimp [a]
    linarith only [hc]
  have expanded :
      8*(((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2+z.1).card : ℤ) =
        n^2 - total^2 + 4*(d 0 ^ 2 + d 2 ^ 2 + 2*d 1*d 3) - 8*k +
          4*(d 0 + d 2) := by
    dsimp only [total, d]
    linear_combination 4 * hc' - (8*k) * hs
  have hp1 := odd_product (q := 4) (show 0 ≤ total by omega)
    (hodd 1 (by decide) (by decide)) (hodd 3 (by decide) (by decide))
  have hlarge : (32 : ℤ)^2 ≤ total^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ total+32 by omega)]
  have hlinear : 4*n - 8*k ≥ 0 := by
    dsimp only [total] at ht hhalf
    omega
  have hz := heven 0 (by decide) (by decide)
  have hh := heven 2 (by decide) (by decide)
  have hfloor := floor_sum_four s.card
  have hmod := sq_nonneg ((↑(s.card%4) : ℤ)-2)
  have hgoal : (↑(∑ j ∈ range s.card, j/4) : ℤ) ≤ (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2+z.1).card : ℤ) := by
    change 8 * ↑(∑ j ∈ range s.card, j/4) = n^2-4*n+
      (↑(s.card%4) : ℤ)*(4-↑(s.card%4)) at hfloor
    generalize (↑(∑ j ∈ range s.card, j/4) : ℤ) = burden at hfloor ⊢
    nlinarith only [expanded, hfloor, hmod, hlarge, hlinear, hz.1, hh.1,
      sq_nonneg (d 0), sq_nonneg (d 2), hp1]
  exact_mod_cast hgoal

private theorem histogram_eight (s : Finset ℕ) (k : ℤ)
    (ht : 32 ≤ 8*k - (s.card : ℤ))
    (hhalf : 2*(8*k - (s.card : ℤ)) ≤ 8*k)
    (hodd : ∀ r : ℕ, r < 8 → r % 2 = 1 →
      3*(8*k - (s.card : ℤ)) ≤ 16*(k - ((s.filter fun x => x % 8 = r).card : ℤ)))
    (heven : ∀ r : ℕ, r < 8 → r % 2 = 0 →
      -1 ≤ k - ((s.filter fun x => x % 8 = r).card : ℤ) ∧ k - ((s.filter fun x => x % 8 = r).card : ℤ) ≤ 1) :
    (∑ j ∈ range s.card, j/8) ≤ ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2+z.1).card := by
  let n : ℤ := s.card
  let a (r : ℕ) : ℤ := (s.filter fun x => x % 8 = r).card
  let d (r : ℕ) : ℤ := k-a r
  let total := 8*k-n
  change 32 ≤ total at ht
  change 2*total ≤ 8*k at hhalf
  change ∀ r : ℕ, r < 8 → r % 2 = 1 → 3*total ≤ 2*8*d r at hodd
  change ∀ r : ℕ, r < 8 → r % 2 = 0 → -1 ≤ d r ∧ d r ≤ 1 at heven
  have hs := congrArg (fun x : ℕ => (x : ℤ)) (freq_sum 8 (by decide) s)
  norm_num [Finset.sum_range_succ, Nat.cast_add] at hs
  change n = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 at hs
  have hc := congrArg (fun x : ℕ => (x : ℤ)) (pair_formula 8 (by simp) s)
  rw [diag_count 8 (by simp)] at hc
  norm_num [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul] at hc
  have hc' : 2*(((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2+z.1).card : ℤ) = a 0 ^ 2 + a 4 ^ 2 + 2*a 1*a 7 + 2*a 2*a 6 + 2*a 3*a 5 - a 0 - a 4 := by
    dsimp [a]
    linarith only [hc]
  have expanded :
      16*(((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2+z.1).card : ℤ) =
        n^2 - total^2 + 8*(d 0 ^ 2 + d 4 ^ 2 + 2*d 1*d 7 + 2*d 2*d 6 + 2*d 3*d 5) - 16*k +
          8*(d 0 + d 4) := by
    dsimp only [total, d]
    linear_combination 8 * hc' - (16*k) * hs
  have hp1 := odd_product (q := 8) (show 0 ≤ total by omega)
    (hodd 1 (by decide) (by decide)) (hodd 7 (by decide) (by decide))
  have hp3 := odd_product (q := 8) (show 0 ≤ total by omega)
    (hodd 3 (by decide) (by decide)) (hodd 5 (by decide) (by decide))
  have hev := even_product (heven 2 (by decide) (by decide)) (heven 6 (by decide) (by decide))
  have hlarge : (32 : ℤ)^2 ≤ total^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ total+32 by omega)]
  have hlinear : 8*n - 16*k ≥ 0 := by
    dsimp only [total] at ht hhalf
    omega
  have hz := heven 0 (by decide) (by decide)
  have hh := heven 4 (by decide) (by decide)
  have hfloor := floor_sum_eight s.card
  have hmod := sq_nonneg ((↑(s.card%8) : ℤ)-4)
  have hgoal : (↑(∑ j ∈ range s.card, j/8) : ℤ) ≤ (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2+z.1).card : ℤ) := by
    change 16 * ↑(∑ j ∈ range s.card, j/8) = n^2-8*n+
      (↑(s.card%8) : ℤ)*(8-↑(s.card%8)) at hfloor
    generalize (↑(∑ j ∈ range s.card, j/8) : ℤ) = burden at hfloor ⊢
    nlinarith only [expanded, hfloor, hmod, hlarge, hlinear, hz.1, hh.1,
      sq_nonneg (d 0), sq_nonneg (d 4), hp1, hp3, hev]
  exact_mod_cast hgoal

private theorem infinite_nonprime : (Set.ofPred (fun x : ℕ => 0 < x ∧ ¬ x.Prime)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ => 2*(a+2))
    (fun a b h => by dsimp at h; omega) ?_
  intro a
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt (dvd_mul_right 2 (a+2)) (by decide) (by omega)⟩

private theorem c_lt_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    c i < c j ↔ i < j := by
  rw [c,c,(Nat.nth_strictMono infinite_nonprime).lt_iff_lt]
  omega

private theorem mem_c (i : ℕ) : 0 < c i ∧ ¬ (c i).Prime :=
  Nat.nth_mem_of_infinite infinite_nonprime (i-1)

private theorem nonprimes_image (n : ℕ) (hn : 1 ≤ n) :
    (Icc 1 n).image c = ((Icc 1 (c n)).filter fun a => ¬ a.Prime) := by
  ext x
  simp only [mem_image,mem_Icc,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hin⟩,rfl⟩
    have hl := (mem_c i).1
    have hnp := (mem_c i).2
    exact ⟨⟨hl,le_of_not_gt (fun h => (not_lt_of_ge hin) ((c_lt_iff hn hi).mp h))⟩,hnp⟩
  · rintro ⟨⟨hx,hxn⟩,hp⟩
    let i := Nat.count (fun a : ℕ => 0 < a ∧ ¬a.Prime) x + 1
    have hi : 1 ≤ i := by dsimp [i]; omega
    have he : c i = x := by
      simpa [c,i] using Nat.nth_count (p := fun a : ℕ => 0 < a ∧ ¬a.Prime) ⟨by omega, hp⟩
    refine ⟨i,⟨hi,?_⟩,he⟩
    by_contra! hlt
    exact (not_lt_of_ge hxn) (he ▸ (c_lt_iff hn hi).mpr hlt)

private theorem nonprimes_card (n : ℕ) (hn : 1 ≤ n) : ((Icc 1 (c n)).filter fun a => ¬ a.Prime).card = n := by
  rw [← nonprimes_image n hn,card_image_of_injOn]
  · simp
  · intro i hi j hj h
    have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt ((c_lt_iff hi' hj').mpr hlt)) h
    · exact (ne_of_lt ((c_lt_iff hj' hi').mpr hlt)) h.symm

private theorem indexed_pairs (q n : ℕ) (hn : 1 ≤ n) :
    ((((Icc 1 (c n)).filter fun a => ¬ a.Prime) ×ˢ ((Icc 1 (c n)).filter fun a => ¬ a.Prime)).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1).card =
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ c i+c j then 1 else 0 := by
  classical
  let B := ((Icc 1 n ×ˢ Icc 1 n).filter
    (fun z : ℕ × ℕ => z.2 < z.1 ∧ q ∣ c z.2+c z.1))
  have hB : B.card = ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ c i+c j then 1 else 0 := by
    trans ∑ z ∈ Icc 1 n ×ˢ Icc 1 n,
      if z.2 < z.1 ∧ q ∣ c z.2+c z.1 then (1 : ℕ) else 0
    · simp only [B,Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j hj
    have hf : Ico 1 j = (Icc 1 n).filter (fun i => i < j) := by
      ext i
      obtain ⟨hjl,hjn⟩ := mem_Icc.mp hj
      simp only [mem_filter,mem_Icc,mem_Ico]
      omega
    rw [hf,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i < j <;> simp [h]
  rw [← hB]
  symm
  have hc : ∀ a ∈ Icc 1 n, ∀ b ∈ Icc 1 n, c a = c b → a = b := by
    intro a ha b hb he
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt ((c_lt_iff ha' hb').mpr hlt)) he
    · exact (ne_of_lt ((c_lt_iff hb' ha').mpr hlt)) he.symm
  apply Finset.card_bij (fun z _ => (c z.1,c z.2))
  · intro ⟨j,i⟩ hz
    have ⟨hmem,hlt,hd⟩ := mem_filter.mp hz
    have ⟨hj,hi⟩ := mem_product.mp hmem
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · rw [←nonprimes_image n hn]
      exact mem_image_of_mem _ hj
    · rw [←nonprimes_image n hn]
      exact mem_image_of_mem _ hi
    · exact ⟨(c_lt_iff (mem_Icc.mp hi).1 (mem_Icc.mp hj).1).mpr hlt,hd⟩
  · intro ⟨j,i⟩ hz ⟨j',i'⟩ hz' he
    have ⟨hj,hi⟩ := mem_product.mp (mem_filter.mp hz).1
    have ⟨hj',hi'⟩ := mem_product.mp (mem_filter.mp hz').1
    exact Prod.ext (hc j hj j' hj' (congrArg Prod.fst he)) (hc i hi i' hi' (congrArg Prod.snd he))
  · intro ⟨y,x⟩ hz
    have ⟨hy,hx⟩ := mem_product.mp (mem_filter.mp hz).1
    have ⟨hlt,hd⟩ := (mem_filter.mp hz).2
    rw [←nonprimes_image n hn] at hy hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,
      (c_lt_iff (mem_Icc.mp hi).1 (mem_Icc.mp hj).1).mp hlt,hd⟩,rfl⟩

private theorem exact_target
    (hsmall : ∀ x q : ℕ, x < 65536 → (q = 4 ∨ q = 8) →
      (∑ j ∈ range ((Icc 1 x).filter fun a => ¬ a.Prime).card, j/q) ≤ ((((Icc 1 x).filter fun a => ¬ a.Prime) ×ˢ ((Icc 1 x).filter fun a => ¬ a.Prime)).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1).card)
    (hlarge : ∀ x q : ℕ, 65536 ≤ x → (q = 4 ∨ q = 8) →
      let s := ((Icc 1 x).filter fun a => ¬ a.Prime)
      let k : ℤ := (x/q : ℕ)
      let total := (q : ℤ)*k-(s.card : ℤ)
      32 ≤ total ∧ 2*total ≤ (q : ℤ)*k ∧
        (∀ r : ℕ, r < q → r % 2 = 1 →
          3*total ≤ 2*(q : ℤ)*(k-((s.filter fun x => x % q = r).card : ℤ))) ∧
        (∀ r : ℕ, r < q → r % 2 = 0 →
          -1 ≤ k-((s.filter fun x => x % q = r).card : ℤ) ∧ k-((s.filter fun x => x % q = r).card : ℤ) ≤ 1)) :
    OMA.R_oeis_a203529_R1_H1_R1.H1 := by
  intro n r hn hr hr' _
  have hq : 2^r = 4 ∨ 2^r = 8 := by
    interval_cases r <;> decide
  rw [← indexed_pairs (2^r) n hn]
  nth_rw 1 [← nonprimes_card n hn]
  by_cases hx : c n < 65536
  · exact hsmall (c n) (2^r) hx hq
  · have h := hlarge (c n) (2^r) (by omega) hq
    revert h
    generalize 2^r = q at hq ⊢
    intro h
    rcases hq with rfl | rfl
    · exact histogram_four _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact histogram_eight _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Finite pair-count check for the two moduli. -/
def H1 : Prop :=
  ∀ x q : ℕ, x < 65536 → (q = 4 ∨ q = 8) →
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j/q) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1).card

/-- Large-prefix residue bounds obtained by removing primes from the interval. -/
def H2 : Prop :=
  ∀ x q : ℕ, 65536 ≤ x → (q = 4 ∨ q = 8) →
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    let k : ℤ := (x/q : ℕ)
    let total := (q : ℤ)*k-(s.card : ℤ)
    let deficit := fun r => k - ((s.filter fun a => a % q = r).card : ℤ)
    32 ≤ total ∧ 2*total ≤ (q : ℤ)*k ∧
      (∀ r : ℕ, r < q → r % 2 = 1 → 3*total ≤ 2*(q : ℤ)*deficit r) ∧
      (∀ r : ℕ, r < q → r % 2 = 0 → -1 ≤ deficit r ∧ deficit r ≤ 1)

theorem main : H1 → H2 → OMA.R_oeis_a203529_R1_H1_R1.H1 := exact_target

end OMA.R_oeis_a203529_R1_H1_R1_H1_R1
