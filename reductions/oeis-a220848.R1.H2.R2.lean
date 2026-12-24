import OMAReductions.R_oeis_a220848_R1

-- Reduction oeis-a220848.R1.H2.R2 of step oeis-a220848.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_oeis_a220848_R1_H2_R2

open Finset OMA.S_oeis_a220848

/- Pair the two ends of a divisor list. Including the empty prefix makes
the middle contribution a multiple of the same sum for the shorter list. -/
lemma peel_ends (s : Finset ℕ) (u v : ℕ) (huv : u < v)
    (hb : ∀ x ∈ s, u < x ∧ x < v) :
    (∑ d ∈ insert u (insert v s), ∏ e ∈ (insert u (insert v s)).filter (· ≤ d), e) + 1 =
    (u * v * (∏ x ∈ s, x) + 1) +
      u * ((∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) + 1) := by
  have hu : u ∉ s := fun h => (lt_irrefl u) (hb u h).1
  have hv : v ∉ s := fun h => (lt_irrefl v) (hb v h).2
  have ha : u ∉ insert v s := by simp [huv.ne, hu]
  have left : (insert u (insert v s)).filter (· ≤ u) = {u} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h,hle⟩
      rcases h with rfl|rfl|h
      · rfl
      · omega
      · exact ((hb x h).1.not_ge hle).elim
    · rintro rfl
      exact ⟨.inl rfl, le_rfl⟩
  have right : (insert u (insert v s)).filter (· ≤ v) = insert u (insert v s) := by
    apply filter_eq_self.mpr
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact huv.le
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    exact (hb x hx).2.le
  have mid : (∑ d ∈ s, ∏ e ∈ (insert u (insert v s)).filter (· ≤ d), e) =
      u * (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have huf : u ∉ s.filter (· ≤ d) := fun h => hu (mem_filter.mp h).1
    rw [filter_insert, if_pos (hb d hd).1.le, filter_insert, if_neg (hb d hd).2.not_ge,
      prod_insert huf]
  rw [sum_insert ha, sum_insert hv, left, prod_singleton, right, prod_insert ha,
    prod_insert hv, mid]
  ring

lemma insert_least (u : ℕ) (s : Finset ℕ) (hu : ∀ x ∈ s, u < x) :
    (∑ d ∈ insert u s, ∏ e ∈ (insert u s).filter (· ≤ d), e) + 1 =
    1 + u * ((∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) + 1) := by
  have hn : u ∉ s := fun h => (hu u h).false
  have hl : (insert u s).filter (· ≤ u) = {u} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_filter.mpr ⟨mem_insert_self _ _,le_rfl⟩, ?_⟩
    intro x hx
    rcases mem_insert.mp (mem_filter.mp hx).1 with h|h
    · exact h
    · exact ((hu x h).not_ge (mem_filter.mp hx).2).elim
  have ht : (∑ d ∈ s, ∏ e ∈ (insert u s).filter (· ≤ d), e) =
      u * (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hf : u ∉ s.filter (· ≤ d) := fun h => hn (mem_filter.mp h).1
    rw [filter_insert, if_pos (hu d hd).le,prod_insert hf]
  rw [sum_insert hn,hl,prod_singleton,ht]
  ring

/- For n = b² let L be the divisors below b. Write F for the sum of
prefix products including the empty product, and P for the full product.
The upper half contributes b P(L) followed by products with a factor b³.
Modulo b³(n-1) all the extra factors n can be replaced by 1. Thus
F(s) + b³ P(L) is congruent to (1+b³) F(L) + b P(L).
The auxiliary congruence on n P(s) propagates this through each pair. -/
lemma residue_step (b n : ℕ) (hn : 0 < n) :
    n * b^3 ≡ b^3 [MOD b^3 * (n-1)] := by
  have h : n ≡ 1 [MOD n-1] := by
    exact ((Nat.modEq_iff_dvd' hn).mpr (dvd_refl (n-1))).symm
  simpa only [mul_comm n, mul_one] using h.mul_left' (b^3)

/- Each pair multiplies to n. The last singleton supplies its square root. -/
lemma paired (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (ho : Odd s.card)
    (hp : ∀ x ∈ s, ∃ y ∈ s, x*y = n) :
    ∃ b : ℕ, n = b*b ∧ b+1 ∣ (∏ x ∈ s, x) + 1 ∧
      b+1 ∣ (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) + 1 ∧
      n * (∏ x ∈ s, x) ≡ b^3 [MOD b^3 * (n-1)] ∧
      let L := s.filter (· < b)
      (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) + 1 + b^3 * (∏ x ∈ L, x) ≡
        (1+b^3) * ((∑ d ∈ L, ∏ e ∈ L.filter (· ≤ d), e)+1) + b * (∏ x ∈ L, x)
          [MOD b^3 * (n-1)] := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := card_pos.mp (by obtain ⟨k,hk⟩ := ho; omega)
    obtain ⟨u,hu,hmin⟩ := s.exists_min_image id hs
    change ∀ x ∈ s, u ≤ x at hmin
    obtain ⟨v,hv,he⟩ := hp u hu
    have up : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
    have vp : 0 < v := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
    have hmax : ∀ x ∈ s, x ≤ v := by
      intro x hx
      obtain ⟨y,hy,heq⟩ := hp x hx
      apply Nat.le_of_mul_le_mul_left _ up
      rw [he, ← heq, mul_comm x y]
      exact Nat.mul_le_mul_right x (hmin y hy)
    rcases (hmin v hv).eq_or_lt with h|hlt
    · have sing : s = {u} := eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun x hx => le_antisymm ((hmax x hx).trans_eq h.symm) (hmin x hx)⟩
      subst v
      refine ⟨u, he.symm, by simp [sing], by simp [sing, filter_singleton], ?_, ?_⟩
      · unfold Nat.ModEq; apply congrArg (fun z : ℕ => z % (u^3 * (n-1)))
        rw [sing,prod_singleton,← he]
        ring
      · dsimp only
        rw [sing]
        simp only [Finset.filter_singleton, lt_self_iff_false, if_false, le_refl, if_true,
          Finset.sum_singleton,Finset.prod_singleton,Finset.sum_empty,Finset.prod_empty]
        unfold Nat.ModEq; apply congrArg (fun z : ℕ => z % (u^3 * (n-1)))
        ring
    let t := (s.erase u).erase v
    have ht : ∀ x, x ∈ t ↔ x ≠ v ∧ x ≠ u ∧ x ∈ s := by
      intro x
      simp only [t, mem_erase]
    have hb : ∀ x ∈ t, u < x ∧ x < v := by
      intro x hx
      obtain ⟨xv,xu,xs⟩ := (ht x).mp hx
      exact ⟨lt_of_le_of_ne (hmin x xs) (Ne.symm xu), lt_of_le_of_ne (hmax x xs) xv⟩
    have hvu : v ∈ s.erase u := mem_erase.mpr ⟨hlt.ne',hv⟩
    have htodd : Odd t.card := by
      rw [show t = (s.erase u).erase v from rfl, card_erase_of_mem hvu, card_erase_of_mem hu]
      have hpos := card_pos.mpr (show (s.erase u).Nonempty from ⟨v,hvu⟩)
      rw [card_erase_of_mem hu] at hpos
      obtain ⟨k,hk⟩ := ho
      exact ⟨k-1, by omega⟩
    have htp : ∀ x ∈ t, ∃ y ∈ t, x*y = n := by
      intro x hx
      obtain ⟨y,hy,heq⟩ := hp x ((ht x).mp hx).2.2
      refine ⟨y, (ht y).mpr ⟨?_,?_,hy⟩, heq⟩
      · rintro rfl
        exact (hb x hx).1.ne (Nat.eq_of_mul_eq_mul_right vp (he.trans heq.symm))
      · intro h; subst y
        exact (hb x hx).2.ne (Nat.eq_of_mul_eq_mul_right up
          (heq.trans (he.symm.trans (mul_comm u v))))
    obtain ⟨b,hb2,hprod,hsum,hres,hfold⟩ := ih t (Finset.ssubset_of_subset_of_ssubset
      (erase_subset _ _) (erase_ssubset hu)) htodd htp
    have hs' : s = insert u (insert v t) := by
      simp only [t, insert_erase hvu, insert_erase hu]
    have hvt : v ∉ t := by simp [t]
    have hut : u ∉ insert v t := by simp [t, hlt.ne]
    have hfull : b+1 ∣ u*v*(∏ x ∈ t, x)+1 := by
      rw [he,hb2]
      apply (Nat.dvd_add_left (dvd_mul_right (b+1) b)).mp
      rw [show b*b*(∏ x ∈ t, x)+1+(b+1)*b =
        b*b*((∏ x ∈ t, x)+1)+(b+1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hprod _) (dvd_refl _)
    refine ⟨b,hb2,?_,?_,?_,?_⟩
    · rw [hs',prod_insert hut,prod_insert hvt,← mul_assoc]
      exact hfull
    · rw [hs', peel_ends t u v hlt hb]
      exact dvd_add hfull (dvd_mul_of_dvd_right hsum _)

    · rw [hs',prod_insert hut,prod_insert hvt,← mul_assoc u, he]
      exact (hres.mul_left n).trans (residue_step b n hn)
    · have hub : u < b := by
        by_contra! h
        have hh : u*u < u*v := Nat.mul_lt_mul_of_pos_left hlt up
        exact hh.not_ge ((he.trans hb2).le.trans (Nat.mul_le_mul h h))
      have hbv : b < v := by
        by_contra! h
        have hh : u*v < v*v := Nat.mul_lt_mul_of_pos_right hlt vp
        exact hh.not_ge ((Nat.mul_le_mul h h).trans (he.trans hb2).ge)
      let L := t.filter (· < b)
      have hL : s.filter (· < b) = insert u L := by
        rw [hs',filter_insert,if_pos hub,filter_insert,if_neg hbv.not_gt]
      have hl : ∀ x ∈ L, u < x := fun x hx => (hb x (mem_filter.mp hx).1).1
      have huL : u ∉ L := fun hx => (hl u hx).false
      dsimp only at hfold ⊢
      rw [hL,insert_least u L hl,prod_insert huL,hs',peel_ends t u v hlt hb,he]
      have hcombine := ((hres.add_right 1).add (hfold.mul_left u))
      dsimp only [L]
      convert hcombine using 1 <;> ring

lemma square_prefix (n : ℕ) (hn : 0 < n) (ho : Odd n.divisors.card) :
    ∃ b : ℕ, n = b*b ∧ b+1 ∣ a n + 1 ∧
      let L := n.divisors.filter (· < b)
      a n + 1 + b^3 * (∏ x ∈ L, x) ≡
        (1+b^3) * ((∑ d ∈ L, ∏ e ∈ L.filter (· ≤ d), e)+1) + b * (∏ x ∈ L, x)
          [MOD b^3 * (n-1)] := by
  have hp : ∀ x ∈ n.divisors, ∃ y ∈ n.divisors, x*y = n := by
    intro x hx
    have h := Nat.dvd_of_mem_divisors hx
    exact ⟨n / x, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, hn.ne'⟩, Nat.mul_div_cancel' h⟩
  obtain ⟨b,hb,_,hd,_,hf⟩ := paired n hn n.divisors ho hp
  exact ⟨b,hb,hd,hf⟩

lemma count_gap (m b D s : ℕ) (lo : m^D < (b*b)^s) (hi : (b*b)^s < (m+1)^D) :
    D ≠ 2*s := by
  intro h
  rw [← pow_two, ← pow_mul, ← h] at lo hi
  rcases le_or_gt b m with hbm|hbm
  · exact lo.not_ge (Nat.pow_le_pow_left hbm D)
  · exact hi.not_ge (Nat.pow_le_pow_left hbm D)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07face3e4ec2670eb88dee7a4106514962137e09/reductions/oeis-a220848.R1.lean#L407-L419 (via LTS Wiki)
lemma odd_input {n : ℕ} (hn : Odd n) : Odd (a n) ↔ Odd n.divisors.card := by
  unfold a
  rw [Finset.odd_sum_iff_odd_card_odd, Finset.filter_eq_self.mpr]
  intro d hd
  apply Finset.prod_induction _ (fun t : ℕ => Odd t)
  · exact fun _ _ => Odd.mul
  · exact odd_one
  · intro e he
    obtain ⟨v,hv⟩ := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    rw [hv, Nat.odd_mul] at hn
    exact hn.1

lemma even_input {n : ℕ} (hn : 0 < n) (he : Even n) : Odd (a n) := by
  unfold a
  rw [Finset.odd_sum_iff_odd_card_odd]
  have h1 := Nat.one_mem_divisors.mpr hn.ne'
  have h2 : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp he, hn.ne'⟩
  have hfirst : n.divisors.filter (· ≤ 1) = {1} := by
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => le_antisymm h.2 (Nat.pos_of_mem_divisors h.1), by rintro rfl; exact ⟨h1,le_rfl⟩⟩
  suffices (n.divisors.filter fun d => Odd (∏ e ∈ n.divisors.filter (· ≤ d), e)) = {1} by
    rw [this,card_singleton]
    exact odd_one
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_filter.mpr ⟨h1, by rw [hfirst,prod_singleton]; exact odd_one⟩, ?_⟩
  intro d hd
  obtain ⟨hd,hod⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hd
  by_contra h
  have hmem : 2 ∈ n.divisors.filter (· ≤ d) := mem_filter.mpr ⟨h2, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hod) (even_iff_two_dvd.mpr
    (Finset.dvd_prod_of_mem id hmem))

/- The power interval recovers the smaller index from b and D. The two
ranges meet at D = 2s, which the strict inequalities exclude. -/
def H1 : Prop := ∀ b D : ℕ,
  let n := b*b
  let s := n.divisors.card
  let m := Nat.nthRoot D (n^s)
  1 < b → 6 ≤ D → Odd s → s < D → D < 2*s →
  0 < m → m < n → b ≤ m → m.divisors.card = D → m^D < n^s →
  (Even m ∨ ∃ c : ℕ, m = c*c ∧ c+1 ∣ a m + 1) →
  b+1 ∣ a m + 1 →
  let L := n.divisors.filter (· < b)
  a m + 1 + b^3 * (∏ x ∈ L, x) ≡
    (1+b^3) * ((∑ d ∈ L, ∏ e ∈ L.filter (· ≤ d), e)+1) + b * (∏ x ∈ L, x)
      [MOD b^3 * (n-1)] → a m ≠ a n

def H2 : Prop := ∀ b D : ℕ,
  let n := b*b
  let s := n.divisors.card
  let m := Nat.nthRoot D (n^s)
  1 < b → 6 ≤ D → Odd s → 2*s < D →
  0 < m → m < b → m.divisors.card = D → m^D < n^s →
  (Even m ∨ ∃ c : ℕ, m = c*c ∧ c+1 ∣ a m + 1) →
  b+1 ∣ a m + 1 →
  let L := n.divisors.filter (· < b)
  a m + 1 + b^3 * (∏ x ∈ L, x) ≡
    (1+b^3) * ((∑ d ∈ L, ∏ e ∈ L.filter (· ≤ d), e)+1) + b * (∏ x ∈ L, x)
      [MOD b^3 * (n-1)] → a m ≠ a n

theorem main : H1 → H2 → OMA.R_oeis_a220848_R1.H2 := by
  intro small large m n hm hmn _ hc hd lo hi ho he
  have hn : 0 < n := by omega
  have hodd : Odd (a n) := by
    rcases Nat.even_or_odd n with h|h
    · exact even_input hn h
    · exact (odd_input h).mpr ho
  have hshape : Even m ∨ ∃ c : ℕ, m = c*c ∧ c+1 ∣ a m + 1 := by
    rcases Nat.even_or_odd m with h|h
    · exact .inl h
    · obtain ⟨c,hc',hd',_⟩ := square_prefix m hm ((odd_input h).mp (he.symm ▸ hodd))
      exact .inr ⟨c,hc',hd'⟩
  obtain ⟨b,rfl,hdiv,hmod⟩ := square_prefix n hn ho
  rw [← he] at hdiv hmod
  have hb : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have root := Nat.nthRoot_eq_of_le_of_lt lo.le hi
  rcases lt_or_gt_of_ne (count_gap _ _ _ _ lo hi) with h|h
  · have hbm : b ≤ m := by
      by_contra! f
      have l := (Nat.pow_le_pow_left (Nat.succ_le_of_lt f) m.divisors.card).trans
        (Nat.pow_le_pow_right (by omega : 0 < b) h.le)
      rw [pow_mul,pow_two] at l
      exact hi.not_ge l
    specialize small b m.divisors.card
    dsimp only at small
    rw [root] at small
    exact small hb hd ho hc h hm hmn hbm rfl lo hshape hdiv hmod he
  · have hmb : m < b := by
      by_contra! f
      have l := (Nat.pow_le_pow_left f (2*(b*b).divisors.card)).trans
        (Nat.pow_le_pow_right hm h.le)
      rw [pow_mul,pow_two] at l
      exact lo.not_ge l
    specialize large b m.divisors.card
    dsimp only at large
    rw [root] at large
    exact large hb hd ho h hm hmb rfl lo hshape hdiv hmod he

end OMA.R_oeis_a220848_R1_H2_R2
