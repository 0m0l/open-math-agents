import OMAReductions.R_oeis_a263647_R1_H2_R1

-- Credit: @vavo
open OMA.R_oeis_a263647_R1_H2_R1 Finset

-- Keep the middle five diagonals of a 6 by 6 grid. Each cell contains
-- 11t by 7t lattice points, reflecting the estimate 2^11 < 3^7.
private def cells : Finset (ℕ × ℕ) :=
  ((range 6) ×ˢ (range 6)).filter fun p => 3 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 7

private def grid (t : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  cells ×ˢ ((range (11*t)) ×ˢ (range (7*t)))

private def coord (t : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1.1 * (11*t) + p.2.1, p.1.2 * (7*t) + p.2.2)

private lemma uniqueBlock {a b x y w : ℕ} (hx : x < w) (hy : y < w)
    (h : a*w+x = b*w+y) : a = b ∧ x = y := by
  have hab : a = b := by
    rcases lt_trichotomy a b with lt | eq | gt
    · have := Nat.mul_le_mul_right w (show a+1 ≤ b from lt)
      rw [Nat.add_mul, one_mul] at this
      omega
    · exact eq
    · have := Nat.mul_le_mul_right w (show b+1 ≤ a from gt)
      rw [Nat.add_mul, one_mul] at this
      omega
  subst b
  exact ⟨rfl, by omega⟩

private lemma coord_inj (t : ℕ) : Set.InjOn (coord t) (grid t) := by
  rintro ⟨⟨a,b⟩,x,y⟩ hu ⟨⟨c,d⟩,z,w⟩ hv h
  simp only [grid, mem_coe, mem_product, mem_range] at hu hv
  simp only [coord, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := uniqueBlock hu.2.1 hv.2.1 h.1
  obtain ⟨rfl,rfl⟩ := uniqueBlock hu.2.2 hv.2.2 h.2
  rfl

private lemma bounds {t : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ grid t) :
    (coord t p).1 ≤ 66*t ∧ (coord t p).2 ≤ 42*t ∧
    231*t ≤ 7*(coord t p).1 + 11*(coord t p).2 ∧
    7*(coord t p).1 + 11*(coord t p).2 ≤ 693*t := by
  rcases p with ⟨⟨a,b⟩,x,y⟩
  simp only [grid, cells, mem_product, mem_filter, mem_range] at hp
  obtain ⟨⟨⟨ha,hb⟩,hl,hh⟩,hx,hy⟩ := hp
  simp only [coord]
  have h1 := Nat.mul_le_mul_right t (show a ≤ 5 by omega)
  have h2 := Nat.mul_le_mul_right t (show b ≤ 5 by omega)
  have h3 := Nat.mul_le_mul_right t hl
  have h4 := Nat.mul_le_mul_right t hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private def valPair (u : ℕ × ℕ) : ℕ := 2^u.1 * 3^u.2

private lemma small {t s : ℕ} (ht : 42*t ≤ s) {p q : (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : p ∈ grid t) (hq : q ∈ grid t) :
    valPair (coord t p - coord t q) ≤ 3^s := by
  obtain ⟨h1,h2,h3,h4⟩ := bounds hp
  obtain ⟨g1,g2,g3,g4⟩ := bounds hq
  let u := coord t p - coord t q
  have h : 7*u.1 + 11*u.2 ≤ s*11 := by
    simp only [u, Prod.fst_sub, Prod.snd_sub]
    omega
  change valPair u ≤ _
  apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
  unfold valPair
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm u.1, pow_mul]
  calc
    _ ≤ (3^7)^u.1 * 3^(u.2*11) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^11 ≤ 3^7) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)


private lemma splitPair (u v : ℕ × ℕ) :
    valPair u = valPair (u - v) * valPair (u ⊓ v) := by
  have split (x y : ℕ) : x - y + min x y = x := by omega
  change 2^u.1 * 3^u.2 =
    (2^(u.1-v.1) * 3^(u.2-v.2)) * (2^(min u.1 v.1) * 3^(min u.2 v.2))
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, split, split]

theorem OMA.solution : OMA.R_oeis_a263647_R1_H2_R1.H2 := by
  refine ⟨4200^2, ?_⟩
  rintro n hn hn' d hd _ _ large _ ⟨h2,h3⟩
  let s := n.sqrt
  let t := s / 42
  have hs : 4200 ≤ s := Nat.le_sqrt.mpr (by nlinarith)
  have ht : 42*t ≤ s := by unfold t; omega
  have ht' : s+1 ≤ 42*(t+1) := by unfold t; omega
  have h100 : 100 ≤ t := by unfold t; omega
  have many : n < (grid t).card := by
    have hc : cells.card = 24 := by decide
    rw [grid, card_product, hc, card_product, card_range, card_range]
    have hn1 : n < (s+1)^2 := by simpa [s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
    apply hn1.trans_le
    apply (Nat.pow_le_pow_left ht' 2).trans
    nlinarith [Nat.mul_le_mul_right t h100]
  letI : Fact d.Prime := ⟨hd⟩
  have two : (2 : ZMod d)^n = 1 := pow_eq_one_of_dvd_sub_one (by decide : 0 < 2) h2
  have three : (3 : ZMod d)^n = 1 := pow_eq_one_of_dvd_sub_one (by decide : 0 < 3) h3
  have root (u : ℕ × ℕ) : (valPair u : ZMod d)^n = 1 := by
    simp only [valPair, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u.1 n, Nat.mul_comm u.2 n,
        pow_mul, pow_mul, two, three, one_pow, one_pow, one_mul]
  let f := fun p => (valPair (coord t p) : ZMod d)
  have inj : Set.InjOn f (grid t) := by
    intro p hp q hq he
    let u := coord t p
    let v := coord t q
    have nz : (valPair (u ⊓ v) : ZMod d) ≠ 0 := by
      intro heq
      have hh := root (u ⊓ v)
      rw [heq, zero_pow hn.ne_zero] at hh
      exact zero_ne_one hh
    change (valPair u : ZMod d) = (valPair v : ZMod d) at he
    rw [splitPair u v, splitPair v u, inf_comm v u, Nat.cast_mul, Nat.cast_mul] at he
    have eq := mul_right_cancel₀ nz he
    have em : valPair (u-v) % d = valPair (v-u) % d :=
      (ZMod.natCast_eq_natCast_iff _ _ d).mp eq
    rw [Nat.mod_eq_of_lt ((small ht hp hq).trans_lt large),
        Nat.mod_eq_of_lt ((small ht hq hp).trans_lt large)] at em
    have hdiff : u-v = v-u := exp_pair_injective em
    apply coord_inj t hp hq
    change u = v
    have ex : u.1 - v.1 = v.1 - u.1 := congrArg Prod.fst hdiff
    have ey : u.2 - v.2 = v.2 - u.2 := congrArg Prod.snd hdiff
    exact Prod.ext (by omega) (by omega)
  have sub : (grid t).image f ⊆ Polynomial.nthRootsFinset n (1 : ZMod d) := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := mem_image.mp hy
    exact (Polynomial.mem_nthRootsFinset hn.pos _).mpr (root _)
  have le := card_le_card sub
  rw [card_image_of_injOn inj, Polynomial.nthRootsFinset_def] at le
  exact many.not_ge (le.trans (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_nthRoots _ _)))

