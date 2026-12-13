import OMAReductions.R_oeis_a250070_R1_H1_R1

/-!
# Exact multiplicative concentration at the first gap

A reduction of Hoft's single-part question to inequalities for the finite
poset of divisors of an odd integer. Write L = 2^(a+1). A gap gives a
factorization u = v W with v dense and every nonunit divisor of W larger
than Lv. The projection of a peak onto W is an antichain. For instance,
if W = p^r q^s, n is at most (1+min(r,s)) times the concentration B of v.
Combining this with the smooth competitor k < 5·3^n gives the necessary
inequality (Lv)^3 < 10·3^(2B) for v > 1, and v = 1 is impossible here.

For each n both remaining optimization questions have finite ranges.
Their objective C is a maximum of counts at the divisors themselves.
No tests of alternating sums or of minimality among sigma diagrams
are needed in either subproblem.

The active-divisor identity and the count for a power of a prime are
adapted from @skhakim, PR #284443, with the window interpretation and
small smooth competitors suggested also by @pankajarm, board #2542826.
The reduction of the unimodal case is due to @Deldor14, and the parent
case split to @MBimrose. H. F. W. Hoft's conjecture is recorded at
https://oeis.org/A250070 .
-/

namespace OMA.R_oeis_a250070_R1_H1_R1_H2_R1
open OMA.S_oeis_a250070 WidthUnimodal OMA.R_oeis_a250070_R1 Finset

private lemma width_eq_active_divisors {a u : ℕ} (hu : Odd u) (j : ℕ) :
    width (2 ^ a * u) j =
      ((u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)).card : ℤ) := by
  have hu0 : 0 < u := by rcases hu with ⟨w, rfl⟩; omega
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      (-1 : ℤ) ^ (l + 1) * t (2 ^ a * u) l =
        (if l ∣ u then (1 : ℤ) else 0) -
        (if ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d then (1 : ℤ) else 0) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    unfold t
    by_cases hodd : l % 2 = 1
    · have hl_odd : Odd l := Nat.odd_iff.mpr hodd
      have hsign : (-1 : ℤ) ^ (l + 1) = 1 := by
        rcases hl_odd with ⟨s, rfl⟩
        rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, pow_mul]; norm_num
      have hdvd : ((l : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ)) ↔ l ∣ u := by
        rw [Int.natCast_dvd_natCast]
        exact (hl_odd.coprime_two_right.pow_right a).dvd_mul_left
      have hno : ¬ ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d := by
        rintro ⟨d, _, rfl⟩
        rw [pow_succ', mul_assoc] at hodd
        omega
      rw [if_pos hodd, hsign, one_mul, if_neg hno, sub_zero, if_congr hdvd rfl rfl]
    · have hev : l % 2 = 0 := by omega
      obtain ⟨s, rfl⟩ : ∃ s, l = 2 * s := ⟨l / 2, by omega⟩
      have hs0 : 0 < s := by omega
      have hsign : (-1 : ℤ) ^ (2 * s + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hno_odd : ¬ (2 * s ∣ u) := by
        intro h
        have h2 : 2 ∣ u := (dvd_mul_right 2 s).trans h
        rcases hu with ⟨w, hw⟩; rcases h2 with ⟨v, hv⟩; omega
      have hev_iff : (((2 * s : ℕ) : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ) - ((2 * s / 2 : ℕ) : ℤ)) ↔
          ∃ d ∈ u.divisors, 2 * s = 2 ^ (a + 1) * d := by
        have hdiv2 : 2 * s / 2 = s := by omega
        rw [hdiv2]
        constructor
        · rintro ⟨z, hz⟩
          have hEq : ((2 ^ a * u : ℕ) : ℤ) = (s : ℤ) * (2 * z + 1) := by push_cast at hz ⊢; linarith
          have hz_nonneg : 0 ≤ z := by
            by_contra hneg
            have h1 : 2 * z + 1 ≤ -1 := by omega
            have h2 : (s : ℤ) * (2 * z + 1) ≤ -(s : ℤ) := by nlinarith
            have h3 : (0 : ℤ) < ((2 ^ a * u : ℕ) : ℤ) := by positivity
            omega
          let w : ℕ := (2 * z + 1).toNat
          have hw_odd : Odd w := ⟨z.toNat, by dsimp [w]; omega⟩
          have hnat : 2 ^ a * u = s * w := by
            have hcast : ((2 ^ a * u : ℕ) : ℤ) = ((s * w : ℕ) : ℤ) := by
              rw [hEq, Nat.cast_mul]; congr 1; dsimp [w]; omega
            exact_mod_cast hcast
          have h2a_dvd : 2 ^ a ∣ s := by
            have hcop : Nat.Coprime (2 ^ a) w := (hw_odd.coprime_two_right.pow_right a).symm
            exact hcop.dvd_of_dvd_mul_right ⟨u, hnat.symm⟩
          rcases h2a_dvd with ⟨d, rfl⟩
          have hdu : d ∣ u := by
            refine ⟨w, ?_⟩
            have h2a_pos : 0 < 2 ^ a := by positivity
            exact Nat.eq_of_mul_eq_mul_left h2a_pos (by linarith)
          refine ⟨d, Nat.mem_divisors.mpr ⟨hdu, hu0.ne'⟩, ?_⟩
          rw [pow_succ']; ring
        · rintro ⟨d, hd, hEq⟩
          rw [Nat.mem_divisors] at hd
          rcases hd.1 with ⟨w, hw⟩
          have hw_odd : Odd w := by
            rcases hu with ⟨t, ht⟩
            by_contra hnot
            rw [Nat.not_odd_iff_even] at hnot
            rcases hnot with ⟨v, hv⟩
            have : u = 2 * (d * v) := by rw [hw, hv]; ring
            omega
          rcases hw_odd with ⟨z, rfl⟩
          have hs_eq : s = 2 ^ a * d := by
            rw [pow_succ', mul_assoc] at hEq; omega
          refine ⟨(z : ℤ), ?_⟩
          push_cast
          have hnat : 2 ^ a * u = s * (2 * z + 1) := by rw [hw, hs_eq]; ring
          have hcast : ((2 ^ a * u : ℕ) : ℤ) = (s : ℤ) * (2 * (z : ℤ) + 1) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
      rw [if_neg hodd, hsign, if_neg hno_odd, zero_sub, if_congr hev_iff rfl rfl]
      split_ifs <;> ring
  unfold width
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : ∑ l ∈ Finset.Icc 1 j, (if l ∣ u then (1 : ℤ) else 0) =
      ((u.divisors.filter (fun d => d ≤ j)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hlj⟩, hl⟩; exact ⟨⟨hl, hu0.ne'⟩, hlj⟩
    · rintro ⟨⟨hl, _⟩, hlj⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hl hu0, hlj⟩, hl⟩
  have h2 : ∑ l ∈ Finset.Icc 1 j, (if ∃ d ∈ u.divisors, l = 2 ^ (a + 1) * d then (1 : ℤ) else 0) =
      ((u.divisors.filter (fun d => 2 ^ (a + 1) * d ≤ j)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    symm
    refine Finset.card_bij (fun d _ => 2 ^ (a + 1) * d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd.1).1 hu0
      have h2pos : 0 < 2 ^ (a + 1) := by positivity
      exact ⟨⟨by nlinarith, hd.2⟩, ⟨d, hd.1, rfl⟩⟩
    · intro d₁ _ d₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1)) hEq
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rcases hl.2 with ⟨d, hd, rfl⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hl.1.2⟩, rfl⟩
  rw [h1, h2]
  have hpart : (u.divisors.filter (fun d => d ≤ j)).card =
      (u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j)).card +
      (u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)).card := by
    have hdisj : Disjoint
        (u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j))
        (u.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (a + 1) * d)) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hd, h1⟩
      by_cases h : 2 ^ (a + 1) * d ≤ j
      · exact Or.inl ⟨hd, h1, h⟩
      · exact Or.inr ⟨hd, h1, by omega⟩
    · rintro (⟨hd, h1, _⟩ | ⟨hd, h1, _⟩) <;> exact ⟨hd, h1⟩
  have hsub : u.divisors.filter (fun d => 2 ^ (a + 1) * d ≤ j) =
      u.divisors.filter (fun d => d ≤ j ∧ 2 ^ (a + 1) * d ≤ j) := by
    ext d; simp only [Finset.mem_filter]
    have h2ge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by decide)
    constructor
    · rintro ⟨hd, hle⟩; exact ⟨hd, by nlinarith, hle⟩
    · rintro ⟨hd, _, hle⟩; exact ⟨hd, hle⟩
  rw [hsub, hpart]
  omega

private lemma divisors_prime_pow_card {p r : ℕ} (hp : p.Prime) :
    (p ^ r).divisors.card = r + 1 := by
  have hset : (p ^ r).divisors = (Finset.range (r + 1)).image (fun i => p ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range, ne_eq, pow_eq_zero_iff',
      hp.ne_zero, false_and, not_false_eq_true, and_true, Nat.dvd_prime_pow hp]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le), Finset.card_range]

/-- It suffices to maximize over close subsets of the divisor poset.
For a bound by the width it might appear necessary to restrict to sets
below the diagonal. Instead, reflect a pack across the divisor involution
if its largest member is too large. -/
private lemma realize {a u : ℕ} (hu : Odd u) (D : Finset ℕ) (ne : D.Nonempty)
    (dvd : ∀ d ∈ D, d ∣ u) (close : ∀ d ∈ D, ∀ e ∈ D, d < 2^(a+1)*e) :
    ∃ j ∈ Icc 1 (rowLen (2^a*u)), (D.card : ℤ) ≤ width (2^a*u) j := by
  let L := 2^(a+1)
  have hL : 0 < L := by unfold L; positivity
  have hu0 : 0 < u := by obtain ⟨z,hz⟩ := hu; omega
  have diag (k : ℕ) (hk : k ∣ u) (lt : k*k < L*u) : k ∈ Icc 1 (rowLen (2^a*u)) := by
    have kp := Nat.pos_of_dvd_of_pos hk hu0
    refine mem_Icc.mpr ⟨kp, (row_iff _ _).mpr ?_⟩
    rw [show 2 * (2^a*u)=L*u by unfold L; rw [pow_succ', mul_assoc]]
    have e : k * (L * (u/k)) = L*u := by rw [mul_left_comm,Nat.mul_div_cancel' hk]
    rw [←e] at lt ⊢
    exact Nat.mul_le_mul_left k (Nat.lt_of_mul_lt_mul_left lt)
  obtain ⟨k,hk,top⟩ := D.exists_max_image id ne
  change ∀ x ∈ D, x ≤ k at top
  by_cases small : k*k < L*u
  · refine ⟨k,diag k (dvd k hk) small,?_⟩
    rw [width_eq_active_divisors hu]
    norm_cast
    exact card_le_card fun d hd => mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd d hd,hu0.ne'⟩,top d hd,close k hk d hd⟩
  obtain ⟨r,hr,large⟩ := D.exists_max_image (fun x => u/x) ne
  have div (d : ℕ) (hd : d ∈ D) : d * (u/d) = u := Nat.mul_div_cancel' (dvd d hd)
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := Nat.pos_of_dvd_of_pos (dvd d hd) hu0
  have small' : u/r * (u/r) < L*u := by
    have a1 : u/r < k := by
      apply Nat.lt_of_mul_lt_mul_left (a := L*r)
      calc L*r*(u/r) = L*u := by rw [mul_assoc, div r hr]
        _ ≤ k*k := le_of_not_gt small
        _ < L*r*k := Nat.mul_lt_mul_of_pos_right (close k hk r hr) (positive k hk)
    calc u/r * (u/r) < k * (u/r) := Nat.mul_lt_mul_of_pos_right a1
            (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (dvd r hr)) hu0)
      _ < L*r*(u/r) := Nat.mul_lt_mul_of_pos_right (close k hk r hr)
            (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (dvd r hr)) hu0)
      _ = L*u := by rw [mul_assoc,div r hr]
  refine ⟨u/r,diag _ (Nat.div_dvd_of_dvd (dvd r hr)) small',?_⟩
  rw [width_eq_active_divisors hu]
  norm_cast
  apply card_le_card_of_injOn (fun x => u/x)
  · intro d hd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd d hd),hu0.ne'⟩,large d hd,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc d * (u/r) < L*r*(u/r) := Nat.mul_lt_mul_of_pos_right (close d hd r hr)
            (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (dvd r hr)) hu0)
      _ = d * (L * (u/d)) := by rw [mul_assoc,div r hr,mul_left_comm d,div d hd]
  · intro x hx y hy e
    change u/x = u/y at e
    have h := div x hx
    rw [e] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (dvd y hy)) hu0)
      (h.trans (div y hy).symm)

/-- The largest close pack can be found by testing only the divisor endpoints. -/
private lemma pack_bound {a u : ℕ} (hu : 0 < u) {D : Finset ℕ}
    (dvd : ∀ d ∈ D, d ∣ u) (close : ∀ d ∈ D, ∀ e ∈ D, d < 2^(a+1)*e) :
    D.card ≤ u.divisors.sup
      (fun j => (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) := by
  rcases D.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨k,hk,top⟩ := D.exists_max_image id ne
  refine le_trans ?_ (le_sup (f := fun j => (u.divisors.filter
    (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) (Nat.mem_divisors.mpr ⟨dvd k hk,hu.ne'⟩))
  exact card_le_card fun d hd => mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd d hd,hu.ne'⟩,
    top d hd,close k hk d hd⟩

private lemma optimal (a u : ℕ) (hu : 0 < u) :
    ∃ D : Finset ℕ, D.card = u.divisors.sup
      (fun j => (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) ∧
      (∀ d ∈ D, d ∣ u) ∧ ∀ d ∈ D, ∀ e ∈ D, d < 2^(a+1)*e := by
  let win := fun j => u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)
  have pos : u.divisors.Nonempty := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hu.ne'⟩⟩
  obtain ⟨j,hj,top⟩ := u.divisors.exists_max_image (fun x => (win x).card) pos
  refine ⟨win j, le_antisymm (le_sup (f := fun x => (win x).card) hj) (Finset.sup_le top),?_,?_⟩
  · exact fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  · exact fun d hd e he => lt_of_le_of_lt (mem_filter.mp hd).2.1 (mem_filter.mp he).2.2

private lemma exact_width {a u n : ℕ} (hu : Odd u) (hn : 1 ≤ n) :
    HasMaxWidth (2^a*u) n ↔ u.divisors.sup
      (fun j => (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) = n := by
  have pos : 0 < u := by obtain ⟨r,h⟩ := hu; omega
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  have upper (j : ℕ) : width (2^a*u) j ≤ (C a u : ℤ) := by
    rw [width_eq_active_divisors hu]
    apply Int.ofNat_le.mpr
    exact pack_bound pos (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
      (fun d hd e he => lt_of_le_of_lt (mem_filter.mp hd).2.1 (mem_filter.mp he).2.2)
  have attain (hnc : 0 < C a u) : ∃ j ∈ Icc 1 (rowLen (2^a*u)),
      width (2^a*u) j = (C a u : ℤ) := by
    obtain ⟨D,cD,dvd,close⟩ := optimal a u pos
    obtain ⟨j,hj,b⟩ := realize hu D (card_pos.mp (cD.symm ▸ hnc)) dvd close
    rw [cD] at b
    exact ⟨j,hj,le_antisymm (upper j) b⟩
  change HasMaxWidth _ _ ↔ C a u = n
  constructor
  · rintro ⟨⟨j,_,hj⟩,h⟩
    have b := upper j
    obtain ⟨i,hi,hv⟩ := attain (by omega)
    have := h i hi
    omega
  · intro h
    rw [←h]
    exact ⟨attain (by omega),fun j _ => upper j⟩

/-- Take a maximal divisor whose consecutive windows cover the whole
interval up to its last endpoint. Every factor of the cofactor then
starts beyond that interval. This argument also handles repeated factors. -/
private lemma first_gap {a u : ℕ} (hu : Odd u)
    (bad : ¬ SinglePart (2^a*u)) :
    ∃ v W : ℕ, v * W = u ∧ 0 < v ∧ 1 < W ∧
      (∀ j : ℕ, 1 ≤ j → j < 2^(a+1)*v → ∃ d, d ∣ v ∧ d ≤ j ∧ j < 2^(a+1)*d) ∧
      ∀ t, t ∣ W → 1 < t → 2^(a+1)*v < t := by
  classical
  let L := 2^(a+1)
  have pos : 0 < u := by obtain ⟨i,h⟩ := hu; omega
  let dense := fun s : ℕ => ∀ j : ℕ, 1 ≤ j → j < L*s → ∃ d, d ∣ s ∧ d ≤ j ∧ j < L*d
  have nd : ¬ dense u := by
    intro cover
    apply bad
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    let j := min i (2 * rowLen (2^a*u) - i)
    have jp : 1 ≤ j := by unfold j; omega
    have r : j ≤ rowLen (2^a*u) := by unfold j; omega
    have sq := (row_iff _ _).mp r
    rw [show 2 * (2^a*u)=L*u by unfold L; rw [pow_succ',mul_assoc]] at sq
    have ch : j < L*u := lt_of_lt_of_le (by nlinarith) sq
    obtain ⟨d,hd,lo',hi'⟩ := cover j jp ch
    change width (2^a*u) j ≠ 0
    rw [width_eq_active_divisors hu]
    have good : (u.divisors.filter (fun d => d ≤ j ∧ j < L*d)).Nonempty :=
      ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,pos.ne'⟩,lo',hi'⟩⟩
    exact_mod_cast (card_pos.mpr good).ne'
  let F := u.divisors.filter dense
  have one : 1 ∈ F := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩,
    fun j j1 jl => ⟨1,dvd_refl _,j1,jl⟩⟩
  obtain ⟨v,hv,maximal⟩ := F.exists_max_image id ⟨1,one⟩
  obtain ⟨hvu,dv⟩ := mem_filter.mp hv
  have vu := (Nat.mem_divisors.mp hvu).1
  have vp := Nat.pos_of_dvd_of_pos vu pos
  obtain ⟨W,e⟩ := vu
  have wp : 1 < W := by
    by_contra! h
    rcases show W=0 ∨ W=1 by omega with rfl|rfl
    · simp [e] at pos
    · apply nd; simpa [e] using dv
  refine ⟨v,W,e.symm,vp,wp,dv,?_⟩
  intro t ht t1
  by_contra! st
  have small : t ≤ L*v := st
  have din : dense (v*t) := by
    intro j jp jl
    by_cases left : j < L*v
    · obtain ⟨d,hd,dj,jd⟩ := dv j jp left
      exact ⟨d,dvd_mul_of_dvd_left hd t,dj,jd⟩
    have tp : 0 < t := by omega
    have low : 1 ≤ j/t := (Nat.le_div_iff_mul_le tp).mpr (by simpa using le_trans small (le_of_not_gt left))
    have high : j/t < L*v := (Nat.div_lt_iff_lt_mul tp).mpr (by rwa [mul_assoc])
    obtain ⟨d,hd,dj,jd⟩ := dv (j/t) low high
    exact ⟨d*t,Nat.mul_dvd_mul_right hd t,(Nat.le_div_iff_mul_le tp).mp dj,
      by rw [← mul_assoc]; exact (Nat.div_lt_iff_lt_mul tp).mp jd⟩
  have hit : v*t ∈ F := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨by rw [e]; exact Nat.mul_dvd_mul_left v ht,pos.ne'⟩,din⟩
  have b : v*t ≤ v := maximal _ hit
  nlinarith

/-- Project an optimal pack along `v`. The projections are pairwise
incomparable for divisibility and the spread of each fiber is unchanged. -/
private lemma project {a v W : ℕ} (vp : 0 < v) (wp : 0 < W)
    (gap : ∀ t, t ∣ W → 1 < t → 2^(a+1)*v < t) :
    let C (a u : ℕ) := u.divisors.sup fun j =>
      (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
    ∃ T : Finset ℕ, T ⊆ W.divisors ∧
      (∀ x ∈ T, ∀ y ∈ T, x < 2^(a+1)*v*y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ∣ y → x = y) ∧
      C a (v*W) ≤ C a v * T.card := by
  classical
  intro C
  obtain ⟨D,cD,dvd,close⟩ := optimal a (v*W) (Nat.mul_pos vp wp)
  have decomp (d : ℕ) (hd : d ∈ D) : ∃ s t, s ∣ v ∧ t ∣ W ∧ s*t=d := Nat.dvd_mul.mp (dvd d hd)
  choose! s t h using decomp
  let T := D.image t
  have sub : T ⊆ W.divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨(h d hd).2.1,wp.ne'⟩
  have spread : ∀ x ∈ T, ∀ y ∈ T, x < 2^(a+1)*v*y := by
    intro x hx y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    calc t d ≤ s d*t d := Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos (h d hd).1 vp)
      _ = d := (h d hd).2.2
      _ < 2^(a+1)*e := close d hd e he
      _ ≤ 2^(a+1)*v*t e := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (le_trans (h e he).2.2.symm.le
          (Nat.mul_le_mul_right (t e) (Nat.le_of_dvd vp (h e he).1)))
  refine ⟨T,sub,spread,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨z,rfl⟩ := xy
    have yz := (Nat.mem_divisors.mp (sub hy)).1
    have zp := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd yz) wp
    by_cases o : z = 1
    · simp [o]
    have g := gap z (dvd_of_mul_left_dvd yz) (by omega)
    have i := spread _ hy _ hx
    exact ((Nat.mul_le_mul_right x g.le).not_gt (by rwa [mul_comm z])).elim
  · rw [←show D.card=C a (v*W) from cD]
    apply card_le_mul_card_image_of_maps_to (f:=t) (fun x hx => mem_image_of_mem t hx)
    intro b hb
    let F := D.filter (fun d => t d=b)
    have bp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (sub hb)).1 wp
    have info (d : ℕ) (hd : d ∈ F) : s d ∣ v ∧ s d*b=d := by
      obtain ⟨hd,e⟩ := mem_filter.mp hd
      exact ⟨(h d hd).1,by rw [←e]; exact (h d hd).2.2⟩
    have inj : Set.InjOn s F := by
      intro x hx y hy xy
      exact (info x hx).2.symm.trans (by rw [xy,(info y hy).2])
    change F.card ≤ C a v
    rw [←card_image_of_injOn inj]
    apply pack_bound vp
    · intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      exact (info d hd).1
    · intro x hx y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      apply Nat.lt_of_mul_lt_mul_right (a := b)
      rw [(info d hd).2,mul_assoc,(info e he).2]
      exact close d (mem_filter.mp hd).1 e (mem_filter.mp he).1

/-- An antichain contains at most one divisor above each divisor of the
complementary factor, whenever the discarded factor is a prime power. -/
private lemma chain_bound {W p r z : ℕ} (wp : 0 < W) (hp : p.Prime) (h : W=p^r*z)
    {T : Finset ℕ} (sub : T ⊆ W.divisors)
    (anti : ∀ x ∈ T, ∀ y ∈ T, x ∣ y → x=y) : T.card ≤ z.divisors.card := by
  classical
  have split (x : ℕ) (hx : x ∈ T) : ∃ k b, b ∣ z ∧ p^k*b=x := by
    have e := (Nat.mem_divisors.mp (sub hx)).1
    rw [h] at e
    obtain ⟨a,b,aa,bb,eq⟩ := Nat.dvd_mul.mp e
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp aa
    exact ⟨k,b,bb,eq⟩
  choose! k b hb using split
  have z0 : z ≠ 0 := by intro e; simp [h,e] at wp
  apply card_le_card_of_injOn b
  · exact fun x hx => Nat.mem_divisors.mpr ⟨(hb x hx).1,z0⟩
  · intro x hx y hy eq
    have step (u : ℕ) (hu : u ∈ T) (v : ℕ) (hv : v ∈ T) (same : b u=b v)
        (le : k u ≤ k v) : u=v := by
      apply anti u hu v hv
      have d := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p le) (b u)
      rwa [(hb u hu).2,same,(hb v hv).2] at d
    rcases le_total (k x) (k y) with l|l
    · exact step x hx y hy eq l
    · exact (step y hy x hx eq.symm l).symm

/-- In the single-drop range every proper divisor fits together with 1,
whereas 1 and the whole number never occur together. -/
private lemma one_short {a u : ℕ} (hu : Odd u) (small : 2^(a+1) ≤ u)
    (large : u < 3 * 2^(a+1)) :
    u.divisors.sup
      (fun j => (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) + 1 = u.divisors.card := by
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  change C a u + 1 = u.divisors.card
  have pos : 0 < u := by obtain ⟨l,hl⟩ := hu; omega
  have mem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,pos.ne'⟩
  have one : 1 ∈ u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩
  apply le_antisymm
  · obtain ⟨D,cD,dvd,cl⟩ := optimal a u pos
    rw [←show D.card = C a u from cD]
    apply card_lt_card
    refine ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd d hd,pos.ne'⟩,?_⟩
    intro sub
    have := cl u (sub mem) 1 (sub one)
    omega
  · rw [←card_erase_add_one mem]
    apply Nat.add_le_add_right
    apply pack_bound pos
    · exact fun _ h => (Nat.mem_divisors.mp (mem_erase.mp h).2).1
    intro x hx y hy
    have yp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_erase.mp hy).2).1 pos
    obtain ⟨ne,dx⟩ := mem_erase.mp hx
    obtain ⟨t,et⟩ := (Nat.mem_divisors.mp dx).1
    have big : 3 ≤ t := by
      have odd := hu.of_dvd_nat (show t ∣ u from ⟨x,by rw [et,mul_comm]⟩)
      obtain ⟨r,hr⟩ := odd
      by_contra! h
      have := show t=1 by omega
      simp [this] at et
      exact ne et.symm
    have e : x < 2^(a+1) := by nlinarith
    exact e.trans_le (Nat.le_mul_of_pos_right _ yp)

private lemma count35 (t : ℕ) : (3^t*5 : ℕ).divisors.card = 2*(t+1) := by
  let P := (3^t : ℕ).divisors
  have h : (3^t*5 : ℕ).divisors = P ∪ P.image (fun x => x*5) := by
    ext x
    have tp : 0 < (3:ℕ)^t := by positivity
    simp only [P, mem_union,mem_image,Nat.mem_divisors]
    constructor
    · rintro ⟨d,_⟩
      obtain ⟨u,v,du,dv,rfl⟩ := Nat.dvd_mul.mp d
      rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd v dv with rfl|rfl
      · left; simpa using And.intro du tp.ne'
      · exact .inr ⟨u,⟨du,tp.ne'⟩,rfl⟩
    · intro e
      refine ⟨?_, by positivity⟩
      rcases e with d|⟨u,d,rfl⟩
      · exact dvd_mul_of_dvd_left d.1 _
      · exact Nat.mul_dvd_mul_right d.1 _
  have disj : Disjoint P (P.image fun x => x*5) := by
    refine disjoint_left.mpr ?_
    intro x hx hh
    obtain ⟨u,_,rfl⟩ := mem_image.mp hh
    have f : 5 ∣ 3^t := (dvd_mul_left 5 u).trans (Nat.mem_divisors.mp hx).1
    exact (by decide : ¬ (5:ℕ) ∣ 3) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow f)
  have pc : P.card=t+1 := divisors_prime_pow_card (by decide : Nat.Prime 3)
  rw [h,card_union_of_disjoint disj,card_image_of_injective _
    (fun _ _ e => Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5) e),pc]
  omega

/-- A uniform competitor bound. The same odd part realizes two adjacent
widths as one switches to the next larger power of two. -/
private lemma competitor {n k : ℕ} (hn : 3 ≤ n) (ht : IsTerm n k) : k < 5*3^n := by
  let r := (n-1)/2
  let v := 3^r*5
  let b := Nat.log 2 v
  have odd : Odd v := (Odd.pow (by decide : Odd 3)).mul (by decide : Odd 5)
  have vp : 0 < v := by unfold v; positivity
  have small : 2^b ≤ v := Nat.pow_log_le_self _ vp.ne'
  have large : v < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  have cardv : v.divisors.card=2*(r+1) := count35 _
  have vv : v*v=25*3^(2*r) := by unfold v; rw [two_mul,pow_add]; ring
  rcases show n = 2*r+1 ∨ n=2*r+2 by unfold r; omega with e | e
  · have bp : b = b-1+1 := by
      have lo : 5 ≤ v := Nat.le_mul_of_pos_left _ (by positivity)
      by_cases z : b=0
      · rw [z] at large; norm_num at large; omega
      omega
    have low : 2^(b-1+1) ≤ v := by rwa [←bp]
    have high : v < 3 * 2^(b-1+1) := by rw [←bp]; rw [pow_succ] at large; omega
    have near := one_short odd low high
    have good := (exact_width (a:=b-1) odd (show 1 ≤ n by omega)).mpr (by omega)
    have bound := ht.2 (show 2^(b-1)*v ∈ {z : ℕ | 1 ≤ z ∧ HasMaxWidth z n} from
      ⟨by change 0 < 2^(b-1)*v; positivity,good⟩)
    have h := Nat.mul_le_mul_right v low
    rw [pow_succ] at h
    rw [e,pow_succ]
    have h' : 0 < (3:ℕ)^(2*r) := by positivity
    nlinarith
  · have good : HasMaxWidth (2^b*v) n := by
      rw [e,show 2*r+2=v.divisors.card by omega]
      exact unimodal_max odd large.le
    have bound := ht.2 (show 2^b*v ∈ {z : ℕ | 1 ≤ z ∧ HasMaxWidth z n} from
      ⟨by change 0 < 2^b*v; positivity,good⟩)
    have h := Nat.mul_le_mul_right v small
    rw [e,pow_add]
    have h' : 0 < (3:ℕ)^(2*r) := by positivity
    nlinarith

/-- Losing any divisor or binary scale in a least example loses at least
one point of the peak. -/
private lemma strict {a u n : ℕ} (hu : Odd u) (hn : 1 ≤ n)
    (ht : IsTerm n (2^a*u)) :
    let C (a u : ℕ) := u.divisors.sup fun j =>
      (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
    ∀ b ≤ a, ∀ z, z ∣ u → b < a ∨ z < u → C b z < n := by
  intro C b ba z zu lt
  have up : 0 < u := by obtain ⟨r,h⟩ := hu; omega
  have zp := Nat.pos_of_dvd_of_pos zu up
  have h1 : C a u = n := (exact_width hu hn).mp ht.1.2
  obtain ⟨D,cD,dvd,close⟩ := optimal b z zp
  have h2 : C b z ≤ C a u := by
    rw [← show D.card = C b z from cD]
    exact pack_bound up (fun d hd => (dvd d hd).trans zu) (fun d hd e he =>
      (close d hd e he).trans_le (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ba))))
  by_contra! e
  have same : C b z = n := by omega
  have hw := (exact_width (hu.of_dvd_nat zu) hn).mpr same
  have lo := ht.2 (show 2^b*z ∈ {k : ℕ | 1 ≤ k ∧ HasMaxWidth k n} from
      ⟨by change 0 < 2^b*z; positivity,hw⟩)
  apply lo.not_gt
  rcases lt with l|l
  · exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_right (by decide) l)
      (Nat.le_of_dvd up zu) up
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) ba))
      (Nat.mul_lt_mul_of_pos_left l (by positivity))

/-- Any maximum pack must attain both extreme exponents at each prime.
Otherwise delete that prime, dividing the whole pack by it if necessary.
In particular no prime power can dominate its complementary factor. -/
private lemma balance {a u n : ℕ} (hu : Odd u) (hn : 1 ≤ n)
    (ht : IsTerm n (2^a*u)) (p r z : ℕ) (hp : p.Prime) (e : u = p^(r+1)*z) :
    p^(r+1) < 2^(a+1)*z := by
  let v := p^r*z
  have h : u = p*v := by rw [e,pow_succ',mul_assoc]
  have up : 0 < u := by obtain ⟨i,hi⟩ := hu; omega
  have vu : v ∣ u := ⟨p,by rw [h,mul_comm]⟩
  have vp := Nat.pos_of_dvd_of_pos vu up
  have pp := hp.two_le
  have st := strict hu hn ht a le_rfl v vu (.inr (by nlinarith))
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  change C a v < n at st
  obtain ⟨D,cD,dvd,cl⟩ := optimal a u up
  have sz : D.card = n := cD.trans ((exact_width hu hn).mp ht.1.2)
  obtain ⟨x,hx,xv⟩ : ∃ x ∈ D, ¬ x ∣ v := by
    by_contra! hv
    have bound : D.card ≤ C a v := pack_bound vp hv cl
    omega
  obtain ⟨y,hy,py⟩ : ∃ y ∈ D, ¬ p ∣ y := by
    by_contra! hall
    let f := fun d => d/p
    have fac (d : ℕ) (hd : d ∈ D) : p*f d=d := Nat.mul_div_cancel' (hall d hd)
    have inj : Set.InjOn f D := by
      intro x hx y hy eq
      rw [← fac x hx,eq, fac y hy]
    have bound : (D.image f).card ≤ C a v := by
      apply pack_bound vp
      · intro x hx
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
        apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rw [fac d hd,←h]; exact dvd d hd
      · intro x hx y hy
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
        obtain ⟨e,he,rfl⟩ := mem_image.mp hy
        apply Nat.lt_of_mul_lt_mul_left (a:=p)
        rw [fac d hd,mul_left_comm,fac e he]; exact cl d hd e he
    rw [card_image_of_injOn inj] at bound
    omega
  have ps : p^(r+1) ∣ x := by
    have d := dvd x hx
    rw [e] at d
    obtain ⟨m,b,hm,hb,eq⟩ := Nat.dvd_mul.mp d
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
    by_cases f : i ≤ r
    · exact (xv (eq ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow p f) hb)).elim
    · rw [←eq,show i=r+1 by omega]; exact dvd_mul_right _ _
  have yz : y ∣ z := by
    have d := dvd y hy
    rw [e] at d
    exact ((hp.coprime_iff_not_dvd.mpr py).symm.pow_right _).dvd_of_dvd_mul_left d
  have zp : 0 < z := Nat.pos_of_dvd_of_pos (by rw [e]; exact dvd_mul_left _ _) up
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (dvd x hx) up) ps)
    ((cl x hx y hy).trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd zp yz)))

/-- Two rough prime-power factors force an exponentially small prefix
relative to its concentration. In particular a sparse dense prefix cannot
be followed by a two-prime suffix. -/
private lemma two_tail {a v W n : ℕ} (B : ℕ) (vp : 0 < v)
    (hc : ∀ p r z : ℕ, p.Prime → W=p^r*z → n ≤ B*z.divisors.card)
    (gap : ∀ t, t ∣ W → 1 < t → 2^(a+1)*v < t)
    (small : 2^a*(v*W) < 5*3^n)
    (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (rp : 0 < r) (sp : 0 < s)
    (f : W=p^r*q^s) :
    (10 ≤ 2^(a+1)*v → (2^(a+1)*v)^3 < 10 * 3^(2*B)) ∧
    (5 ≤ n → 1 < B) := by
  let A := 2^(a+1)*v
  have pr : p ∣ W := by rw [f]; exact dvd_mul_of_dvd_left (dvd_pow_self _ rp.ne') _
  have qs : q ∣ W := by rw [f]; exact dvd_mul_of_dvd_right (dvd_pow_self _ sp.ne') _
  have pg : A < p := gap p pr hp.one_lt
  have qg : A < q := gap q qs hq.one_lt
  have pa := hc p r (q^s) hp f
  have qa := hc q s (p^r) hq (by rw [f,mul_comm])
  rw [divisors_prime_pow_card hq] at pa
  rw [divisors_prime_pow_card hp] at qa
  let t := min r s
  have tp : 1 ≤ t := by unfold t; omega
  have nt : n ≤ B*(t+1) := by
    unfold t; rcases le_total r s with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  constructor
  · intro ten
    by_contra! b
    have base : 10 * (3^B)^2 ≤ A^3 := by rw [← pow_mul,mul_comm B]; exact b
    have ap : 10 ≤ A := ten
    have step : 3^B ≤ A^2 := by
      by_contra! h
      have p := Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 3 ≤ 2*2)
      rw [pow_mul] at p
      have q := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    have grow (i : ℕ) (hi : 1 ≤ i) : 10 * (3^B)^(i+1) ≤ A * (A^i*A^i) := by
      induction i, hi using Nat.le_induction with
      | base => simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using base
      | succ i _ ih =>
        have inc := Nat.mul_le_mul ih step
        calc 10 * (3^B)^(i+1+1) = (10 * (3^B)^(i+1)) * 3^B := by rw [pow_succ (3^B) (i+1),mul_assoc]
          _ ≤ A * (A^i*A^i)*A^2 := inc
          _ = A * (A^(i+1)*A^(i+1)) := by rw [pow_succ]; ring
    have lb1 : A^t ≤ p^r := (Nat.pow_le_pow_left pg.le _).trans
      (Nat.pow_le_pow_right hp.pos (min_le_left _ _))
    have lb2 : A^t ≤ q^s := (Nat.pow_le_pow_left qg.le _).trans
      (Nat.pow_le_pow_right hq.pos (min_le_right _ _))
    have upper : 10*3^n ≤ A*W := by
      refine (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) nt)).trans ?_
      rw [pow_mul,f]
      exact (grow t tp).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul lb1 lb2))
    unfold A at upper
    rw [pow_succ',mul_assoc,mul_assoc] at upper
    omega
  · intro n3
    by_contra! h
    have low : n ≤ t+1 := nt.trans (by simpa using Nat.mul_le_mul_right (t+1) h)
    have a2 : 2 ≤ A := by
      unfold A; rw [pow_succ',mul_assoc]; have : 0 < 2^a*v := by positivity
      omega
    have p3 : 3 ≤ p := by omega
    have q3 : 3 ≤ q := by omega
    have lo : 3^((n-1)+(n-1)) ≤ W := by
      rw [f]
      calc 3^((n-1)+(n-1)) ≤ 3^(r+s) := Nat.pow_le_pow_right (by decide) (by unfold t at low; omega)
        _ ≤ p^r*q^s := by
          rw [pow_add]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left p3 _) (Nat.pow_le_pow_left q3 _)
    have z := Nat.le_mul_of_pos_left W (show 0 < 2^a*v by positivity)
    rw [mul_assoc] at z
    have big := (Nat.pow_le_pow_right (by decide : 0 < 3) (show n+2 ≤ (n-1)+(n-1) by omega)).trans lo
    rw [pow_add] at big
    omega

private lemma tiny {k n : ℕ} (hn : 1 ≤ n) (ht : IsTerm n k) (bad : ¬ SinglePart k) :
    5 ≤ n := by
  by_contra! h
  by_cases n3 : n=3
  · subst n
    have witness : IsTerm 3 60 := by
      have h : HasMaxWidth 60 3 := by unfold HasMaxWidth; decide +kernel
      have low : ∀ z : Fin 60, 1 ≤ z.val → ¬ HasMaxWidth z.val 3 := by
        unfold HasMaxWidth; decide +kernel
      refine ⟨⟨by decide,h⟩,?_⟩
      rintro z ⟨hz,hw⟩
      by_contra! l
      exact low ⟨z,l⟩ hz hw
    have eq := IsLeast.unique ht witness
    subst k
    apply bad
    unfold SinglePart
    decide +kernel
  · exact bad (unimodal_single ht.1.1 (small_shape ht (by omega)))

private lemma dense_min {a v : ℕ} (hv : Odd v) (vp : 1 < v)
    (dense : ∀ j : ℕ, 1 ≤ j → j < 2^(a+1)*v → ∃ d, d ∣ v ∧ d ≤ j ∧ j < 2^(a+1)*d) :
    12 ≤ 2^(a+1)*v ∧ 2 ≤ v.divisors.sup
      (fun j => (v.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card) := by
  let L := 2^(a+1)
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨d,dv,dl,dd⟩ := dense L lp (by change L < L*v; nlinarith)
  have d1 : 1 < d := by
    change L < L*d at dd
    by_contra! h
    have := Nat.mul_le_mul_left L h
    omega
  have d3 : 3 ≤ d := by obtain ⟨r,hr⟩ := hv.of_dvd_nat dv; omega
  have dL : d < L := by
    obtain ⟨r,hr⟩ := hv.of_dvd_nat dv
    unfold L at *
    rw [pow_succ'] at dl ⊢
    omega
  constructor
  · have v3 := Nat.le_of_dvd (show 0 < v by omega) dv
    change 12 ≤ L*v
    nlinarith
  · have c : ({1,d} : Finset ℕ).card = 2 := by simp [show (1:ℕ) ≠ d by omega]
    refine c.ge.trans (pack_bound (a:=a) (show 0 < v by omega) ?_ ?_)
    · simp [dv]
    intro x hx y hy
    have yl : 0 < y := by simp at hy; omega
    have xl : x < L := by simp at hx; omega
    exact xl.trans_le (Nat.le_mul_of_pos_right L yl)

/-- The first gap is already at 1. Every peak is a divisor antichain.
The candidate must have at least three distinct prime factors, since the
prime-power and two-prime cases are excluded. Find an odd part and binary
scale with smaller index and the same concentration. -/
def H1 : Prop :=
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  ∀ a W n : ℕ, Odd W → 1 < W → 5 ≤ n → C a W = n → 2^a*W < 5*3^n →
    (∀ t, t ∣ W → 1 < t → 2^(a+1) < t) →
    (∀ b ≤ a, ∀ z, z ∣ W → b < a ∨ z < W → C b z < n) →
    (∀ p r z : ℕ, p.Prime → W=p^(r+1)*z → p^(r+1) < 2^(a+1)*z) →
    (∀ p r z : ℕ, p.Prime → W=p^r*z → n ≤ z.divisors.card) →
    (∀ p r : ℕ, p.Prime → W ≠ p^r) →
    (∀ p q r s : ℕ, p.Prime → q.Prime → 0 < r → 0 < s → W ≠ p^r*q^s) →
    ∃ b z : ℕ, Odd z ∧ 2^b*z < 2^a*W ∧ C b z = n

/-- A nonempty dense prefix. The projection has to witness a concentrated
antichain of the indicated size. For a two-prime cofactor the concentration
of the prefix must be large enough to violate the power-of-three bound. -/
def H2 : Prop :=
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  ∀ a v W n : ℕ, Odd (v*W) → 1 < v → 1 < W → 5 ≤ n → C a (v*W) = n →
    2^a*(v*W) < 5*3^n → 12 ≤ 2^(a+1)*v → 2 ≤ C a v →
    (∀ j : ℕ, 1 ≤ j → j < 2^(a+1)*v → ∃ d, d ∣ v ∧ d ≤ j ∧ j < 2^(a+1)*d) →
    (∀ t, t ∣ W → 1 < t → 2^(a+1)*v < t) →
    (∀ b ≤ a, ∀ z, z ∣ v*W → b < a ∨ z < v*W → C b z < n) →
    (∀ p r z : ℕ, p.Prime → v*W=p^(r+1)*z → p^(r+1) < 2^(a+1)*z) →
    (∀ p r z : ℕ, p.Prime → W=p^r*z → n ≤ C a v * z.divisors.card) →
    (∀ p r : ℕ, p.Prime → W ≠ p^r) →
    (∀ p q r s : ℕ, p.Prime → q.Prime → 0 < r → 0 < s → W=p^r*q^s →
      (2^(a+1)*v)^3 < 10 * 3^(2*C a v)) →
    (∃ T : Finset ℕ, T ⊆ W.divisors ∧
      (∀ x ∈ T, ∀ y ∈ T, x < 2^(a+1)*v*y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ∣ y → x = y) ∧
      n ≤ C a v * T.card) →
    ∃ b z : ℕ, Odd z ∧ 2^b*z < 2^a*(v*W) ∧ C b z = n

theorem main : H1 → H2 → OMA.R_oeis_a250070_R1_H1_R1.H2 := by
  intro rough mixed n a u hn hu _ _ ht
  by_contra bad
  have n5 := tiny hn ht bad
  obtain ⟨v,W,eq,vp,wp,dense,gap⟩ := first_gap hu bad
  subst u
  let C (a u : ℕ) := u.divisors.sup fun j =>
    (u.divisors.filter (fun d => d ≤ j ∧ j < 2^(a+1)*d)).card
  have opt : C a (v*W)=n := (exact_width hu hn).mp ht.1.2
  have upper := competitor (by omega : 3 ≤ n) ht
  have del := strict hu hn ht
  have bal := balance hu hn ht
  have ww : 0 < W := by omega
  obtain ⟨T,sub,spread,anti,sz⟩ := project vp ww gap
  change C a (v*W) ≤ C a v * T.card at sz
  rw [opt] at sz
  have chains (p r z : ℕ) (hp : p.Prime) (f : W=p^r*z) : n ≤ C a v * z.divisors.card :=
    sz.trans (Nat.mul_le_mul_left _ (chain_bound ww hp f sub anti))
  have nonpower (p r : ℕ) (hp : p.Prime) (f : W=p^r) : False := by
    have lt : C a v < n := del a le_rfl v (dvd_mul_right _ _) (.inr (by nlinarith))
    have b := chains p r 1 hp (by rw [f,mul_one])
    simp at b
    exact lt.not_ge b
  have tails := two_tail (C a v) vp chains gap upper
  have challenge : ∃ b z : ℕ, Odd z ∧ 2^b*z < 2^a*(v*W) ∧ C b z=n := by
    by_cases lone : v=1
    · subst v
      have at_most_one : C a 1 ≤ 1 := by
        obtain ⟨D,e,d,_⟩ := optimal a 1 (by decide)
        have bound : D ⊆ {1} := fun x hx => mem_singleton.mpr (Nat.eq_one_of_dvd_one (d x hx))
        rw [← show D.card = C a 1 from e]
        simpa using card_le_card bound
      rw [one_mul] at hu opt upper del bal ⊢
      refine rough a W n hu wp n5 opt upper ?_ del bal ?_ nonpower ?_
      · simpa using gap
      · intro p r z hp eq
        exact (chains p r z hp eq).trans (by simpa using Nat.mul_le_mul_right z.divisors.card at_most_one)
      · intro p q r s hp hq rp sp eq
        exact at_most_one.not_gt ((tails p q r s hp hq rp sp eq).2 n5)
    · have v1 : 1 < v := by omega
      obtain ⟨ten,two⟩ := dense_min (hu.of_dvd_nat (dvd_mul_right _ _)) v1 dense
      refine mixed a v W n hu v1 wp n5 opt upper ten two dense gap del bal chains nonpower ?_
        ⟨T,sub,spread,anti,sz⟩
      exact fun p q r s hp hq rp sp eq => (tails p q r s hp hq rp sp eq).1 (by omega)
  obtain ⟨b,z,odd,lt,e⟩ := challenge
  have zp : 0 < z := by obtain ⟨r,h⟩ := odd; omega
  have good := (exact_width odd hn).mpr e
  exact lt.not_ge (ht.2 (show 2^b*z ∈ {k : ℕ | 1 ≤ k ∧ HasMaxWidth k n} from
    ⟨by change 0 < 2^b*z; positivity,good⟩))

end OMA.R_oeis_a250070_R1_H1_R1_H2_R1
