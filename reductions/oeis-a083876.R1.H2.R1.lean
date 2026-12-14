import OMAReductions.R_oeis_a083876_R1

-- Reduction oeis-a083876.R1.H2.R1 of step oeis-a083876.R1.H2
-- Credit: @para1lel
/-!
Write P for the last base tested. If a composite m passes and 4m ≤ P⁴,
then m is Carmichael. For p ∣ m with p ≤ P², a signed box gives the
whole multiplicative group modulo p. The uniqueness of the lifts of the
roots modulo p² rules out repeated factors. For p > P², distinct reduced
fractions in the box give at least P²/4 roots of X^(m/p-1) - 1, too many.

Thus one Carmichael number K with minFac K > P and 4K ≤ P⁴ suffices.
For 3 ≤ P ≤ 2^1238, `certified_range` proves minimality unconditionally.
It uses 34 overlapping ranges of validity of explicit triples. In the first
eight ranges it replaces the size bound by a check of the possible cofactors.
Small candidates were found using https://oeis.org/A083876/b083876.txt.
All arithmetic certificates, including primality, are checked in Lean.

For larger P the remaining inputs H1 and H2 are conjectural dyadic prime
correlation estimates for Chernick's forms. Their combination gives positive
mass to simultaneous primes by an exact cubic identity.
-/

namespace OMA.R_oeis_a083876_R1_H2_R1
open Finset OMA.S_oeis_a083876

/-- The union bound loses at most 1/4 for 2 and 1/2 for divisors ≥ 3,
using 1/d² ≤ 1/(d-1) - 1/d. Coordinates are stored starting at zero. -/
theorem coprime_box (P : ℕ) (hP : 2 ≤ P) :
    P^2 ≤ 4 * (((range P) ×ˢ (range P)).filter fun u => (u.1+1).Coprime (u.2+1)).card := by
  let M (d : ℕ) := (range P).filter fun a => d ∣ a+1
  let B := (range P) ×ˢ (range P)
  let good (u : ℕ × ℕ) := (u.1+1).Coprime (u.2+1)
  have sub : (B.filter (fun u => ¬good u)) ⊆
      (M 2 ×ˢ M 2) ∪ (Ico 3 (P+1)).biUnion (fun d => M d ×ˢ M d) := by
    rintro ⟨a,b⟩ h
    simp only [B,mem_filter,mem_product,mem_range,good,Nat.coprime_iff_gcd_eq_one] at h
    let d := (a+1).gcd (b+1)
    have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have dl : d ≤ a+1 := Nat.gcd_le_left _ (by omega)
    have dne : d ≠ 1 := h.2
    have hm : (a,b) ∈ M d ×ˢ M d := mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr h.1.1, Nat.gcd_dvd_left _ _⟩,
       mem_filter.mpr ⟨mem_range.mpr h.1.2, Nat.gcd_dvd_right _ _⟩⟩
    by_cases e : d = 2
    · rw [e] at hm; exact mem_union_left _ hm
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Ico.mpr (by omega),hm⟩)
  have upper := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  simp only [M,card_product,Nat.card_multiples] at upper
  have tail : 2 * (∑ d ∈ Ico 3 (P+1), (P/d)*(P/d)) ≤ P^2 := by
    suffices (∑ d ∈ Ico 3 (P+1), ((P/d : ℕ) : ℚ)^2) ≤ (P:ℚ)^2 / 2 by
      have : (2:ℚ) * (∑ d ∈ Ico 3 (P+1), ((P/d : ℕ) : ℚ)*↑(P/d)) ≤ (P:ℚ)^2 := by
        simp only [← sq]; linarith
      exact_mod_cast this
    let f (d : ℕ) : ℚ := - (P:ℚ)^2 / (d-1 : ℕ)
    calc
      _ ≤ ∑ d ∈ Ico 3 (P+1), (f (d+1) - f d) := by
        refine sum_le_sum fun d hd => ?_
        have dl := (mem_Ico.mp hd).1
        have pos : 0 < (d:ℚ) := by positivity
        have h : 0 < (d:ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
        have e : (↑(P/d) : ℚ) ≤ P / (d:ℚ) := by
          rw [le_div_iff₀ pos, mul_comm]; exact_mod_cast Nat.mul_div_le P d
        refine (pow_le_pow_left₀ (by positivity) e 2).trans ?_
        simp only [f,Nat.add_sub_cancel,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
        field_simp
        nlinarith [sq_nonneg (P:ℚ)]
      _ ≤ _ := by
        rw [sum_Ico_sub f (by omega)]
        have h : f (P+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        rw [show f 3 = -(P:ℚ)^2/2 by norm_num [f]]
        linarith
  have half : 4*((P/2)*(P/2)) ≤ P^2 := by
    rw [show 4*((P/2)*(P/2)) = (2*(P/2))^2 by ring]
    exact Nat.pow_le_pow_left (Nat.mul_div_le P 2) 2
  have total := card_filter_add_card_filter_not (s := B) good
  rw [show B.card = P^2 by simp [B,sq]] at total
  change P^2 ≤ 4 * (B.filter good).card
  omega

/-- At a prime factor p of m = pc, the exponent m can be replaced by c. -/
theorem lower_exponent {p c : ℕ} (hp : p.Prime) (hc : 1 < c) (x : ZMod p)
    (hx : x ≠ 0) (h : x^(p*c-1) = 1) : x^(c-1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  apply mul_right_cancel₀ hx
  have e : x^(p*c) = x := by
    rw [← Nat.sub_add_cancel (show 1 ≤ p*c from Nat.mul_pos hp.pos (by omega)),pow_succ,h,one_mul]
  rw [pow_mul,ZMod.pow_card] at e
  rw [← pow_succ,Nat.sub_add_cancel (by omega),e,one_mul]

/-- For p>P² the reduced fractions in the box are distinct in the field.
All are roots of X^(c-1)-1, so they bound the cofactor c from below. -/
theorem large_factor {p P c : ℕ} (hp : p.Prime) (hP : 2 ≤ P) (h : P^2 < p)
    (hc : 1 < c) (passes : ∀ a : ℕ, 1 ≤ a → a ≤ P → (a : ZMod p)^(p*c-1) = 1) :
    P^2 ≤ 4*(c-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let B := ((range P) ×ˢ (range P)).filter fun u => (u.1+1).Coprime (u.2+1)
  let f (u : ℕ × ℕ) : ZMod p := (↑(u.1+1 : ℕ)) / ↑(u.2+1 : ℕ)
  have nz (a : ℕ) (ha : a < P) : (↑(a+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro d; have := Nat.le_of_dvd (by omega) d; nlinarith
  have inj : Set.InjOn f ↑B := by
    rintro ⟨a,b⟩ hu ⟨x,y⟩ hv he
    simp only [B,SetLike.mem_coe,mem_filter,mem_product,mem_range] at hu hv
    rcases hu with ⟨⟨ha,hb⟩,hab⟩
    rcases hv with ⟨⟨hx,hy⟩,hxy⟩
    have cross : (a+1)*(y+1) = (x+1)*(b+1) := by
      have hl (i j : ℕ) (hi : i < P) (hj : j < P) : (i+1)*(j+1) < p :=
        (Nat.mul_le_mul (show i+1 ≤ P from hi) (show j+1 ≤ P from hj)).trans_lt (by rwa [← sq])
      refine Nat.ModEq.eq_of_lt_of_lt ?_ (hl a y ha hy) (hl x b hx hb)
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]
      exact (div_eq_div_iff (nz b hb) (nz y hy)).mp he
    have eq := Nat.dvd_antisymm (hab.dvd_of_dvd_mul_right (cross ▸ dvd_mul_right (a+1) (y+1) : a+1 ∣ (x+1)*(b+1)))
      (hxy.dvd_of_dvd_mul_right (cross.symm ▸ dvd_mul_right (x+1) (b+1) : x+1 ∣ (a+1)*(y+1)))
    rw [eq] at cross
    have := Nat.eq_of_mul_eq_mul_left (by omega) cross
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have sub : B.image f ⊆ (Polynomial.nthRoots (c-1) (1 : ZMod p)).toFinset := by
    intro z hz
    obtain ⟨⟨a,b⟩,hu,rfl⟩ := mem_image.mp hz
    simp only [B,mem_filter,mem_product,mem_range] at hu
    have root (i : ℕ) (hi : i < P) := lower_exponent hp hc _ (nz i hi) (passes _ (by omega) hi)
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots (by omega)]
    unfold f
    dsimp only
    rw [div_pow,root a hu.1.1,root b hu.1.2,div_one]
  have bound := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  rw [card_image_of_injOn inj] at bound
  exact (coprime_box P hP).trans (Nat.mul_le_mul_left _ bound)

/-- All differences from the small box pass, including negative differences. -/
theorem diff_pow {P m d : ℕ} (odd : Odd m)
    (passes : ∀ b : ℕ, 1 ≤ b → b ≤ P → (b : ZMod d)^(m-1) = 1)
    (i j : ℕ) (hi : i ≤ P) (hj : j ≤ P) (ne : i ≠ j) :
    ((i : ZMod d) - j)^(m-1) = 1 := by
  have h : Even (m-1) := by obtain ⟨k,rfl⟩ := odd; exact ⟨k,by omega⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [← neg_sub (j : ZMod d) (i : ZMod d), h.neg_pow, ← Nat.cast_sub lt.le]
    exact passes _ (by omega) (by omega)
  rw [← Nat.cast_sub gt.le]
  exact passes _ (by omega) (by omega)

/-- The (P+1)² points of the box collide under (i,j) ↦ i+xj. -/
theorem small_factor {P p m : ℕ} (hp : p.Prime) (rough : P < p) (h : p ≤ P^2)
    (odd : Odd m) (passes : ∀ b : ℕ, 1 ≤ b → b ≤ P → (b : ZMod p)^(m-1) = 1)
    (x : ZMod p) (hx : x ≠ 0) : x^(m-1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f (u : Fin (P+1) × Fin (P+1)) := (u.1.val : ZMod p) + x * u.2.val
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]; nlinarith)
  have rel : (a.val : ZMod p) - c.val = x * ((d.val : ZMod p) - b.val) := by
    dsimp [f] at eq
    rw [mul_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
  have same (i j : Fin (P+1)) : (i.val : ZMod p) - j.val = 0 → i = j := fun e =>
    Fin.ext (((ZMod.natCast_eq_natCast_iff ..).mp (sub_eq_zero.mp e)).eq_of_lt_of_lt (by omega) (by omega))
  have nb : (d.val : ZMod p) - b.val ≠ 0 := by
    intro he
    rw [he,mul_zero] at rel
    exact hne (Prod.ext (same _ _ rel) (same _ _ he).symm)
  have db : d.val ≠ b.val := fun e => nb (by rw [e,sub_self])
  have ac : a.val ≠ c.val := fun e => (mul_ne_zero hx nb) (by rw [← rel,e,sub_self])
  have r := diff_pow odd passes _ _ (by omega) (by omega) ac
  rw [rel,mul_pow,diff_pow odd passes _ _ (by omega) (by omega) db,mul_one] at r
  exact r

private theorem linear_pow {R : Type*} [CommRing R] (x y : R) (hy : y*y = 0) (n : ℕ) :
    (x+y)^(n+1) = x^(n+1) + (n+1 : ℕ)*y*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+y),ih]
    push_cast
    linear_combination ((n:R)+1)*x^n * hy

/-- A repeated prime p≤P² would give two distinct lifts of one residue,
both fixed by the m-th power. The derivative is zero modulo p. -/
theorem no_repeat {p m P : ℕ} (hp : p.Prime) (rough : P < p) (sq : p ≤ P^2)
    (hm : 1 < m) (odd : Odd m) (dv : p*p ∣ m)
    (passes : ∀ b : ℕ, 1 ≤ b → b ≤ P → (b : ZMod (p*p))^(m-1) = 1) : False := by
  have pp : 0 < P := by nlinarith [hp.pos]
  have r0 : 0 < p%P := by
    by_contra! ht
    have := (hp.dvd_iff_eq (show P ≠ 1 by rintro rfl; norm_num at sq; omega)).mp
      (Nat.dvd_of_mod_eq_zero (by omega : p%P = 0))
    omega
  let x := -(↑(p%P) : ZMod (p*p))
  let y := (p : ZMod (p*p))
  have yy : y*y = 0 := by unfold y; rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  have my : (m : ZMod (p*p))*y = 0 := by rw [(ZMod.natCast_eq_zero_iff ..).mpr dv,zero_mul]
  have he : x+y = (P : ZMod (p*p)) * ↑(p/P) := by
    have g := congrArg (fun n : ℕ => (n : ZMod (p*p))) (Nat.mod_add_div p P)
    simp only [Nat.cast_add,Nat.cast_mul] at g
    unfold x y; rw [← g,neg_add_cancel_left]
  have ex : x^(m-1) = 1 := by
    have := diff_pow odd passes 0 (p%P) (by omega) (Nat.mod_lt _ pp).le (by omega)
    simpa [x] using this
  have ey : (x+y)^(m-1) = 1 := by
    rw [he,mul_pow,passes _ pp le_rfl,passes _ (Nat.div_pos rough.le pp)
      (Nat.div_le_of_le_mul (by rwa [← _root_.sq])),one_mul]
  have hh := linear_pow x y yy (m-1)
  rw [pow_succ,pow_succ x,ex,ey,Nat.sub_add_cancel hm.le,my,zero_mul,add_zero,one_mul,one_mul] at hh
  have zy : y = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  have d := (ZMod.natCast_eq_zero_iff p (p*p)).mp zy
  have := Nat.le_of_dvd hp.pos d
  nlinarith [hp.two_le]

/-- Only factors larger than the square of the test bound still need checking.
For such a factor we ask for squarefreeness and Korselt divisibility. -/
theorem assemble {m P : ℕ} (hP : 2 ≤ P) (hm : 1 < m) (comp : ¬m.Prime)
    (test : ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1)
    (huge : ∀ p c : ℕ, p.Prime → P^2 < p → 1 < c → m = p*c → c.Coprime P.factorial →
      (∀ a : ℕ, 1 ≤ a → a ≤ P → (a : ZMod p)^(p*c-1) = 1) →
      ¬p*p ∣ m ∧ p-1 ∣ m-1) : isCarmichael m := by
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : P < p := by
    by_contra! h
    have d := (Nat.dvd_mod_iff hd).mpr (dvd_pow_self p (by omega : m-1 ≠ 0))
    rw [test p hp.two_le h] at d
    exact hp.not_dvd_one d
  have odd : Odd m := by
    apply Nat.odd_iff.mpr
    have : ¬2 ∣ m := fun d => (rough 2 Nat.prime_two d).not_ge hP
    omega
  have cast {d : ℕ} (hd : d ∣ m) (a : ℕ) (ha : 1 ≤ a) (haP : a ≤ P) : (a : ZMod d)^(m-1) = 1 := by
    by_cases e : a = 1
    · simp [e]
    have h : a^(m-1) ≡ 1 [MOD m] := (test a (by omega) haP).trans (Nat.mod_eq_of_lt hm).symm
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd hd)
  have aux (p : ℕ) (hp : p.Prime) (hd : p ∣ m) (hl : P^2 < p) : ¬p*p ∣ m ∧ p-1 ∣ m-1 := by
    obtain ⟨c,e⟩ := hd
    have hc : 1 < c := by
      by_contra! lt
      interval_cases c
      · rw [mul_zero] at e; omega
      · rw [mul_one] at e; exact comp (e.symm ▸ hp)
    have cop := (Nat.coprime_factorial_iff hm.ne').mpr
      (rough m.minFac (Nat.minFac_prime hm.ne') (Nat.minFac_dvd m))
    refine huge p c hp hl hc e (cop.of_dvd_left (e.symm ▸ dvd_mul_left c p)) ?_
    intro a ha haP
    simpa only [e] using cast (show p ∣ m by rw [e]; exact dvd_mul_right _ _) a ha haP
  have sf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hsq
    have hd := dvd_trans (dvd_mul_right p p) hsq
    rcases le_or_gt p (P^2) with hl | hl
    · exact no_repeat hp (rough _ hp hd) hl hm odd hsq (cast hsq)
    exact (aux _ hp hd hl).1 hsq
  refine ⟨hm,comp,?_⟩
  intro b hb
  have b0 : 0 < b := Nat.pos_of_ne_zero (fun e => hm.ne' (by simpa [e] using hb))
  have one := Nat.one_le_pow (m-1) b b0
  have h : 1 ≡ b^(m-1) [MOD m] := by
    apply (Nat.modEq_iff_dvd' one).mpr
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sf]
    refine prod_primes_dvd _ (fun q h => (Nat.prime_of_mem_primeFactors h).prime) ?_
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have co := hb.of_dvd_right hd
    apply (Nat.modEq_iff_dvd' one).mp
    rcases le_or_gt p (P^2) with hl | hl
    · have nz : (b : ZMod p) ≠ 0 := fun h => (hp.coprime_iff_not_dvd.mp co.symm)
        ((ZMod.natCast_eq_zero_iff ..).mp h)
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      exact (small_factor hp (rough _ hp hd) hl odd (cast hd) _ nz).symm
    obtain ⟨u,hu⟩ := (aux _ hp hd hl).2
    rw [hu,pow_mul]
    simpa using ((Nat.ModEq.pow_card_sub_one_eq_one hp co).pow u).symm
  exact Eq.trans h.symm (Nat.mod_eq_of_lt hm)

/-- A non-Carmichael composite passing all bases through P exceeds P⁴/4. -/
theorem quartic {P m : ℕ} (hP : 2 ≤ P) (hm : 1 < m) (hc : ¬m.Prime)
    (test : ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) (bound : 4*m ≤ P^4) :
    isCarmichael m := by
  apply assemble hP hm hc test
  intro p c hp hl hc e _ passed
  have h := large_factor hp hP hl hc passed
  have d : P^2 < 4*c := by omega
  exact False.elim (bound.not_gt (calc
    P^4 = P^2 * P^2 := by ring
    _ < p * (4*c) := Nat.mul_lt_mul_of_lt_of_lt hl d
    _ = 4*m := by rw [e]; ring))

/-- In the short initial range enumerate cofactors c rather than composites m.
At each c only prime divisors of a gcd of at most four powers need testing. -/
theorem short_check (P K : ℕ) (hP : 3 ≤ P)
    (h : (List.range (K/(P^2+1)+1)).all (fun c =>
      if 1 < c ∧ c.Coprime P.factorial then
        let a := min 5 P
        let b := min 7 P
        let g := ((2^(c-1)-1 : ℕ).gcd (3^(c-1)-1)).gcd
          ((a^(c-1)-1).gcd (b^(c-1)-1))
        g.primeFactorsList.all (fun p => decide (p ≤ P^2 ∨ K < p*c ∨
          (¬p ∣ c ∧ p-1 ∣ c-1) ∨ (p ∣ c ∧ 2^(p*c-1) % (p*p) ≠ 1)))
      else true) = true) :
    ∀ m : ℕ, m ≤ K → 1 < m → ¬m.Prime →
      (∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) → isCarmichael m := by
  intro m bound hm comp test
  apply assemble (by omega : 2 ≤ P) hm comp test
  intro p c hp hl hc e cop passed
  have cp : c < K/(P^2+1)+1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [mul_comm]; exact (Nat.mul_le_mul_right c hl).trans (e ▸ bound)))
  have row := List.all_eq_true.mp h c (List.mem_range.mpr cp)
  rw [if_pos ⟨hc,cop⟩] at row
  let a := min 5 P
  let b := min 7 P
  let g := ((2^(c-1)-1 : ℕ).gcd (3^(c-1)-1)).gcd ((a^(c-1)-1).gcd (b^(c-1)-1))
  have divides (x : ℕ) (lo : 1 ≤ x) (hi : x ≤ P) : p ∣ x^(c-1)-1 := by
    have nz : (x : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]; intro d; have := Nat.le_of_dvd lo d; nlinarith
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ lo)).mp
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact (lower_exponent hp hc _ nz (passed x lo hi)).symm
  have hd : p ∣ g := Nat.dvd_gcd (Nat.dvd_gcd (divides 2 (by decide) (by omega))
    (divides 3 (by decide) hP)) (Nat.dvd_gcd (divides a (by unfold a; omega) (min_le_right ..))
      (divides b (by unfold b; omega) (min_le_right ..)))
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _
    (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))))
  have d := of_decide_eq_true (List.all_eq_true.mp row p
    ((Nat.mem_primeFactorsList pos.ne').mpr ⟨hp,hd⟩))
  change p ≤ P^2 ∨ K < p*c ∨ (¬p ∣ c ∧ p-1 ∣ c-1) ∨ (p ∣ c ∧ 2^(p*c-1) % (p*p) ≠ 1) at d
  rcases (d.resolve_left hl.not_ge).resolve_left (by omega) with ⟨nd,div⟩ | ⟨dv,fail⟩
  · constructor
    · rw [e]; exact fun h => nd (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
    · have eq : (p-1)*c + c = p*c := by
        simpa only [add_mul,one_mul] using congrArg (fun z : ℕ => z*c) (Nat.sub_add_cancel hp.one_le)
      rw [e,show p*c-1 = (p-1)*c + (c-1) by omega]
      exact dvd_add (dvd_mul_right _ _) div
  · have ds : p*p ∣ m := by rw [e]; exact Nat.mul_dvd_mul_left p dv
    have t : 2^(m-1) ≡ 1 [MOD m] := (test 2 le_rfl (by omega)).trans (Nat.mod_eq_of_lt hm).symm
    apply False.elim; apply fail
    rw [← e]
    exact Eq.trans (t.of_dvd ds) (Nat.mod_eq_of_lt (by nlinarith [hp.two_le] : 1 < p*p))

/-- A squarefree triple with Korselt divisibility supplies an upper bound
simultaneously for every cutoff below its first prime. -/
theorem triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (a : p-1 ∣ p*q*r-1) (b : q-1 ∣ p*q*r-1)
    (c : r-1 ∣ p*q*r-1) : isCarmichael (p*q*r) ∧ p ≤ (p*q*r).minFac := by
  have h1 : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have h2 : 1 < p*q*r := by nlinarith [hr.two_le]
  have hpq := (Nat.coprime_primes hp hq).mpr pq.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have hqr := (Nat.coprime_primes hq hr).mpr qr.ne
  refine ⟨⟨h2,Nat.not_prime_mul h1.ne' hr.ne_one,?_⟩,?_⟩
  · intro x co
    have xpos : 0 < x := Nat.pos_of_ne_zero (fun e => h2.ne' (by simpa [e] using co))
    have one := Nat.one_le_pow (p*q*r-1) x xpos
    have aux {d : ℕ} (prime : d.Prime) (hd : d ∣ p*q*r) (exp : d-1 ∣ p*q*r-1) :
        d ∣ x^(p*q*r-1)-1 := by
      apply (Nat.modEq_iff_dvd' one).mp
      obtain ⟨t,ht⟩ := exp
      rw [ht,pow_mul]
      simpa using ((Nat.ModEq.pow_card_sub_one_eq_one prime (co.of_dvd_right hd)).pow t).symm
    have hd := (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd (aux hp (by simp [mul_assoc]) a)
        (aux hq (dvd_mul_of_dvd_left (dvd_mul_left ..) _) b)) (aux hr (dvd_mul_left ..) c)
    exact Eq.trans ((Nat.modEq_iff_dvd' one).mpr hd).symm (Nat.mod_eq_of_lt h2)
  · have d := Nat.minFac_prime h2.ne'
    have dv := Nat.minFac_dvd (p*q*r)
    rw [d.dvd_mul,d.dvd_mul,hp.dvd_iff_eq d.ne_one,hq.dvd_iff_eq d.ne_one,hr.dvd_iff_eq d.ne_one] at dv
    omega

theorem winning {P K : ℕ} (hk : isCarmichael K) (rough : P < K.minFac)
    (cert : ∀ m : ℕ, m ≤ K → 1 < m → ¬m.Prime →
      (∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) → isCarmichael m) :
    ∃ m : ℕ, (1 < m ∧ ¬m.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) ∧
      isCarmichael m ∧ ∀ j : ℕ, (1 < j ∧ ¬j.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(j-1) % j = 1) → m ≤ j := by
  let S := {m : ℕ | 1 < m ∧ ¬m.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1}
  have mem : K ∈ S := ⟨hk.1,hk.2.1,fun b hb h => hk.2.2 b (Nat.coprime_of_lt_minFac (by omega) (h.trans_lt rough)).symm⟩
  have a := Nat.sInf_mem (s := S) ⟨K,mem⟩
  exact ⟨sInf S,a,cert _ (Nat.sInf_le mem) a.1 a.2.1 a.2.2,fun _ h => Nat.sInf_le (s := S) h⟩

theorem covers {A U p q r : ℕ} (h : isCarmichael (p*q*r) ∧ p ≤ (p*q*r).minFac)
    (u : U ≤ p) (cert : ∀ m : ℕ, m ≤ p*q*r → 1 < m → ¬m.Prime →
      (∀ b : ℕ, 2 ≤ b → b ≤ A → b^(m-1) % m = 1) → isCarmichael m) :
    ∀ P : ℕ, A ≤ P → P < U →
    ∃ m : ℕ, (1 < m ∧ ¬m.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) ∧
      isCarmichael m ∧ ∀ j : ℕ, (1 < j ∧ ¬j.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(j-1) % j = 1) → m ≤ j := by
  intro P lo hi
  exact winning h.1 ((hi.trans_le u).trans_le h.2) fun m le hm hc test =>
    cert m le hm hc (fun b hb h => test b hb (h.trans lo))

theorem from_size {P K : ℕ} (hp : 2 ≤ P) (size : 4*K ≤ P^4) :
    ∀ m : ℕ, m ≤ K → 1 < m → ¬m.Prime →
      (∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) → isCarmichael m :=
  fun _ h hm hc test => quartic hp hm hc test ((Nat.mul_le_mul_left _ h).trans size)

-- Factorial coprimality in short blocks. Inspired by the small-prime
-- criterion in A002145.R3 (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/reductions/oeis-a002145.R3.lean#L8-L14
private theorem block_prime (n d : ℕ) (lo : 1 < n) (hi : n < (d*80+1)^2)
    (co : ∀ i : Fin d, n.gcd ((i.val*80+1).ascFactorial 80) = 1) : n.Prime := by
  have h (j : ℕ) (hj : j ≤ d) : n.Coprime (j*80).factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.factorial_mul_ascFactorial, Nat.coprime_mul_iff_right]
      exact ⟨ih (by omega),co ⟨j,hj⟩⟩
  by_contra hn
  have hp := Nat.minFac_prime lo.ne'
  have bound : n.minFac ≤ d*80 := by
    by_contra! lt
    exact hi.not_ge ((Nat.pow_le_pow_left lt 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  exact hp.coprime_iff_not_dvd.mp ((h d le_rfl).symm.of_dvd_left
    (Nat.dvd_factorial hp.pos bound)) (Nat.minFac_dvd n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40cbb159d0bbac685afa86130567b8e8a248b37c/proofs/ProthPrime.proth_primality_criterion.lean#L6-L34 (via LTS Wiki)
-- Adapted from our A208249 certificates. Compute the power by repeated squaring.
private theorem proth (k m a t : ℕ) (hk : 0 < k) (hkn : k < 2^(m+1)) (hb : k*2^m < 2^t)
    (test : let N := k*2^(m+1)+1
            let powRem := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
              (fun _ prev n => let r := prev (n/2)
                               if n%2 = 0 then r*r%N else r*r*a%N)
            powRem t (k*2^m) + 1 = N) : (k*2^(m+1)+1).Prime := by
  let N := k*2^(m+1)+1
  let F := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev n => let r := prev (n/2)
                     if n%2 = 0 then r*r%N else r*r*a%N)
  have cast (u n : ℕ) (hn : n < 2^u) : (F u n : ZMod N) = (a : ZMod N)^n := by
    induction u generalizing n with
    | zero => rw [show n = 0 by simpa using hn,pow_zero]; exact Nat.cast_one
    | succ u ih =>
      rw [pow_succ] at hn
      have e := ih (n/2) (by omega)
      change (↑(if n%2 = 0 then F u (n/2)*F u (n/2)%N else F u (n/2)*F u (n/2)*a%N) : ZMod N) = _
      by_cases he : n%2 = 0
      · rw [if_pos he,ZMod.natCast_mod,Nat.cast_mul,e,← pow_add]; congr 1; omega
      · rw [if_neg he,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,e,← pow_add,← pow_succ]; congr 1; omega
  have hpow : N = 2*(k*2^m)+1 := by unfold N; ring
  have hpos : 0 < k*2^m := Nat.mul_pos hk (by positivity)
  have oddN : Odd N := ⟨k*2^m,by omega⟩
  change N.Prime
  by_contra hnp
  have hq := Nat.minFac_prime (by omega : N ≠ 1)
  have hqd := Nat.minFac_dvd N
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hd : N ∣ (a ^ k) ^ (2 ^ m) + 1 := by
    change F t (k*2^m) + 1 = N at test
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [← pow_mul,← cast t _ hb,← Nat.cast_add_one,test,ZMod.natCast_self]
  obtain ⟨c | c,hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq
    (oddN.ne_two_of_dvd_nat hqd) (hqd.trans hd)
  · exact hq.ne_one (by simpa using hc)
  · rw [Nat.succ_mul] at hc
    have bound : 2^(m+1)+1 ≤ N.minFac := by omega
    have e : N = k*2^(m+1)+1 := rfl
    nlinarith [Nat.mul_self_le_mul_self bound,Nat.mul_le_mul_right (2^(m+1)) hkn.le]

/- Unconditional range, parameterized by the bound on bases, which need not be prime. -/
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16000 in
theorem certified_range (P : ℕ) (l0 : 3 ≤ P) (hi : P ≤ 2^1238) :
    ∃ m : ℕ, (1 < m ∧ ¬m.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(m-1) % m = 1) ∧
      isCarmichael m ∧ ∀ j : ℕ, (1 < j ∧ ¬j.Prime ∧ ∀ b : ℕ, 2 ≤ b → b ≤ P → b^(j-1) % j = 1) → m ≤ j := by
  by_cases u0 : P < 5
  · have h0 := triple (p := 5) (q := 13) (r := 17)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 3) (U := 5) h0 (by decide +kernel) (short_check 3 1105 (by decide) (by decide +kernel)) P l0 u0
  have l1 := le_of_not_gt u0
  by_cases u1 : P < 7
  · have h1 := triple (p := 7) (q := 13) (r := 19)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 5) (U := 7) h1 (by decide +kernel) (short_check 5 1729 (by decide) (by decide +kernel)) P l1 u1
  have l2 := le_of_not_gt u1
  by_cases u2 : P < 13
  · have h2 := triple (p := 13) (q := 37) (r := 61)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 7) (U := 13) h2 (by decide +kernel) (short_check 7 29341 (by decide) (by decide +kernel)) P l2 u2
  have l3 := le_of_not_gt u2
  by_cases u3 : P < 17
  · have h3 := triple (p := 17) (q := 41) (r := 233)
      (by decide +kernel)
      (by decide +kernel)
      (block_prime 233 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 13) (U := 17) h3 (by decide +kernel) (short_check 13 162401 (by decide) (by decide +kernel)) P l3 u3
  have l4 := le_of_not_gt u3
  by_cases u4 : P < 41
  · have h4 := triple (p := 41) (q := 61) (r := 101)
      (by decide +kernel)
      (by decide +kernel)
      (block_prime 101 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 17) (U := 41) h4 (by decide +kernel) (short_check 17 252601 (by decide) (by decide +kernel)) P l4 u4
  have l5 := le_of_not_gt u4
  by_cases u5 : P < 43
  · have h5 := triple (p := 43) (q := 127) (r := 211)
      (by decide +kernel)
      (block_prime 127 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 211 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 41) (U := 43) h5 (by decide +kernel) (short_check 41 1152271 (by decide) (by decide +kernel)) P l5 u5
  have l6 := le_of_not_gt u5
  by_cases u6 : P < 53
  · have h6 := triple (p := 53) (q := 79) (r := 599)
      (by decide +kernel)
      (by decide +kernel)
      (block_prime 599 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 43) (U := 53) h6 (by decide +kernel) (short_check 43 2508013 (by decide) (by decide +kernel)) P l6 u6
  have l7 := le_of_not_gt u6
  by_cases u7 : P < 67
  · have h7 := triple (p := 101) (q := 151) (r := 251)
      (block_prime 101 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 151 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 251 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 53) (U := 67) h7 (by decide +kernel) (short_check 53 3828001 (by decide) (by decide +kernel)) P l7 u7
  have l8 := le_of_not_gt u7
  by_cases u8 : P < 101
  · have h8 := triple (p := 101) (q := 151) (r := 251)
      (block_prime 101 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 151 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 251 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 67) (U := 101) h8 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l8 u8
  have l9 := le_of_not_gt u8
  by_cases u9 : P < 151
  · have h9 := triple (p := 151) (q := 211) (r := 541)
      (block_prime 151 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 211 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 541 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 101) (U := 151) h9 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l9 u9
  have l10 := le_of_not_gt u9
  by_cases u10 : P < 281
  · have h10 := triple (p := 281) (q := 421) (r := 701)
      (block_prime 281 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 421 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 701 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 151) (U := 281) h10 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l10 u10
  have l11 := le_of_not_gt u10
  by_cases u11 : P < 617
  · have h11 := triple (p := 617) (q := 661) (r := 1013)
      (block_prime 617 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 661 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 1013 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 281) (U := 617) h11 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l11 u11
  have l12 := le_of_not_gt u11
  by_cases u12 : P < 2161
  · have h12 := triple (p := 2161) (q := 2341) (r := 6301)
      (block_prime 2161 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 2341 1 (by decide) (by decide) (by decide +kernel))
      (block_prime 6301 1 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 617) (U := 2161) h12 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l12 u12
  have l13 := le_of_not_gt u12
  by_cases u13 : P < 7561
  · have h13 := triple (p := 7561) (q := 8101) (r := 16741)
      (block_prime 7561 2 (by decide) (by decide) (by decide +kernel))
      (block_prime 8101 2 (by decide) (by decide) (by decide +kernel))
      (block_prime 16741 2 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 2161) (U := 7561) h13 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l13 u13
  have l14 := le_of_not_gt u13
  by_cases u14 : P < 51217
  · have h14 := triple (p := 51217) (q := 102433) (r := 153649)
      (block_prime 51217 3 (by decide) (by decide) (by decide +kernel))
      (block_prime 102433 4 (by decide) (by decide) (by decide +kernel))
      (block_prime 153649 5 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 7561) (U := 51217) h14 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l14 u14
  have l15 := le_of_not_gt u14
  by_cases u15 : P < 655717
  · have h15 := triple (p := 655717) (q := 1311433) (r := 1967149)
      (block_prime 655717 11 (by decide) (by decide) (by decide +kernel))
      (block_prime 1311433 15 (by decide) (by decide) (by decide +kernel))
      (block_prime 1967149 18 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 51217) (U := 655717) h15 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l15 u15
  have l16 := le_of_not_gt u15
  by_cases u16 : P < 16842307
  · have h16 := triple (p := 16842307) (q := 33684613) (r := 50526919)
      (block_prime 16842307 52 (by decide) (by decide) (by decide +kernel))
      (block_prime 33684613 73 (by decide) (by decide) (by decide +kernel))
      (block_prime 50526919 89 (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 655717) (U := 16842307) h16 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l16 u16
  have l17 := le_of_not_gt u16
  by_cases u17 : P < 825753601
  · have h17 := triple (p := 825753601) (q := 1651507201) (r := 2477260801)
      (Eq.mpr (congrArg Nat.Prime (show 825753601 = 3150*2^18+1 by decide +kernel)) (proth 3150 17 11 30 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1651507201 = 6300*2^18+1 by decide +kernel)) (proth 6300 17 13 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 2477260801 = 9450*2^18+1 by decide +kernel)) (proth 9450 17 13 32 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 16842307) (U := 825753601) h17 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l17 u17
  have l18 := le_of_not_gt u17
  by_cases u18 : P < 178274697217
  · have h18 := triple (p := 178274697217) (q := 356549394433) (r := 534824091649)
      (Eq.mpr (congrArg Nat.Prime (show 178274697217 = 10626*2^24+1 by decide +kernel)) (proth 10626 23 5 38 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 356549394433 = 21252*2^24+1 by decide +kernel)) (proth 21252 23 5 39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 534824091649 = 31878*2^24+1 by decide +kernel)) (proth 31878 23 31 39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 825753601) (U := 178274697217) h18 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l18 u18
  have l19 := le_of_not_gt u18
  by_cases u19 : P < 325305117966337
  · have h19 := triple (p := 325305117966337) (q := 650610235932673) (r := 975915353899009)
      (Eq.mpr (congrArg Nat.Prime (show 325305117966337 = 151482*2^31+1 by decide +kernel)) (proth 151482 30 5 49 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 650610235932673 = 302964*2^31+1 by decide +kernel)) (proth 302964 30 5 50 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 975915353899009 = 454446*2^31+1 by decide +kernel)) (proth 454446 30 7 50 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 178274697217) (U := 325305117966337) h19 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l19 u19
  have l20 := le_of_not_gt u19
  by_cases u20 : P < 7115968886222094337
  · have h20 := triple (p := 7115968886222094337) (q := 14231937772444188673) (r := 21347906658666283009)
      (Eq.mpr (congrArg Nat.Prime (show 7115968886222094337 = 50562*2^47+1 by decide +kernel)) (proth 50562 46 5 63 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 14231937772444188673 = 101124*2^47+1 by decide +kernel)) (proth 101124 46 5 64 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 21347906658666283009 = 151686*2^47+1 by decide +kernel)) (proth 151686 46 7 65 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 325305117966337) (U := 7115968886222094337) h20 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l20 u20
  have l21 := le_of_not_gt u20
  by_cases u21 : P < 81834368396993998356481
  · have h21 := triple (p := 81834368396993998356481) (q := 163668736793987996712961) (r := 245503105190981995069441)
      (Eq.mpr (congrArg Nat.Prime (show 81834368396993998356481 = 70980*2^60+1 by decide +kernel)) (proth 70980 59 23 77 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 163668736793987996712961 = 141960*2^60+1 by decide +kernel)) (proth 141960 59 11 78 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 245503105190981995069441 = 212940*2^60+1 by decide +kernel)) (proth 212940 59 17 78 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 7115968886222094337) (U := 81834368396993998356481) h21 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l21 u21
  have l22 := le_of_not_gt u21
  by_cases u22 : P < 406895416662613429105905893377
  · have h22 := triple (p := 406895416662613429105905893377) (q := 813790833325226858211811786753) (r := 1220686249987840287317717680129)
      (Eq.mpr (congrArg Nat.Prime (show 406895416662613429105905893377 = 10518*2^85+1 by decide +kernel)) (proth 10518 84 5 99 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 813790833325226858211811786753 = 21036*2^85+1 by decide +kernel)) (proth 21036 84 5 100 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1220686249987840287317717680129 = 31554*2^85+1 by decide +kernel)) (proth 31554 84 11 100 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 81834368396993998356481) (U := 406895416662613429105905893377) h22 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l22 u22
  have l23 := le_of_not_gt u22
  by_cases u23 : P < 30058055663636689982264265142173697
  · have h23 := triple (p := 30058055663636689982264265142173697) (q := 60116111327273379964528530284347393) (r := 90174166990910069946792795426521089)
      (Eq.mpr (congrArg Nat.Prime (show 30058055663636689982264265142173697 = 379386*2^96+1 by decide +kernel)) (proth 379386 95 5 115 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 60116111327273379964528530284347393 = 758772*2^96+1 by decide +kernel)) (proth 758772 95 5 116 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 90174166990910069946792795426521089 = 1138158*2^96+1 by decide +kernel)) (proth 1138158 95 19 117 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 406895416662613429105905893377) (U := 30058055663636689982264265142173697) h23 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l23 u23
  have l24 := le_of_not_gt u23
  by_cases u24 : P < 57093665488951599030900772756691500400641
  · have h24 := triple (p := 57093665488951599030900772756691500400641) (q := 114187330977903198061801545513383000801281) (r := 171280996466854797092702318270074501201921)
      (Eq.mpr (congrArg Nat.Prime (show 57093665488951599030900772756691500400641 = 343620*2^117+1 by decide +kernel)) (proth 343620 116 7 136 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 114187330977903198061801545513383000801281 = 687240*2^117+1 by decide +kernel)) (proth 687240 116 11 137 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 171280996466854797092702318270074501201921 = 1030860*2^117+1 by decide +kernel)) (proth 1030860 116 7 137 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 30058055663636689982264265142173697) (U := 57093665488951599030900772756691500400641) h24 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l24 u24
  have l25 := le_of_not_gt u24
  by_cases u25 : P < 31095623886946336173602008702142331723262948540417
  · have h25 := triple (p := 31095623886946336173602008702142331723262948540417) (q := 62191247773892672347204017404284663446525897080833) (r := 93286871660839008520806026106426995169788845621249)
      (Eq.mpr (congrArg Nat.Prime (show 31095623886946336173602008702142331723262948540417 = 697188*2^145+1 by decide +kernel)) (proth 697188 144 5 165 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 62191247773892672347204017404284663446525897080833 = 1394376*2^145+1 by decide +kernel)) (proth 1394376 144 5 166 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 93286871660839008520806026106426995169788845621249 = 2091564*2^145+1 by decide +kernel)) (proth 2091564 144 7 166 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 57093665488951599030900772756691500400641) (U := 31095623886946336173602008702142331723262948540417) h25 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l25 u25
  have l26 := le_of_not_gt u25
  by_cases u26 : P < 7452341915765913611533638591388695522835894102484195349626881
  · have h26 := triple (p := 7452341915765913611533638591388695522835894102484195349626881) (q := 14904683831531827223067277182777391045671788204968390699253761) (r := 22357025747297740834600915774166086568507682307452586048880641)
      (Eq.mpr (congrArg Nat.Prime (show 7452341915765913611533638591388695522835894102484195349626881 = 303930*2^184+1 by decide +kernel)) (proth 303930 183 17 203 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 14904683831531827223067277182777391045671788204968390699253761 = 607860*2^184+1 by decide +kernel)) (proth 607860 183 7 204 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 22357025747297740834600915774166086568507682307452586048880641 = 911790*2^184+1 by decide +kernel)) (proth 911790 183 13 204 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 31095623886946336173602008702142331723262948540417) (U := 7452341915765913611533638591388695522835894102484195349626881) h26 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l26 u26
  have l27 := le_of_not_gt u26
  by_cases u27 : P < 14182260533092993715523931126275814061732734804733483924472367777000697364481
  · have h27 := triple (p := 14182260533092993715523931126275814061732734804733483924472367777000697364481) (q := 28364521066185987431047862252551628123465469609466967848944735554001394728961) (r := 42546781599278981146571793378827442185198204414200451773417103331002092093441)
      (Eq.mpr (congrArg Nat.Prime (show 14182260533092993715523931126275814061732734804733483924472367777000697364481 = 256860*2^235+1 by decide +kernel)) (proth 256860 234 7 253 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 28364521066185987431047862252551628123465469609466967848944735554001394728961 = 513720*2^235+1 by decide +kernel)) (proth 513720 234 17 254 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 42546781599278981146571793378827442185198204414200451773417103331002092093441 = 770580*2^235+1 by decide +kernel)) (proth 770580 234 7 255 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 7452341915765913611533638591388695522835894102484195349626881) (U := 14182260533092993715523931126275814061732734804733483924472367777000697364481) h27 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l27 u27
  have l28 := le_of_not_gt u27
  by_cases u28 : P < 28882684960531884630261312357905122882353339030742703591794695480496914485458403222899031046881281
  · have h28 := triple (p := 28882684960531884630261312357905122882353339030742703591794695480496914485458403222899031046881281) (q := 57765369921063769260522624715810245764706678061485407183589390960993828970916806445798062093762561) (r := 86648054881595653890783937073715368647060017092228110775384086441490743456375209668697093140643841)
      (Eq.mpr (congrArg Nat.Prime (show 28882684960531884630261312357905122882353339030742703591794695480496914485458403222899031046881281 = 7089390*2^301+1 by decide +kernel)) (proth 7089390 300 13 324 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 57765369921063769260522624715810245764706678061485407183589390960993828970916806445798062093762561 = 14178780*2^301+1 by decide +kernel)) (proth 14178780 300 13 325 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 86648054881595653890783937073715368647060017092228110775384086441490743456375209668697093140643841 = 21268170*2^301+1 by decide +kernel)) (proth 21268170 300 17 326 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 14182260533092993715523931126275814061732734804733483924472367777000697364481) (U := 28882684960531884630261312357905122882353339030742703591794695480496914485458403222899031046881281) h28 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l28 u28
  have l29 := le_of_not_gt u28
  by_cases u29 : P < 836993690858882985345236876938438249368047692600011119496096524543268005990995795359488152117427555785729320792628549644189697
  · have h29 := triple (p := 836993690858882985345236876938438249368047692600011119496096524543268005990995795359488152117427555785729320792628549644189697) (q := 1673987381717765970690473753876876498736095385200022238992193049086536011981991590718976304234855111571458641585257099288379393) (r := 2510981072576648956035710630815314748104143077800033358488289573629804017972987386078464456352282667357187962377885648932569089)
      (Eq.mpr (congrArg Nat.Prime (show 836993690858882985345236876938438249368047692600011119496096524543268005990995795359488152117427555785729320792628549644189697 = 5186136*2^396+1 by decide +kernel)) (proth 5186136 395 5 419 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1673987381717765970690473753876876498736095385200022238992193049086536011981991590718976304234855111571458641585257099288379393 = 10372272*2^396+1 by decide +kernel)) (proth 10372272 395 5 420 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 2510981072576648956035710630815314748104143077800033358488289573629804017972987386078464456352282667357187962377885648932569089 = 15558408*2^396+1 by decide +kernel)) (proth 15558408 395 7 420 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 28882684960531884630261312357905122882353339030742703591794695480496914485458403222899031046881281) (U := 836993690858882985345236876938438249368047692600011119496096524543268005990995795359488152117427555785729320792628549644189697) h29 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l29 u29
  have l30 := le_of_not_gt u29
  by_cases u30 : P < 747768734441088336078426210097544393021870786529492372780963390837870521365485345626854593518448047056203372425621718036114488205809038574949214254286807274373513217
  · have h30 := triple (p := 747768734441088336078426210097544393021870786529492372780963390837870521365485345626854593518448047056203372425621718036114488205809038574949214254286807274373513217) (q := 1495537468882176672156852420195088786043741573058984745561926781675741042730970691253709187036896094112406744851243436072228976411618077149898428508573614548747026433) (r := 2243306203323265008235278630292633179065612359588477118342890172513611564096456036880563780555344141168610117276865154108343464617427115724847642762860421823120539649)
      (Eq.mpr (congrArg Nat.Prime (show 747768734441088336078426210097544393021870786529492372780963390837870521365485345626854593518448047056203372425621718036114488205809038574949214254286807274373513217 = 27232002*2^523+1 by decide +kernel)) (proth 27232002 522 5 548 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1495537468882176672156852420195088786043741573058984745561926781675741042730970691253709187036896094112406744851243436072228976411618077149898428508573614548747026433 = 54464004*2^523+1 by decide +kernel)) (proth 54464004 522 5 549 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 2243306203323265008235278630292633179065612359588477118342890172513611564096456036880563780555344141168610117276865154108343464617427115724847642762860421823120539649 = 81696006*2^523+1 by decide +kernel)) (proth 81696006 522 11 550 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 836993690858882985345236876938438249368047692600011119496096524543268005990995795359488152117427555785729320792628549644189697) (U := 747768734441088336078426210097544393021870786529492372780963390837870521365485345626854593518448047056203372425621718036114488205809038574949214254286807274373513217) h30 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l30 u30
  have l31 := le_of_not_gt u30
  by_cases u31 : P < 715312319963692133849253858495826896896474837816119259658064701002863661587774723837743000471850412824631594369285093492325971213478725482227416904263493689905094576225730052886854641551563250802217704250634278010881
  · have h31 := triple (p := 715312319963692133849253858495826896896474837816119259658064701002863661587774723837743000471850412824631594369285093492325971213478725482227416904263493689905094576225730052886854641551563250802217704250634278010881) (q := 1430624639927384267698507716991653793792949675632238519316129402005727323175549447675486000943700825649263188738570186984651942426957450964454833808526987379810189152451460105773709283103126501604435408501268556021761) (r := 2145936959891076401547761575487480690689424513448357778974194103008590984763324171513229001415551238473894783107855280476977913640436176446682250712790481069715283728677190158660563924654689752406653112751902834032641)
      (Eq.mpr (congrArg Nat.Prime (show 715312319963692133849253858495826896896474837816119259658064701002863661587774723837743000471850412824631594369285093492325971213478725482227416904263493689905094576225730052886854641551563250802217704250634278010881 = 17406390*2^693+1 by decide +kernel)) (proth 17406390 692 13 718 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1430624639927384267698507716991653793792949675632238519316129402005727323175549447675486000943700825649263188738570186984651942426957450964454833808526987379810189152451460105773709283103126501604435408501268556021761 = 34812780*2^693+1 by decide +kernel)) (proth 34812780 692 7 719 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 2145936959891076401547761575487480690689424513448357778974194103008590984763324171513229001415551238473894783107855280476977913640436176446682250712790481069715283728677190158660563924654689752406653112751902834032641 = 52219170*2^693+1 by decide +kernel)) (proth 52219170 692 17 719 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 747768734441088336078426210097544393021870786529492372780963390837870521365485345626854593518448047056203372425621718036114488205809038574949214254286807274373513217) (U := 715312319963692133849253858495826896896474837816119259658064701002863661587774723837743000471850412824631594369285093492325971213478725482227416904263493689905094576225730052886854641551563250802217704250634278010881) h31 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l31 u31
  have l32 := le_of_not_gt u31
  by_cases u32 : P < 405354296347969517538260383460746011861672450824033458096387814044913173396498075496687243627079586428370647923212281829110835681068896732713310140368886871994703137673778237024905483658073782854813916023882902894729765369769393595010357403907490691110594381826252804557978631359430657
  · have h32 := triple (p := 405354296347969517538260383460746011861672450824033458096387814044913173396498075496687243627079586428370647923212281829110835681068896732713310140368886871994703137673778237024905483658073782854813916023882902894729765369769393595010357403907490691110594381826252804557978631359430657) (q := 810708592695939035076520766921492023723344901648066916192775628089826346792996150993374487254159172856741295846424563658221671362137793465426620280737773743989406275347556474049810967316147565709627832047765805789459530739538787190020714807814981382221188763652505609115957262718861313) (r := 1216062889043908552614781150382238035585017352472100374289163442134739520189494226490061730881238759285111943769636845487332507043206690198139930421106660615984109413021334711074716450974221348564441748071648708684189296109308180785031072211722472073331783145478758413673935894078291969)
      (Eq.mpr (congrArg Nat.Prime (show 405354296347969517538260383460746011861672450824033458096387814044913173396498075496687243627079586428370647923212281829110835681068896732713310140368886871994703137673778237024905483658073782854813916023882902894729765369769393595010357403907490691110594381826252804557978631359430657 = 22866978*2^921+1 by decide +kernel)) (proth 22866978 920 5 946 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 810708592695939035076520766921492023723344901648066916192775628089826346792996150993374487254159172856741295846424563658221671362137793465426620280737773743989406275347556474049810967316147565709627832047765805789459530739538787190020714807814981382221188763652505609115957262718861313 = 45733956*2^921+1 by decide +kernel)) (proth 45733956 920 5 947 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (Eq.mpr (congrArg Nat.Prime (show 1216062889043908552614781150382238035585017352472100374289163442134739520189494226490061730881238759285111943769636845487332507043206690198139930421106660615984109413021334711074716450974221348564441748071648708684189296109308180785031072211722472073331783145478758413673935894078291969 = 68600934*2^921+1 by decide +kernel)) (proth 68600934 920 11 948 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact covers (A := 715312319963692133849253858495826896896474837816119259658064701002863661587774723837743000471850412824631594369285093492325971213478725482227416904263493689905094576225730052886854641551563250802217704250634278010881) (U := 405354296347969517538260383460746011861672450824033458096387814044913173396498075496687243627079586428370647923212281829110835681068896732713310140368886871994703137673778237024905483658073782854813916023882902894729765369769393595010357403907490691110594381826252804557978631359430657) h32 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l32 u32
  have l33 := le_of_not_gt u32
  have u33 := Nat.lt_succ_of_le hi
  have h33 := triple (p := 6258266940702648331168819397548631133375929998950241985458866757154845574352878182978808916204691131121407541611088134676491231622125440973950602835666483849253281200015380293972505982119503353402291712637807412550803303088174396425788742028801938779809941319945837513253204210685184656693167531104404374000521556458025001145888604513621990761341419477425500248840408662017) (q := 12516533881405296662337638795097262266751859997900483970917733514309691148705756365957617832409382262242815083222176269352982463244250881947901205671332967698506562400030760587945011964239006706804583425275614825101606606176348792851577484057603877559619882639891675026506408421370369313386335062208808748001043112916050002291777209027243981522682838954851000497680817324033) (r := 18774800822107944993506458192645893400127789996850725956376600271464536723058634548936426748614073393364222624833264404029473694866376322921851808506999451547759843600046140881917517946358510060206875137913422237652409909264523189277366226086405816339429823959837512539759612632055553970079502593313213122001564669374075003437665813540865972284024258432276500746521225986049)
    (Eq.mpr (congrArg Nat.Prime (show 6258266940702648331168819397548631133375929998950241985458866757154845574352878182978808916204691131121407541611088134676491231622125440973950602835666483849253281200015380293972505982119503353402291712637807412550803303088174396425788742028801938779809941319945837513253204210685184656693167531104404374000521556458025001145888604513621990761341419477425500248840408662017 = 22183974*2^1214+1 by decide +kernel)) (proth 22183974 1213 5 1239 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    (Eq.mpr (congrArg Nat.Prime (show 12516533881405296662337638795097262266751859997900483970917733514309691148705756365957617832409382262242815083222176269352982463244250881947901205671332967698506562400030760587945011964239006706804583425275614825101606606176348792851577484057603877559619882639891675026506408421370369313386335062208808748001043112916050002291777209027243981522682838954851000497680817324033 = 44367948*2^1214+1 by decide +kernel)) (proth 44367948 1213 5 1240 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    (Eq.mpr (congrArg Nat.Prime (show 18774800822107944993506458192645893400127789996850725956376600271464536723058634548936426748614073393364222624833264404029473694866376322921851808506999451547759843600046140881917517946358510060206875137913422237652409909264523189277366226086405816339429823959837512539759612632055553970079502593313213122001564669374075003437665813540865972284024258432276500746521225986049 = 66551922*2^1214+1 by decide +kernel)) (proth 66551922 1213 7 1240 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact covers (A := 405354296347969517538260383460746011861672450824033458096387814044913173396498075496687243627079586428370647923212281829110835681068896732713310140368886871994703137673778237024905483658073782854813916023882902894729765369769393595010357403907490691110594381826252804557978631359430657) (U := (2^1238+1)) h33 (by decide +kernel) (from_size (by decide) (by decide +kernel)) P l33 u33

/-- A lower bound involving only single and pair prime counts, summed over
all three pairs of Chernick forms. The weights are k times prime indicators. -/
def H1 : Prop := ∀ k : ℕ, 1238 ≤ k →
  0 ≤ ∑ t ∈ Ico (2^k) (2^(k+1)),
    let x : ℤ := if (6*t+1 : ℕ).Prime then k else 0
    let y : ℤ := if (12*t+1 : ℕ).Prime then k else 0
    let z : ℤ := if (18*t+1 : ℕ).Prime then k else 0
    x*y+y*z+z*x-3*(x+y+z)

/-- A one-sided estimate on the third correlation after subtracting 3 from
each weight. The constant is strictly smaller than 3³. -/
def H2 : Prop := ∀ k : ℕ, 1238 ≤ k →
  -20*(2:ℤ)^k ≤ ∑ t ∈ Ico (2^k) (2^(k+1)),
    let x : ℤ := if (6*t+1 : ℕ).Prime then k else 0
    let y : ℤ := if (12*t+1 : ℕ).Prime then k else 0
    let z : ℤ := if (18*t+1 : ℕ).Prime then k else 0
    (x-3)*(y-3)*(z-3)

theorem chernick_supply (pairs : H1) (corr : H2) (k : ℕ) (hk : 1238 ≤ k) :
    ∃ t ∈ Ico (2^k) (2^(k+1)), (6*t+1 : ℕ).Prime ∧ (12*t+1).Prime ∧ (18*t+1).Prime := by
  let S := Ico (2^k) (2^(k+1) : ℕ)
  let w (d t : ℕ) : ℤ := if (d*t+1).Prime then k else 0
  let A (t : ℕ) := w 6 t * w 12 t + w 12 t * w 18 t + w 18 t * w 6 t -
    3 * (w 6 t + w 12 t + w 18 t)
  let B (t : ℕ) := (w 6 t - 3) * (w 12 t - 3) * (w 18 t - 3)
  have ha : 0 ≤ ∑ t ∈ S, A t := pairs k hk
  have hb : -20*(2:ℤ)^k ≤ ∑ t ∈ S, B t := corr k hk
  have sz : S.card = 2^k := by simp [S, Nat.card_Ico, pow_succ]; omega
  have mass : 0 < ∑ t ∈ S, (B t + 3 * A t + 27) := by
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, sz, nsmul_eq_mul]
    push_cast
    linarith [show 0 < (2:ℤ)^k by positivity]
  by_contra none
  apply mass.not_ge
  apply Finset.sum_nonpos
  intro t ht
  have zero : w 6 t * w 12 t * w 18 t = 0 := by
    by_cases x : (6*t+1).Prime
    · by_cases y : (12*t+1).Prime
      · have z : ¬(18*t+1).Prime := fun h => none ⟨t,ht,x,y,h⟩
        simp [w,z]
      · simp [w,y]
    · simp [w,x]
  unfold A B
  exact le_of_eq (by linear_combination zero)

/-- The first standard Chernick family satisfies the three Korselt divisibilities. -/
theorem chernick {t : ℕ} (ht : 0 < t) (h₁ : (6*t+1).Prime) (h₂ : (12*t+1).Prime)
    (h₃ : (18*t+1).Prime) : isCarmichael ((6*t+1)*(12*t+1)*(18*t+1)) ∧
    6*t+1 ≤ ((6*t+1)*(12*t+1)*(18*t+1)).minFac := by
  apply triple h₁ h₂ h₃ (by omega) (by omega)
  · refine ⟨216*t^2+66*t+6,?_⟩
    rw [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  · refine ⟨108*t^2+33*t+3,?_⟩
    rw [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  · refine ⟨72*t^2+22*t+2,?_⟩
    rw [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)

theorem big (h₁ : H1) (h₂ : H2) {P : ℕ} (hp : 2^1238 < P) :
    ∃ K : ℕ, isCarmichael K ∧ P < K.minFac ∧ 4*K ≤ P^4 := by
  have hbase : 4*13*25*37 ≤ 2^1238 := by decide +kernel
  have nz : P ≠ 0 := by omega
  have hi : P < 2^(P.log2+1) := lt_of_not_ge (fun h => by
    have := (Nat.le_log2 nz).mpr h
    omega)
  obtain ⟨t,ht,x,y,z⟩ := chernick_supply h₁ h₂ P.log2 ((Nat.le_log2 nz).mpr hp.le)
  obtain ⟨lo,up⟩ := mem_Ico.mp ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) lo
  have mid := (Nat.le_log2 nz).mp (le_refl P.log2)
  rw [pow_succ] at up hi
  obtain ⟨c,rough⟩ := chernick ht0 x y z
  refine ⟨_,c,lt_of_lt_of_le (by omega) rough,?_⟩
  calc
    _ ≤ 4*((13*P)*(25*P)*(37*P)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    _ = (4*13*25*37)*P^3 := by ring
    _ ≤ P*P^3 := Nat.mul_le_mul_right _ (hbase.trans hp.le)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a083876_R1.H2 := by
  intro pairs corr n hn
  let P := Nat.nth Nat.Prime (n-1)
  have lower : 3 ≤ P := lt_of_le_of_lt (Nat.prime_nth_prime 0).two_le
    (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime (show 0 < n-1 by omega))
  rcases le_or_gt P (2^1238) with h | h
  · exact certified_range P lower h
  obtain ⟨K,hc,hr,hs⟩ := big pairs corr h
  exact winning hc hr (from_size (by omega : 2 ≤ P) hs)

end OMA.R_oeis_a083876_R1_H2_R1
