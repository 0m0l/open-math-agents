import OMAStatements.S_oeis_a297475

-- Reduction oeis-a297475.R3
-- Credit: @1E1E1EE

/- Torlach Rush, OEIS A297475. Below valuation four the only new
   exception to a pair or a triple is k = 8. Above that threshold
   a second pairing, this time at 5, reduces the mod-four count
   to exceptional preimages at the smaller targets k/3 and k/5.
   This uses the endpoint and first pairing ideas from R2 and R1. -/
namespace OMA.R_oeis_a297475_R3
open Finset OMA.S_oeis_a297475

/-- When 5 is absent from the minimum, only a parity at k/3 remains. -/
def H1 : Prop := ∀ k : ℕ, InSeq k → 16 ∣ k → ¬ 5 ∣ sInf (S k) →
    (∃ x ∈ S k, 4 ∣ x) → (3 ∣ k ∨ ¬ 3 ∣ sInf (S k)) →
    ((if 3 ∣ sInf (S k) then 0 else 1) +
      (if 3 ∣ k then ({y : ℕ | y ∈ S (k/3) ∧ 6 ∣ y} : Set ℕ).ncard else 0)) % 2 = 0

/-- With 5 present, the only additional count needed is a parity at k/5. -/
def H2 : Prop := ∀ k : ℕ, InSeq k → 16 ∣ k → 5 ∣ sInf (S k) →
    (∃ x ∈ S k, 4 ∣ x) → (3 ∣ k ∨ 5 ∣ k) →
    ((if 3 ∣ sInf (S k) then 0 else 1) +
      (if 3 ∣ k then ({y : ℕ | y ∈ S (k/3) ∧ 6 ∣ y} : Set ℕ).ncard else 0) +
      2 * (if 5 ∣ k then ({y : ℕ | y ∈ S (k/5) ∧ 20 ∣ y ∧ ¬ 3 ∣ y} : Set ℕ).ncard else 0)) % 4 = 0

-- R2 credits note #577047 for the endpoint argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R2.lean#L20-L47 (via LTS Wiki)
theorem endpoints {target : ℕ} (qualifies : InSeq target) :
    let root := sInf (S target)
    Odd root ∧ root.totient = target ∧ sSup (S target) = 2 * root ∧
    (∀ value : ℕ, Odd value → value.totient = target → value = root) ∧
    (∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) := by
  obtain ⟨size, divisibility⟩ := qualifies
  obtain ⟨_, finite⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp size
  have nonempty := Set.nonempty_of_ncard_ne_zero (show (S target).ncard ≠ 0 by omega)
  have first := Nat.sInf_mem nonempty
  have last := Nat.sSup_mem nonempty finite.bddAbove
  obtain ⟨other, member, distinct⟩ := Set.exists_ne_of_one_lt_ncard size (sInf (S target))
  have lt : sInf (S target) < sSup (S target) :=
    lt_of_lt_of_le (lt_of_le_of_ne (Nat.sInf_le member) distinct.symm) (le_csSup finite.bddAbove member)
  have eqPhi := first.2.trans last.2.symm
  have bound := (Nat.eq_or_eq_of_totient_eq_totient divisibility eqPhi).resolve_left lt.ne
  have oddRoot : Odd (sInf (S target)) := by
    rcases Nat.even_or_odd (sInf (S target)) with evenRoot | oddRoot
    · exact (lt.ne (evenRoot.eq_of_totient_eq_totient divisibility eqPhi)).elim
    · exact oddRoot
  refine ⟨oddRoot, first.2, bound.symm, ?_, ?_⟩
  · intro value oddValue targetValue
    have low := Nat.sInf_le (show value ∈ S target from ⟨oddValue.pos, targetValue⟩)
    have high := le_csSup finite.bddAbove (show 2 * value ∈ S target from
      ⟨by have := oddValue.pos; omega, (Nat.totient_two_mul_of_odd oddValue).trans targetValue⟩)
    omega
  · intro core positive phi
    have present : 4 * core ∈ S target := ⟨by omega, phi⟩
    exact ⟨Nat.sInf_le present, (le_csSup finite.bddAbove present).trans_eq bound.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R2.lean#L49-L93 (via LTS Wiki)
theorem fiber_count {target root : ℕ} (oddRoot : Odd root) (rootPhi : root.totient = target)
    (unique : ∀ value : ℕ, Odd value → value.totient = target → value = root)
    (bounds : ∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) :
    (S target).ncard = ((Icc 1 (root / 2)).filter fun core => (4 * core).totient = target).card + 2 := by
  let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
  let multiples := inner.image fun core => 4 * core
  have rootPos := oddRoot.pos
  have form : S target = ((insert root (insert (2 * root) multiples)) : Finset ℕ) := by
    ext value
    change (0 < value ∧ value.totient = target) ↔ value ∈ insert root (insert (2 * root) multiples)
    simp only [mem_insert, multiples, mem_image]
    constructor
    · rintro ⟨positive, phi⟩
      rcases Nat.even_or_odd value with even | odd
      · obtain ⟨half, eqHalf⟩ := even
        have double : value = 2 * half := by omega
        rcases Nat.even_or_odd half with evenHalf | oddHalf
        · obtain ⟨core, eqCore⟩ := evenHalf
          have four : 4 * core = value := by omega
          have corePhi : (4 * core).totient = target := four ▸ phi
          have high := (bounds core (by omega) corePhi).2
          exact .inr (.inr ⟨core, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, corePhi⟩, four⟩)
        · have halfPhi : half.totient = target := by rwa [double, Nat.totient_two_mul_of_odd oddHalf] at phi
          have same := unique half oddHalf halfPhi
          exact .inr (.inl (by omega))
      · exact .inl (unique value odd phi)
    · rintro (rfl | rfl | ⟨core, member, rfl⟩)
      · exact ⟨rootPos, rootPhi⟩
      · exact ⟨by omega, (Nat.totient_two_mul_of_odd oddRoot).trans rootPhi⟩
      · obtain ⟨rangeMem, corePhi⟩ := mem_filter.mp member
        have low := (mem_Icc.mp rangeMem).1
        exact ⟨by omega, corePhi⟩
  obtain ⟨halfRoot, oddEq⟩ := oddRoot
  have firstOutside : root ∉ insert (2 * root) multiples := by
    simp only [mem_insert, multiples, mem_image, not_or]
    exact ⟨by omega, by rintro ⟨core, _, eq⟩; omega⟩
  have lastOutside : 2 * root ∉ multiples := by
    intro member
    obtain ⟨core, _, eq⟩ := mem_image.mp member
    omega
  rw [form, Set.ncard_coe_finset, card_insert_of_notMem firstOutside, card_insert_of_notMem lastOutside]
  have count := card_image_of_injective inner (show Function.Injective (fun core : ℕ => 4 * core) by
    intro left right eq; change 4 * left = 4 * right at eq; omega)
  change multiples.card + 1 + 1 = inner.card + 2
  rw [show multiples.card = inner.card from count]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R1.lean#L105-L108 (via LTS Wiki)
private theorem phi_pair (t : ℕ) (ht : ¬3 ∣ t) : (6*t).totient=(4*t).totient := by
  rw [show 6*t=3*(2*t) by omega,show 4*t=2*(2*t) by omega,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by omega),
    Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R1.lean#L659-L690 (via LTS Wiki)
theorem unpaired_descent (k : ℕ) :
    ({x : ℕ | x∈S k ∧ 18∣x} : Set ℕ).ncard =
      if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0 := by
  classical
  have dec {x : ℕ} (h : 18∣x) : 3*(x/3)=x ∧ 6∣(x/3) ∧ x.totient=3*(x/3).totient := by
    have e : 3*(x/3)=x := by omega
    exact ⟨e,by omega, (congrArg Nat.totient e).symm.trans (Nat.totient_mul_of_prime_of_dvd (n:=x/3) (by decide : Nat.Prime 3) (by omega))⟩
  split_ifs with dv
  · let A := {x : ℕ | x∈S k ∧ 18∣x}
    let B := {y : ℕ | y∈S (k/3) ∧ 6∣y}
    let e : A ≃ B := {
      toFun := fun x => ⟨x.val/3,by
        obtain ⟨hx,hd⟩ := x.property
        obtain ⟨eq,d,f⟩ := dec hd
        have pos := hx.1;have v := hx.2
        exact ⟨⟨by omega,by omega⟩,d⟩⟩
      invFun := fun y => ⟨3*y.val,by
        obtain ⟨hy,hd⟩ := y.property
        have pos := hy.1
        have eq := Nat.totient_mul_of_prime_of_dvd (n:=y.val) (by decide : Nat.Prime 3) (by omega)
        rw [hy.2] at eq
        exact ⟨⟨by omega,by omega⟩,by omega⟩⟩
      left_inv := fun x => Subtype.ext (dec x.property.2).1
      right_inv := fun y => Subtype.ext (by change 3*y.val/3=y.val;omega) }
    exact Nat.card_congr e
  · have empty : {x : ℕ | x∈S k ∧ 18∣x}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hd⟩
      have e := (dec hd).2.2
      have v := hx.2
      omega
    simp [empty]

private lemma phi_three_scale (e w : ℕ) (hw : 3 ∣ w) :
    (3 ^ e * w).totient = 3 ^ e * w.totient := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd Nat.prime_three
      (dvd_mul_of_dvd_right hw (3 ^ e)), ih, mul_assoc]

private lemma phi_three_pair {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3p : Nat.Coprime 3 p) (hpq : Nat.Coprime (3 * p) q)
    (ep : 2 ∣ p - 1) (eq : 2 ∣ q - 1) (h3 : 3 ∣ t)
    (ht : ¬ 8 ∣ t.totient) (hpt : p ∣ t) (hqt : q ∣ t) : False := by
  have hd := Nat.totient_dvd_of_dvd
    (hpq.mul_dvd_of_dvd_of_dvd (h3p.mul_dvd_of_dvd_of_dvd h3 hpt) hqt)
  rw [Nat.totient_mul hpq, Nat.totient_mul h3p, Nat.totient_prime Nat.prime_three,
    Nat.totient_prime hp, Nat.totient_prime hq] at hd
  exact ht (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 2 ep) eq) hd)

lemma no_three_inner (k u t : ℕ) (n16 : ¬ 16 ∣ k)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u) (mx : 4*t ≤ 2*u)
    (ot : Odd t) (eq : (4*t).totient = k) : ¬ 3 ∣ t := by
  intro h3
  rw [show 4*t = 2*(2*t) by omega, Nat.totient_two_mul_of_even (even_two_mul t),
    Nat.totient_two_mul_of_odd ot] at eq
  have small (e p : ℕ) (hp : p.Prime) (op : Odd p)
      (he : p - 1 = 4 * 3 ^ e) (lt : p < 2 * 3 ^ (e + 1))
      (hd : 3 ^ (e + 1) ∣ t) (hx : ¬ 3 ^ (e + 1) * 3 ∣ t) : False := by
    obtain ⟨w, hw⟩ := hd
    have ow : Odd w := ot.of_dvd_nat (by rw [hw]; exact dvd_mul_left _ _)
    have nw : ¬ 3 ∣ w := by
      intro h
      apply hx
      rw [hw]
      exact Nat.mul_dvd_mul_left _ h
    have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr nw).pow_left (e + 1)
    have hk : k = (p - 1) * w.totient := by
      rw [← eq, hw, Nat.totient_mul cp, Nat.totient_prime_pow_succ Nat.prime_three, he]
      norm_num
      ring
    have np : ¬ p ∣ w := by
      intro h
      have dv := Nat.totient_dvd_of_dvd h
      rw [Nat.totient_prime hp, he] at dv
      apply n16
      rw [hk, he]
      have dv4 : 4 ∣ 4 * 3 ^ e := dvd_mul_right _ _
      exact Nat.mul_dvd_mul dv4 (dvd_trans dv4 dv)
    have hu := un (p*w) (op.mul ow) (by rw [Nat.totient_mul_of_prime_of_not_dvd hp np, hk])
    have hlt := Nat.mul_lt_mul_of_pos_right lt ow.pos
    rw [mul_assoc] at hlt
    rw [hw, ← hu] at mx
    omega
  by_cases h9 : 9 ∣ t
  · by_cases h27 : 27 ∣ t
    · by_cases h81 : 81 ∣ t
      · by_cases h243 : 243 ∣ t
        · have nt : ¬ 8 ∣ t.totient := by
            intro h
            exact n16 (eq ▸ Nat.mul_dvd_mul_left 2 h)
          have large (e p : ℕ) (hp : p.Prime) (op : Odd p)
              (he : p - 1 = 2 * 3 ^ e) (hd : 3 ^ e * 3 ∣ t)
              (np : ¬ p ∣ t) : 3 ^ e * u = p * t := by
            obtain ⟨w, hw⟩ := hd
            rw [mul_assoc] at hw
            have dv : 3*w ∣ t := by rw [hw]; exact dvd_mul_left _ _
            have hu := un (p*(3*w)) (op.mul (ot.of_dvd_nat dv)) (by
              rw [Nat.totient_mul_of_prime_of_not_dvd hp (fun h => np (dvd_trans h dv)),
                he, ← eq, hw, phi_three_scale e (3*w) (dvd_mul_right _ _), mul_assoc])
            rw [← hu, hw]
            ring
          have h7 : ¬ 7 ∣ t → 3*u = 7*t :=
            large 1 7 (by norm_num) (by decide) (by decide) h9
          have h19 : ¬ 19 ∣ t → 9*u = 19*t :=
            large 2 19 (by norm_num) (by decide) (by decide) h27
          have h163 : ¬ 163 ∣ t → 81*u = 163*t :=
            large 4 163 (by norm_num) (by decide) (by decide) h243
          have tp := ot.pos
          by_cases b7 : 7 ∣ t
          · have a := h19 (phi_three_pair (by norm_num) (by norm_num) (by decide)
              (by decide) (by decide) (by decide) h3 nt b7)
            have b := h163 (phi_three_pair (by norm_num) (by norm_num) (by decide)
              (by decide) (by decide) (by decide) h3 nt b7)
            omega
          · have a := h7 b7
            by_cases b19 : 19 ∣ t
            · have b := h163 (phi_three_pair (by norm_num) (by norm_num) (by decide)
                (by decide) (by decide) (by decide) h3 nt b19)
              omega
            · have b := h19 b19
              omega
        · exact small 3 109 (by norm_num) (by decide) (by decide) (by decide) h81 h243
      · exact small 2 37 (by norm_num) (by decide) (by decide) (by decide) h27 h81
    · exact small 1 13 (by norm_num) (by decide) (by decide) (by decide) h9 h27
  · exact small 0 5 (by norm_num) (by decide) (by decide) (by decide) h3 h9

lemma eight_only (k u t : ℕ) (n16 : ¬ 16 ∣ k)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u)
    (mx : ∀ y : ℕ, 0 < y → y.totient = k → y ≤ 2 * u)
    (pos : 0 < t) (eq : (8 * t).totient = k) :
    (k = 8 ∧ u = 15 ∧ (t = 2 ∨ t = 3)) := by
  rw [show 8 * t = 2 * (2 * (2 * t)) by omega,
    Nat.totient_two_mul_of_even (even_two_mul _),
    Nat.totient_two_mul_of_even (even_two_mul _)] at eq
  rcases Nat.even_or_odd t with ht | ht
  · rw [Nat.totient_two_mul_of_even ht] at eq
    have ho : Odd t.totient := Nat.odd_iff.mpr (by omega)
    have h2 := ht.two_dvd
    have ht2 : t = 2 := by
      rcases Nat.odd_totient_iff.mp ho with h | h <;> omega
    rw [ht2, Nat.totient_two] at eq
    have hk : k = 8 := by omega
    have h15 := un 15 (by decide) (by rw [hk]; decide)
    exact ⟨hk, h15.symm, Or.inl ht2⟩
  rw [Nat.totient_two_mul_of_odd ht] at eq
  have h5 : ¬ 5 ∣ t := by
    intro h
    have hφ := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime (by decide : Nat.Prime 5)] at hφ
    omega
  have hu : 5 * t = u := by
    apply un _ ((by decide : Odd 5).mul ht)
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5]
    omega
  have h3 : 3 ∣ t := by
    by_contra h
    have htwelve : (12 * t).totient = k := by
      rw [show 12 * t = 2 * (2 * (3 * t)) by omega,
        Nat.totient_two_mul_of_even (even_two_mul _),
        Nat.totient_two_mul_of_odd ((by decide : Odd 3).mul ht),
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h]
      omega
    have hmax := mx (12 * t) (by omega) htwelve
    omega
  obtain ⟨w, rfl⟩ := h3
  have hw : Odd w := Odd.of_dvd_nat ht (dvd_mul_left _ _)
  have h3w : ¬ 3 ∣ w := by
    intro h
    rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) h] at eq
    have h13 : ¬ 13 ∣ w := by
      intro h13
      have hφ := Nat.totient_dvd_of_dvd h13
      rw [Nat.totient_prime (by decide : Nat.Prime 13)] at hφ
      omega
    have hu' : 13 * w = u := by
      apply un _ ((by decide : Odd 13).mul hw)
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) h13]
      omega
    omega
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h3w] at eq
  have ho : Odd w.totient := Nat.odd_iff.mpr (by omega)
  have h1 := Nat.odd_totient_iff.mp ho
  have h2 := hw.not_two_dvd_nat
  have hw1 : w = 1 := by omega
  rw [hw1, Nat.totient_one] at eq
  omega

/-- An odd t occurring as 4t away from k = 8 accounts for the
    odd endpoint 3t. It cannot contain 5, even to a higher power. -/
lemma small_odd_core (k u t : ℕ) (n16 : ¬16 ∣ k) (not8 : k ≠ 8)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u)
    (mx : ∀ y : ℕ, 0 < y → y.totient = k → y ≤ 2*u)
    (pos : 0 < t) (eq : (4*t).totient = k) : 3*t = u ∧ ¬5 ∣ u := by
  have ot : Odd t := by
    by_contra hh
    have et : Even t := (Nat.even_or_odd _).resolve_right hh
    obtain ⟨z, hz⟩ := et.two_dvd
    have alt : (8*z).totient = k := by rwa [show 8*z = 4*t by omega]
    exact not8 (eight_only k u z n16 un mx (by omega) alt).1
  have no3 := no_three_inner k u t n16 un (mx _ (by omega) eq) ot eq
  have half : 2*t.totient = k := by
    rwa [show 4*t = 2*(2*t) by omega, Nat.totient_two_mul_of_even (even_two_mul _),
      Nat.totient_two_mul_of_odd ot] at eq
  have root : 3*t = u := by
    apply un _ ((by decide : Odd 3).mul ot)
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three no3]
    exact half
  refine ⟨root, ?_⟩
  intro five
  obtain ⟨w, hw⟩ := (show 5 ∣ t by omega)
  have ow : Odd w := by rw [Nat.odd_iff] at ot ⊢; omega
  have wp : 0 < w := ow.pos
  by_cases h5 : 5 ∣ w
  · have h11 : ¬ 11 ∣ w := by
      intro hh
      have h := Nat.totient_dvd_of_dvd (show 55 ∣ t by omega)
      rw [show Nat.totient 55 = 40 by decide] at h
      omega
    have other : 11*w = u := by
      apply un _ ((by decide : Odd 11).mul ow)
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 11) h11]
      rw [hw, Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5) h5] at half
      omega
    omega
  · have big : (8*(2*w)).totient = k := by
      rw [hw, Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5] at half
      rw [show 8*(2*w) = 2*(2*(2*(2*w))) by omega,
        Nat.totient_two_mul_of_even (even_two_mul _),
        Nat.totient_two_mul_of_even (even_two_mul _),
        Nat.totient_two_mul_of_even (even_two_mul _),
        Nat.totient_two_mul_of_odd ow]
      omega
    exact not8 (eight_only k u (2*w) n16 un mx (by omega) big).1

/-- Exact classification when k is not a multiple of sixteen. -/
theorem classify_below_sixteen {k : ℕ} (hk : InSeq k) (n16 : ¬ 16 ∣ k) :
    (S k).ncard = 2 ∨ ((S k).ncard = 3 ∧ ¬ 5 ∣ sInf (S k)) ∨ (k = 8 ∧ (S k).ncard = 5) := by
  let u := sInf (S k)
  obtain ⟨ou, uk, top, un, bd⟩ := endpoints hk
  let inner := (Icc 1 (u/2)).filter fun t => (4*t).totient = k
  have count : (S k).ncard = inner.card + 2 := fiber_count ou uk un bd
  by_cases e : k = 8
  · have ident : u = 15 := (un 15 (by decide) (by rw [e]; decide)).symm
    have size : inner.card = 3 := by
      unfold inner
      rw [ident, e]
      decide +kernel
    exact Or.inr (Or.inr ⟨e, by omega⟩)
  have hf := Set.finite_of_ncard_pos (s := S k) (by have := hk.1; omega)
  have mx (y : ℕ) (py : 0 < y) (hy : y.totient = k) : y ≤ 2*u :=
    (le_csSup hf.bddAbove (show y ∈ S k from ⟨py,hy⟩)).trans_eq top
  have desc (t : ℕ) (ht : t ∈ inner) : 3*t = u ∧ ¬ 5 ∣ u := by
    obtain ⟨range, eq⟩ := mem_filter.mp ht
    exact small_odd_core k u t n16 e un mx (mem_Icc.mp range).1 eq
  have cap : inner.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have h := (desc a ha).1
    have i := (desc b hb).1
    omega
  by_cases g : inner.card = 0
  · exact Or.inl (by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < inner.card by omega)
  exact Or.inr (Or.inl ⟨by omega, (desc t ht).2⟩)

/-- Exact first pairing, including the unpaired contribution from
    twice the odd endpoint when that endpoint is prime to three. -/
lemma first_count (k u : ℕ) (hf : (S k).Finite) (ou : Odd u) (uk : u.totient = k)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u) :
    (S k).ncard = 1 + (if 3 ∣ u then 0 else 1) +
      ({x : ℕ | x ∈ S k ∧ 18 ∣ x} : Set ℕ).ncard +
      2 * ({t : ℕ | ¬ 3 ∣ t ∧ 4*t ∈ S k} : Set ℕ).ncard := by
  classical
  let P := {t : ℕ | ¬ 3 ∣ t ∧ 4*t ∈ S k}
  let A := (fun t : ℕ => 4*t) '' P
  let B := (fun t : ℕ => 6*t) '' P
  let C := {x : ℕ | x ∈ S k ∧ 18 ∣ x}
  let D := {x : ℕ | x = 2*u ∧ ¬ 3 ∣ u}
  have up := ou.pos
  have ur := Nat.odd_iff.mp ou
  have sa : A ⊆ S k := by rintro _ ⟨t, ht, rfl⟩; exact ht.2
  have sb : B ⊆ S k := by
    rintro _ ⟨t, ⟨ht, hp, he⟩, rfl⟩
    exact ⟨show 0 < 6*t by omega, (phi_pair t ht).trans he⟩
  have sc : C ⊆ S k := fun _ h => h.1
  have sd : D ⊆ S k := by
    rintro _ ⟨rfl, _⟩
    exact ⟨by omega, (Nat.totient_two_mul_of_odd ou).trans uk⟩
  have union : S k = insert u ((D ∪ C) ∪ (A ∪ B)) := by
    ext x
    constructor
    · intro hx
      rcases Nat.even_or_odd x with hv | hv
      · have ex := hv.two_dvd
        have xp := hx.1
        refine Or.inr ?_
        by_cases tr : 3 ∣ x
        · by_cases e : 18 ∣ x
          · exact Or.inl (Or.inr ⟨hx, e⟩)
          obtain ⟨t, rfl⟩ := (show 6 ∣ x by omega)
          have nt : ¬ 3 ∣ t := by omega
          exact Or.inr (Or.inr ⟨t, ⟨nt, by omega, (phi_pair t nt).symm.trans hx.2⟩, rfl⟩)
        · by_cases f : 4 ∣ x
          · obtain ⟨t, rfl⟩ := f
            exact Or.inr (Or.inl ⟨t, ⟨by omega, hx⟩, rfl⟩)
          obtain ⟨t, rfl⟩ := ex
          have ot : Odd t := Nat.odd_iff.mpr (by omega)
          have ht := un t ot ((Nat.totient_two_mul_of_odd ot).symm.trans hx.2)
          exact Or.inl (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (un x hv hx.2)
    · rintro (rfl | ((h | h) | (h | h)))
      · exact ⟨up, uk⟩
      · exact sd h
      · exact sc h
      · exact sa h
      · exact sb h
  have dc : Disjoint D C := by
    rw [Set.disjoint_left]
    rintro _ ⟨rfl, h⟩ ⟨_, e⟩
    omega
  have ab : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, ⟨hs,_⟩, rfl⟩ ⟨t, _, e⟩
    change 6*t = 4*s at e
    omega
  have dis : Disjoint (D ∪ C) (A ∪ B) := by
    rw [Set.disjoint_left]
    rintro x (⟨p,q⟩ | ⟨_,e⟩) (⟨s,⟨hs,_⟩,h⟩ | ⟨s,⟨hs,_⟩,h⟩)
    all_goals
      first | change 4*s = x at h | change 6*s = x at h
      omega
  have outside : u ∉ (D ∪ C) ∪ (A ∪ B) := by
    rintro ((⟨p,_⟩ | ⟨_,e⟩) | (⟨s,_,h⟩ | ⟨t,_,h⟩))
    · omega
    · omega
    · change 4*s = u at h
      omega
    · change 6*t = u at h
      omega
  have dn : D.ncard = if 3 ∣ u then 0 else 1 := by
    by_cases h : 3 ∣ u <;> simp [D,h]
  have an : A.ncard = P.ncard :=
    Set.ncard_image_of_injective P (show Function.Injective (fun t : ℕ => 4*t) from
      fun x y (h : 4*x = 4*y) => by omega)
  have bn : B.ncard = P.ncard :=
    Set.ncard_image_of_injective P (show Function.Injective (fun t : ℕ => 6*t) from
      fun x y (h : 6*x = 6*y) => by omega)
  have fa := hf.subset sa
  have fb := hf.subset sb
  have fc := hf.subset sc
  have fd := hf.subset sd
  change (S k).ncard = 1 + (if 3 ∣ u then 0 else 1) + C.ncard + 2 * P.ncard
  rw [union, Set.ncard_insert_of_notMem outside ((fd.union fc).union (fa.union fb)),
    Set.ncard_union_eq dis (fd.union fc) (fa.union fb), Set.ncard_union_eq dc fd fc,
    Set.ncard_union_eq ab fa fb, an, bn, dn]
  omega

private lemma five_pairs_four (k u t : ℕ) (five : 5 ∣ u)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u)
    (mx : ∀ y : ℕ, 0 < y → y.totient = k → y ≤ 2*u)
    (h3 : ¬ 3 ∣ t) (ht : 4*t ∈ S k) (h5 : ¬ 5 ∣ t) : 4 ∣ t := by
  obtain ⟨pt, et⟩ := ht
  have odd4 (w : ℕ) (ow : Odd w) : (4*w).totient = 2*w.totient := by
    rw [show 4*w = 2*(2*w) by omega, Nat.totient_two_mul_of_even (even_two_mul w),
      Nat.totient_two_mul_of_odd ow]
  by_contra h4
  by_cases h2 : 2 ∣ t
  · obtain ⟨z, hz⟩ := h2
    have oz : Odd z := Nat.odd_iff.mpr (by omega)
    have nz : ¬ 5 ∣ z := by omega
    have nc : ¬ 3 ∣ 4*z := by omega
    have ek : k = 2*(4*z).totient := by
      rw [← et, show 4*t = 2*(4*z) by omega, Nat.totient_two_mul_of_even (by
        rw [show 4*z = 2*(2*z) by omega]
        exact even_two_mul _)]
    have hu := un (5*z) ((by decide : Odd 5).mul oz) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) nz,
        ek, odd4 z oz]
      omega)
    have hlim := mx (3*(4*z)) (by omega) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three nc, ek])
    omega
  · have ot : Odd t := Nat.odd_iff.mpr (by omega)
    have hu := un (3*t) ((by decide : Odd 3).mul ot) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3, ← et, odd4 t ot])
    omega

private lemma five_pairs_switch (k z : ℕ) (nz : ¬ 5 ∣ z) :
    (¬ 3 ∣ 4*z ∧ 4*(4*z) ∈ S k) ↔ (¬ 3 ∣ 5*z ∧ 4*(5*z) ∈ S k) := by
  have nc : ¬ 5 ∣ 4*z := by omega
  have eq : (4*(4*z)).totient = (4*(5*z)).totient := by
    rw [show 4*(4*z) = 2*(2*(4*z)) by omega, Nat.totient_two_mul_of_even (even_two_mul _),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 4*z),
      show 4*(5*z) = 5*(4*z) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) nc]
    omega
  simp only [S, Set.mem_ofPred_eq, eq]
  omega

lemma five_pairs (k u : ℕ) (five : 5 ∣ u)
    (un : ∀ y : ℕ, Odd y → y.totient = k → y = u)
    (mx : ∀ y : ℕ, 0 < y → y.totient = k → y ≤ 2*u)
    (hf : (S k).Finite) : ∃ d : ℕ,
    ({t : ℕ | ¬ 3 ∣ t ∧ 4*t ∈ S k} : Set ℕ).ncard =
    ({t : ℕ | (¬ 3 ∣ t ∧ 4*t ∈ S k) ∧ 25 ∣ t} : Set ℕ).ncard + 2*d := by
  let P : Set ℕ := {t | ¬ 3 ∣ t ∧ 4*t ∈ S k}
  let T : Set ℕ := {t | t ∈ P ∧ 25 ∣ t}
  let Z : Set ℕ := {z | ¬ 5 ∣ z ∧ 4*z ∈ P}
  let A := (fun z : ℕ => 4*z) '' Z
  let B := (fun z : ℕ => 5*z) '' Z
  have inj4 : Function.Injective (fun z : ℕ => 4*z) := by
    intro x y h
    change 4*x = 4*y at h
    omega
  have inj5 : Function.Injective (fun z : ℕ => 5*z) := by
    intro x y h
    change 5*x = 5*y at h
    omega
  have fp : P.Finite := (hf.preimage inj4.injOn).subset fun _ h => h.2
  have ft : T.Finite := fp.subset fun _ h => h.1
  have fz : Z.Finite := (fp.preimage inj4.injOn).subset fun _ h => h.2
  have fa : A.Finite := fz.image _
  have fb : B.Finite := fz.image _
  have partition : P = T ∪ (A ∪ B) := by
    ext t
    constructor
    · intro ht
      by_cases h25 : 25 ∣ t
      · exact Or.inl ⟨ht, h25⟩
      by_cases h5 : 5 ∣ t
      · obtain ⟨z, rfl⟩ := h5
        have nz : ¬ 5 ∣ z := by omega
        exact Or.inr (Or.inr ⟨z, ⟨nz, (five_pairs_switch k z nz).mpr ht⟩, rfl⟩)
      · obtain ⟨z, rfl⟩ := five_pairs_four k u t five un mx ht.1 ht.2 h5
        exact Or.inr (Or.inl ⟨z, ⟨by omega, ht⟩, rfl⟩)
    · rintro (ht | ha | hb)
      · exact ht.1
      · obtain ⟨z, hz, rfl⟩ := ha
        exact hz.2
      · obtain ⟨z, hz, rfl⟩ := hb
        exact (five_pairs_switch k z hz.1).mp hz.2
  have no5 (t : ℕ) (ht : t ∈ A) : ¬ 5 ∣ t := by
    obtain ⟨z, hz, rfl⟩ := ht
    have := hz.1
    change ¬ 5 ∣ 4*z
    omega
  have one5 (t : ℕ) (ht : t ∈ B) : 5 ∣ t ∧ ¬ 25 ∣ t := by
    obtain ⟨z, hz, rfl⟩ := ht
    have := hz.1
    change 5 ∣ 5*z ∧ ¬ 25 ∣ 5*z
    omega
  have dab : Disjoint A B :=
    Set.disjoint_left.mpr fun t ha hb => no5 t ha (one5 t hb).1
  have dt : Disjoint T (A ∪ B) := by
    refine Set.disjoint_left.mpr ?_
    rintro t ht (ha | hb)
    · exact no5 t ha (dvd_trans (by decide : 5 ∣ 25) ht.2)
    · exact (one5 t hb).2 ht.2
  refine ⟨Z.ncard, ?_⟩
  change P.ncard = T.ncard + 2 * Z.ncard
  have ca : A.ncard = Z.ncard := Set.ncard_image_of_injective Z inj4
  have cb : B.ncard = Z.ncard := Set.ncard_image_of_injective Z inj5
  rw [partition, Set.ncard_union_eq dt ft (fa.union fb), Set.ncard_union_eq dab fa fb,
    ca, cb, two_mul]

-- Adapted from unpaired_descent for the second family of pairs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R1.lean#L659-L690 (via LTS Wiki)
lemma fifth_descent (k : ℕ) :
    ({t : ℕ | (¬ 3 ∣ t ∧ 4 * t ∈ S k) ∧ 25 ∣ t} : Set ℕ).ncard =
      if 5 ∣ k then ({y : ℕ | y ∈ S (k / 5) ∧ 20 ∣ y ∧ ¬ 3 ∣ y} : Set ℕ).ncard else 0 := by
  let A := {t : ℕ | (¬ 3 ∣ t ∧ 4 * t ∈ S k) ∧ 25 ∣ t}
  let B := {y : ℕ | y ∈ S (k / 5) ∧ 20 ∣ y ∧ ¬ 3 ∣ y}
  have down {t : ℕ} (ht : t ∈ A) : 5 ∣ k ∧ 4 * t / 5 ∈ B := by
    obtain ⟨⟨h3, hp, hk⟩, h25⟩ := ht
    have h : 5 * (4 * t / 5) = 4 * t := by omega
    have he := Nat.totient_mul_of_prime_of_dvd (n := 4 * t / 5)
      (by decide : Nat.Prime 5) (by omega)
    rw [h, hk] at he
    exact ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
  split_ifs with h5
  · have up {y : ℕ} (hy : y ∈ B) : 5 * y / 4 ∈ A := by
      obtain ⟨⟨hp, hk⟩, h20, h3⟩ := hy
      have he : (4 * (5 * y / 4)).totient = k := by
        rw [show 4 * (5 * y / 4) = 5 * y by omega,
          Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5) (by omega), hk]
        omega
      exact ⟨⟨by omega, by omega, he⟩, by omega⟩
    let e : A ≃ B := {
      toFun := fun t => ⟨4 * t.val / 5, (down t.property).2⟩
      invFun := fun y => ⟨5 * y.val / 4, up y.property⟩
      left_inv := fun t => Subtype.ext (by
        change 5 * (4 * t.val / 5) / 4 = t.val
        have hd := t.property.2
        omega)
      right_inv := fun y => Subtype.ext (by
        change 4 * (5 * y.val / 4) / 5 = y.val
        have hd := y.property.2.1
        omega) }
    exact Nat.card_congr e
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h5 (down h).1
    change A.ncard = 0
    rw [hA, Set.ncard_empty]

-- The argument adapts three_of_five to the new endpoint convention.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c15635d8d7885650432d8cdb3115a5db2599ea5c/reductions/oeis-a297475.R1.lean#L204-L225 (via LTS Wiki)
lemma endpoint_three (k u : ℕ) (five : 5 ∣ u) (nk : ¬ 5 ∣ k)
    (ou : Odd u) (uk : u.totient = k)
    (mx : ∀ y : ℕ, 0 < y → y.totient = k → y ≤ 2*u) : 3 ∣ u := by
  obtain ⟨t, rfl⟩ := five
  have ot : Odd t := by rw [Nat.odd_iff] at ou ⊢; omega
  have pt := ot.pos
  have nt : ¬ 5 ∣ t := by
    intro ht
    rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5) ht] at uk
    omega
  by_contra h
  have alt : (3*(4*t)).totient = k := by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three (by omega : ¬ 3 ∣ 4*t),
      show 4*t = 2*(2*t) by omega, Nat.totient_two_mul_of_even (even_two_mul _),
      Nat.totient_two_mul_of_odd ot]
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) nt] at uk
    omega
  have := mx _ (by omega) alt
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297475.main := by
  intro h1 h2
  have solve (k : ℕ) (hk : InSeq k) :
      ((S k).ncard = 2 ∨ Odd (S k).ncard) ∧
      (5 ∣ sInf (S k) → (S k).ncard ≠ 2 → (S k).ncard % 4 = 1) := by
    rw [Nat.odd_iff]
    by_cases sixteen : 16 ∣ k
    swap
    · rcases classify_below_sixteen hk sixteen with h | ⟨h, i⟩ | ⟨_,h⟩ <;> omega
    let u := sInf (S k)
    obtain ⟨ou, uk, top, un, bd⟩ := endpoints hk
    have hf := Set.finite_of_ncard_pos (s := S k) (by have := hk.1; omega)
    have mx (y : ℕ) (py : 0 < y) (hy : y.totient = k) : y ≤ 2*u :=
      (le_csSup hf.bddAbove (show y ∈ S k from ⟨py,hy⟩)).trans_eq top
    by_cases interior : ∃ x ∈ S k, 4 ∣ x
    swap
    · have count := fiber_count ou uk un bd
      have none : ((Icc 1 (sInf (S k)/2)).filter fun t => (4*t).totient = k) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨ht, e⟩ := mem_filter.mp ht
        have := (mem_Icc.mp ht).1
        exact interior ⟨4*t, ⟨by omega, e⟩, by omega⟩
      rw [none, card_empty] at count
      omega
    have total := first_count k (sInf (S k)) hf ou uk un
    rw [unpaired_descent] at total
    by_cases five : 5 ∣ sInf (S k)
    · obtain ⟨d, dcount⟩ := five_pairs k (sInf (S k)) five un mx hf
      rw [dcount, fifth_descent] at total
      have residue : (S k).ncard % 4 = 1 := by
        by_cases any : 3 ∣ k ∨ 5 ∣ k
        · have red := h2 k hk sixteen five interior any
          omega
        push Not at any
        have e := endpoint_three k (sInf (S k)) five any.2 ou uk mx
        rw [if_pos e, if_neg any.1, if_neg any.2] at total
        omega
      omega
    · have parity : (S k).ncard % 2 = 1 := by
        by_cases any : 3 ∣ k ∨ ¬ 3 ∣ sInf (S k)
        · have red := h1 k hk sixteen five interior any
          omega
        push Not at any
        rw [if_pos any.2, if_neg any.1] at total
        omega
      omega
  exact ⟨fun k hk => (solve k hk).1, fun k hk f _ n => (solve k hk).2 f n⟩

end OMA.R_oeis_a297475_R3
