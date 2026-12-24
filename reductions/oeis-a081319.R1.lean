import OMAStatements.S_oeis_a081319

-- Reduction oeis-a081319.R1 of A081319
-- Credit: @yuka30240
--
-- Write h(k) for the class number. Among squarefree k in residues 0 and
-- 1 modulo 3, consider the running maximum of floor(h(k)/2). At each
-- strict increase, count how many of the newly crossed even levels have
-- already appeared in residue 2. H1 and H2 are local finite comparisons
-- at even and odd record setters, respectively. They remain open. They
-- imply a stronger assertion than the required congruence, since an
-- earlier witness has to beat even an overshoot of the desired level.
--
-- The proof gives an unconditional bound by coprime divisor pairs,
-- constructs arbitrarily high crossings using diagonal forms, and
-- certifies the first 318 positive even levels without either hypothesis.
-- The hypotheses use only records beyond these levels.
--
-- The proposed witnesses come from https://oeis.org/A081319/b081319.txt
-- (OEIS Foundation Inc., CC BY-SA 4.0). They are checked internally.
-- Prior finite checks through 100 were recorded by @ordinarybob in
-- desk notes 548984 and 551080. The packed computation here is independent.

namespace OMA.R_oeis_a081319_R1

open Finset OMA.S_oeis_a081319

/-- At an even radicand, compare the record jump in floor(h/2) with
the number of distinct new even levels realized earlier in residue two.
The divisor count is a preliminary eligibility test. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Squarefree k → k%3≠2 → Even k →
    let b := max 318 (((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3≠2)).sup
      (fun t => classNumber t / 2))
    let w := ((fundDisc k).natAbs / 3).sqrt
    let cap := (((Icc 1 w) ×ˢ (Icc 1 w)).filter
      (fun p => p.1*p.2 ≤ w ∧ Nat.Coprime p.1 p.2 ∧ ¬ 3 ∣ p.2 ∧ ¬ 9 ∣ p.1 ∧
        (3 ∣ p.1 → 3 ∣ k) ∧ (k%4≠3 → ¬ 2 ∣ p.2 ∧ ¬ 4 ∣ p.1))).card
    let h := classNumber k / 2
    let V := ((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3=2)).image classNumber
    b < cap/2 → b < h → h-b ≤ ((Ioc b h).filter (fun t => 2*t ∈ V)).card

/-- The record jump comparison at an odd radicand. Both fundamental
discriminant conventions can occur here. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Squarefree k → k%3≠2 → Odd k →
    let b := max 318 (((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3≠2)).sup
      (fun t => classNumber t / 2))
    let w := ((fundDisc k).natAbs / 3).sqrt
    let cap := (((Icc 1 w) ×ˢ (Icc 1 w)).filter
      (fun p => p.1*p.2 ≤ w ∧ Nat.Coprime p.1 p.2 ∧ ¬ 3 ∣ p.2 ∧ ¬ 9 ∣ p.1 ∧
        (3 ∣ p.1 → 3 ∣ k) ∧ (k%4≠3 → ¬ 2 ∣ p.2 ∧ ¬ 4 ∣ p.1))).card
    let h := classNumber k / 2
    let V := ((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3=2)).image classNumber
    b < cap/2 → b < h → h-b ≤ ((Ioc b h).filter (fun t => 2*t ∈ V)).card

/- Finite comparison. For a=i+1 and -a<b≤a use c=a+j+[b<0].
In each parity of b, the exponent is floor((4ac-b²)/4). The sum in j
is geometric. A recurrence handles the two signs of each interior b.
At most w(w+1) pairs can contribute to any one digit, so the chosen
radix prevents carries. A periodic mask then tests earlier radicands.
The hexadecimal integer stores the witnesses for level 2i in 18-bit
slots numbered i from the least significant end, with slot zero unused. -/

/- Packing coefficients in a natural number with no carries. -/

lemma lower_digits {ι : Type} (S : Finset ι) (f : ι → ℕ) {B : ℕ}
    (hc : ∀ m, (S.filter (fun t => f t = m)).card < B) (i : ℕ) :
    (∑ t ∈ S, if f t < i then B^(f t) else 0) < B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : (∑ t ∈ S, if f t < i+1 then B^(f t) else 0) =
        (∑ t ∈ S, if f t < i then B^(f t) else 0) +
          (S.filter (fun t => f t = i)).card * B^i := by
      rw [card_filter,sum_mul,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro t _
      by_cases hi : f t = i
      · simp [hi]
      simp only [hi,if_false,zero_mul,add_zero,show f t < i+1 ↔ f t < i by omega]
    rw [he,pow_succ]
    have hu := Nat.mul_le_mul_right (B^i) (hc i)
    nlinarith

lemma packed_digit {ι : Type} (S : Finset ι) (f : ι → ℕ) {B : ℕ}
    (hc : ∀ m, (S.filter (fun t => f t = m)).card < B) (i : ℕ) :
    (∑ t ∈ S, B^(f t)) / B^i % B = (S.filter (fun t => f t = i)).card := by
  have hB : 0<B := lt_of_le_of_lt (Nat.zero_le _) (hc 0)
  let tail := ∑ t ∈ S, if i < f t then B^(f t-(i+1)) else 0
  have he : (∑ t ∈ S, B^(f t)) =
      (∑ t ∈ S, if f t < i then B^(f t) else 0) +
        B^i*((S.filter (fun t => f t = i)).card+B*tail) := by
    dsimp [tail]
    rw [card_filter,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro t _
    rcases lt_trichotomy (f t) i with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    simp only [if_neg h.not_gt,if_neg h.ne',if_pos h,zero_add]
    rw [← mul_assoc,← pow_succ,← pow_add,Nat.add_sub_of_le h]
  rw [he,Nat.add_mul_div_left _ _ (pow_pos hB _),Nat.div_eq_of_lt (lower_digits S f hc i),
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hc i)]

/- Decompose the half-open interval into two singletons and symmetric pairs. -/

lemma sum_interval (i : ℕ) (F : ℤ → ℕ) :
    (∑ b ∈ Ioc (-((i:ℤ)+1)) ((i:ℤ)+1), F b) =
      F (i+1) + F 0 + ∑ j ∈ range i, (F (j+1)+F (-(j+1))) := by
  classical
  induction i with
  | zero =>
    have h : Ioc (-1:ℤ) 1 = {0,1} := by ext b; simp; omega
    simp [h,add_comm]
  | succ i ih =>
    have h : Ioc (-((↑(i+1:ℕ):ℤ)+1)) ((↑(i+1:ℕ):ℤ)+1) =
        insert (-((i:ℤ)+1)) (insert ((↑(i+1:ℕ):ℤ)+1) (Ioc (-((i:ℤ)+1)) ((i:ℤ)+1))) := by
      ext b
      simp only [mem_insert,mem_Ioc]
      omega
    rw [h,sum_insert (by simp; omega),sum_insert (by simp),ih,sum_range_succ]
    push_cast
    ring

/- For each discriminant there is at most one last coefficient per pair. -/

lemma capacity (w : ℕ) :
    ((range w).sigma (fun i => Ioc (-((i:ℤ)+1)) ((i:ℤ)+1))).card = w*(w+1) := by
  rw [card_sigma]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ,ih,Int.card_Ioc]
    rw [show (((w:ℤ)+1)-(-((w:ℤ)+1))).toNat=2*(w+1) by omega]
    ring

lemma row_capacity (w : ℕ) (n : ℕ → ℕ) (g : (Σ _ : ℕ, ℤ × ℕ) → ℕ)
    (hg : ∀ i b j j', g ⟨i,b,j⟩ = g ⟨i,b,j'⟩ → j=j') (m : ℕ) :
    (((range w).sigma (fun i => Ioc (-((i:ℤ)+1)) ((i:ℤ)+1) ×ˢ range (n i))).filter
      (fun p => g p=m)).card ≤ w*(w+1) := by
  rw [← capacity]
  apply card_le_card_of_injOn (fun p => ⟨p.1,p.2.1⟩)
  · intro p hp
    obtain ⟨hi,hb⟩ := mem_sigma.mp (mem_filter.mp hp).1
    exact mem_sigma.mpr ⟨hi,(mem_product.mp hb).1⟩
  rintro ⟨i,b,j⟩ hx ⟨i',b',j'⟩ hy he
  obtain ⟨rfl,hb⟩ := Sigma.mk.inj he
  have : b=b' := eq_of_heq hb
  subst b'
  have ht := hg i b j j' ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  subst j'
  rfl

/- Bounds, conventions on the boundary, and recovery of the last coefficient. -/

lemma disc_sign (k : ℕ) : fundDisc k = -((fundDisc k).natAbs:ℤ) := by
  unfold fundDisc
  split <;> omega

lemma disc_size {a b c : ℤ} {D : ℕ} (ha : 1≤a) (hb : -a<b ∧ b≤a) (hc : a≤c)
    (h : b^2-4*a*c = -(D:ℤ)) : 3*a*a ≤ D ∧ c ≤ D := by
  have hx : b^2 ≤ a*a := by nlinarith [mul_nonneg (show 0≤a+b by omega) (show 0≤a-b by omega)]
  have hy : a*a ≤ a*c := by gcongr
  have hz : c ≤ a*c := le_mul_of_one_le_left (by omega) ha
  constructor <;> nlinarith

lemma disc_formula (i j : ℕ) (b : ℤ) (hb : -((i:ℤ)+1)<b ∧ b≤(i:ℤ)+1) :
    let a := i+1
    let c := (i:ℤ)+1+j+(if b<0 then 1 else 0)
    ((3*a*a + (a^2-b.natAbs^2+(if b<0 then 4*a else 0)) + 4*a*j : ℕ) : ℤ) =
      4*((i:ℤ)+1)*c-b^2 := by
  intro a c
  have h : b.natAbs^2 ≤ (i+1)^2 := Nat.pow_le_pow_left (by omega) _
  dsimp only [a,c]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_sub h]
  push_cast
  rw [sq_abs]
  split <;> ring

lemma fits {i j m M w : ℕ} {b : ℤ} (hm : m≤M) (hw : M < 3*(w+1)*(w+1))
    (h : 3*(i+1)*(i+1) + ((i+1)^2-b.natAbs^2+(if b<0 then 4*(i+1) else 0)) +
        4*(i+1)*j=m) :
    i<w ∧ j<(M-3*(i+1)*(i+1))/(4*(i+1))+1 := by
  constructor
  · by_contra! ht
    have hge : 3*(w+1)*(w+1) ≤ 3*(i+1)*(i+1) := by gcongr
    omega
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity),mul_comm j]
  omega

/- An exact finite formula with the same tie rule as the target. -/

lemma count_eq {k M w : ℕ} (hD : (fundDisc k).natAbs ≤ M) (hw : M < 3*(w+1)*(w+1)) :
    let n := fun i : ℕ => (M-3*(i+1)*(i+1))/(4*(i+1))+1
    let S := (range w).sigma (fun i => Ioc (-((i:ℤ)+1)) ((i:ℤ)+1) ×ˢ range (n i))
    let f : (Σ _ : ℕ, ℤ × ℕ) → ℕ := fun p =>
      let a := p.1+1
      3*a*a + (a^2-p.2.1.natAbs^2+(if p.2.1<0 then 4*a else 0)) + 4*a*p.2.2
    (S.filter (fun p => f p=(fundDisc k).natAbs)).card = classNumber k := by
  intro n S f
  let out := fun p : (Σ _ : ℕ, ℤ × ℕ) =>
    ((p.1:ℤ)+1,p.2.1,(p.1:ℤ)+1+p.2.2+(if p.2.1<0 then 1 else 0))
  unfold classNumber
  apply card_bij (fun p _ => out p)
  · rintro ⟨i,b,j⟩ ht
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    have hb : -((i:ℤ)+1)<b ∧ b≤(i:ℤ)+1 :=
      mem_Ioc.mp (mem_product.mp (mem_sigma.mp hm).2).1
    let c := (i:ℤ)+1+j+(if b<0 then 1 else 0)
    have hc : (i:ℤ)+1 ≤ c ∧ ((i:ℤ)+1=c → 0≤b) := by
      dsimp [c]
      split <;> omega
    have ht' : (↑(f ⟨i,b,j⟩):ℤ) = 4*((i:ℤ)+1)*c-b^2 := disc_formula i j b hb
    rw [he] at ht'
    have h : b^2-4*((i:ℤ)+1)*c = -((fundDisc k).natAbs:ℤ) := by omega
    have hh := disc_size (by omega) hb hc.1 h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,
      mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩⟩,?_⟩
    · change 1 ≤ (i:ℤ)+1 ∧ (i:ℤ)+1 ≤ (fundDisc k).natAbs
      omega
    · change -((fundDisc k).natAbs:ℤ) ≤ b ∧ b ≤ (fundDisc k).natAbs
      omega
    · change 1 ≤ c ∧ c ≤ (fundDisc k).natAbs
      omega
    exact ⟨h.trans (disc_sign k).symm,hb.1,hb.2,hc⟩
  · rintro ⟨i,b,j⟩ _ ⟨i',b',j'⟩ _ he
    simp only [out,Prod.mk.injEq] at he
    have hi : i=i' := by omega
    have hb : b=b' := he.2.1
    subst i' b'
    have hj : j=j' := by omega
    subst j'
    rfl
  rintro ⟨a,b,c⟩ ht
  obtain ⟨hm,h,hb,hb',hc,htie⟩ := mem_filter.mp ht
  have ha : 1 ≤ a := (mem_Icc.mp (mem_product.mp hm).1).1
  change b^2-4*a*c=fundDisc k at h
  rw [disc_sign] at h
  let i := (a-1).toNat
  let j := (c-a-(if b<0 then 1 else 0)).toNat
  have hi : (i:ℤ)+1=a := by dsimp [i]; omega
  have hj : (i:ℤ)+1+j+(if b<0 then 1 else 0)=c := by
    dsimp [j]
    split <;> omega
  have hb'' : -((i:ℤ)+1)<b ∧ b≤(i:ℤ)+1 := by rw [hi]; exact ⟨hb,hb'⟩
  have he : f ⟨i,b,j⟩ = (fundDisc k).natAbs := by
    have h1 : (↑(f ⟨i,b,j⟩):ℤ) = 4*((i:ℤ)+1)*
        ((i:ℤ)+1+j+(if b<0 then 1 else 0))-b^2 := disc_formula i j b hb''
    rw [hj,hi] at h1
    omega
  obtain ⟨hi',hj'⟩ := fits (i:=i) (j:=j) (b:=b) hD hw he
  refine ⟨⟨i,b,j⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr hi',
    mem_product.mpr ⟨mem_Ioc.mpr hb'',mem_range.mpr hj'⟩⟩,he⟩,?_⟩
  exact Prod.ext hi (Prod.ext rfl hj)

lemma digit_window (P a b c d : ℕ) (h : b+d ≤ c) :
    ((((P >>> a) % (1 <<< c)) >>> b) % (1 <<< d)) = (P >>> (a+b)) % (1 <<< d) := by
  rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ b,Nat.shiftRight_eq_div_pow _ b,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  rw [show (2:ℕ)^c = 2^b * 2^(c-b) by rw [← pow_add,Nat.add_sub_of_le (by omega : b≤c)],
      Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : d≤c-b))]

/- Separating the two possible parities of the middle coefficient. -/

lemma staircase (i d : ℕ) (F tag : ℕ → ℕ) (hF : Monotone F) :
    (∑ j ∈ range i, tag (j+1)*(2^d:ℕ)^(F (i+1)-F (j+1))) =
      Nat.rec (motive:=fun _ => ℕ) 0
        (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    change _ = (_ + tag (i+1)) <<< _
    rw [← ih,Nat.shiftLeft_eq,pow_mul,add_mul,sum_mul]
    apply congrArg (· + _)
    refine sum_congr rfl ?_
    intro j hj
    have hu := hF (show j+1 ≤ i+1 by have := mem_range.mp hj; omega)
    have hv := hF (show i+1 ≤ i+1+1 by omega)
    rw [mul_assoc,← pow_add,show F (i+1+1)-F (j+1)=(F (i+1)-F (j+1))+(F (i+1+1)-F (i+1)) by omega]

lemma signed_row (i d : ℕ) (F tag : ℕ → ℕ) (hF : Monotone F) (h0 : F 0=0) :
    (∑ b ∈ Ioc (-((i:ℤ)+1)) ((i:ℤ)+1),
      tag b.natAbs * (2^d:ℕ)^(F (i+1)-F b.natAbs+(if b<0 then i+1 else 0))) =
      tag (i+1) + (tag 0 <<< (d*F (i+1))) + (1+((1:ℕ) <<< (d*(i+1)))) *
        Nat.rec (motive:=fun _ => ℕ) 0
          (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i := by
  rw [sum_interval,← staircase i d F tag hF,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,
    pow_mul 2 d,pow_mul 2 d,mul_sum]
  have hj (j : ℕ) : ((j:ℤ)+1).natAbs = j+1 := by omega
  simp only [hj,Int.natAbs_neg,Int.natAbs_zero,h0,Nat.sub_zero,Nat.sub_self,ite_false,
    lt_self_iff_false,Nat.add_zero,if_neg (show ¬(i:ℤ)+1<0 by omega),pow_zero,mul_one]
  refine congrArg ((tag (i+1) + tag 0 * (2^d:ℕ)^F (i+1)) + ·) ?_
  refine sum_congr rfl ?_
  intro j _
  rw [if_neg (show ¬(j:ℤ)+1<0 by omega),if_pos (show -((j:ℤ)+1)<0 by omega),
    Nat.add_zero,pow_add]
  ring

lemma geometric_step {a d : ℕ} (ha : 0<a) (hd : 0<d) (n : ℕ) :
    (∑ t ∈ range n, (2^d:ℕ)^(a*t)) =
      (((1:ℕ) <<< (d*a*n))-1) / (((1:ℕ) <<< (d*a))-1) := by
  let x := (2^d:ℕ)^a
  have h : 1 < x := one_lt_pow₀ (one_lt_pow₀ (by decide : (1:ℕ)<2) hd.ne') ha.ne'
  have he : ((1:ℕ) <<< (d*a*n)) = x^n := by rw [Nat.shiftLeft_eq,one_mul,pow_mul,pow_mul]
  have he' : ((1:ℕ) <<< (d*a)) = x := by rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [he,he',← geom_sum_mul_of_one_le h.le,Nat.mul_div_cancel _ (by omega : 0 < x-1)]
  exact sum_congr rfl (fun i _ => pow_mul _ _ _)

/- A row of the table for a fixed parity. -/

lemma dense_row {d : ℕ} (hd : 0<d) (i n : ℕ) (F tag : ℕ → ℕ)
    (hF : Monotone F) (h0 : F 0=0) :
    let a := i+1
    let q := tag a + (tag 0 <<< (d*F a)) + (1+((1:ℕ) <<< (d*a))) *
      Nat.rec (motive:=fun _ => ℕ) 0
        (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i
    (∑ p ∈ Ioc (-((i:ℤ)+1)) ((i:ℤ)+1) ×ˢ range n,
      tag p.1.natAbs * (2^d:ℕ)^(a*a-F a + (F a-F p.1.natAbs+
        (if p.1<0 then a else 0)) + a*p.2)) =
    q * ((((1:ℕ) <<< (d*a*n))-1)/(((1:ℕ) <<< (d*a))-1)) <<< (d*(a*a-F a)) := by
  intro a q
  have hq := signed_row i d F tag hF h0
  change _ = q at hq
  rw [sum_product,Nat.shiftLeft_eq,pow_mul 2 d,← hq,
    ← geometric_step (by omega : 0<a) hd,sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro b _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [pow_add,pow_add]
  dsimp [a]
  ring

lemma floor_square (b : ℕ) :
    b^2+3*(b%2) = 4*((b*b+3)/4) := by
  rcases Nat.even_or_odd b with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [sq,show (x+x)*(x+x) = 4*(x*x) by ring]
    omega
  rw [sq,show (2*x+1)*(2*x+1)=4*(x*x+x)+1 by ring]
  omega

lemma exponent_link {a j b : ℕ} (h : b ≤ a) (r : ℕ) :
    let F := fun x : ℕ => (x*x+3)/4
    let e := 3*a*a+(a^2-b^2+4*r)+4*a*j
    let t := a*a-F a + (F a-F b+r) + a*j
    e = 4*t+3*(b%2) := by
  intro F e t
  have h1 : b*b ≤ a*a := Nat.mul_le_mul h h
  have h2 : F b ≤ F a := by dsimp [F]; omega
  have h3 : F a ≤ a*a := by dsimp [F]; omega
  have h4 := floor_square b
  rw [sq] at h4
  dsimp only [t,e,F]
  dsimp only [F] at h2 h3
  rw [sq,sq,show 3*a*a=3*(a*a) by ring,show 4*a*j=4*(a*j) by ring]
  omega

/- Recover coefficients after separating the discriminants modulo four. -/

lemma split_count {X : Type} (S : Finset X) (f g r : X → ℕ)
    (h : ∀ x ∈ S, r x < 2 ∧ f x = 4*g x + 3*r x)
    {p : ℕ} (hp : p<2) (m : ℕ) :
    ((S.filter (fun x => r x=p)).filter (fun x => g x=m)).card =
      (S.filter (fun x => f x=4*m+3*p)).card := by
  congr 1
  ext x
  simp only [mem_filter]
  by_cases hs : x ∈ S
  · have := h x hs
    simp only [hs,true_and]
    omega
  simp [hs]

lemma parity_digit {X : Type} (S : Finset X) (f g r : X → ℕ)
    (h : ∀ x ∈ S, r x < 2 ∧ f x = 4*g x + 3*r x)
    {B : ℕ} (hc : ∀ m, (S.filter fun x => f x=m).card < B)
    {p : ℕ} (hp : p<2) (m : ℕ) :
    (∑ x ∈ S, (if r x=p then 1 else 0)*B^(g x)) / B^m % B =
      (S.filter fun x => f x=4*m+3*p).card := by
  have he : (∑ x ∈ S, (if r x=p then 1 else 0)*B^(g x)) =
      ∑ x ∈ S.filter (fun x => r x=p), B^(g x) := by
    rw [sum_filter]
    exact sum_congr rfl (fun x _ => by split <;> simp)
  rw [he,← split_count S f g r h hp m]
  exact packed_digit _ _ (fun y => by rw [split_count S f g r h hp]; exact hc _) m

/- Each digit of the appropriate table is the class number of the target. -/

lemma dense_read {d w M : ℕ} (hd : 0<d) (hw : M<3*(w+1)*(w+1))
    (hb : w*(w+1)<2^d) {p : ℕ} (hp : p<2) {k m : ℕ}
    (hD : (fundDisc k).natAbs ≤ M) (he : (fundDisc k).natAbs=4*m+3*p) :
    let F := fun i : ℕ => (i*i+3)/4
    let tag := fun t : ℕ => if t%2=p then 1 else 0
    let P := ∑ i ∈ range w,
      let a := i+1
      let n := (M - 3*a*a)/(4*a)+1
      let q := tag a + (tag 0 <<< (d*F a)) + (1+((1:ℕ) <<< (d*a))) *
        Nat.rec (motive:=fun _ => ℕ) 0
          (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i
      q * ((((1:ℕ) <<< (d*a*n))-1)/(((1:ℕ) <<< (d*a))-1)) <<< (d*(a*a-F a))
    (P >>> (d*m)) % (1 <<< d) = classNumber k := by
  intro F tag P
  let n := fun i : ℕ => (M-3*(i+1)*(i+1))/(4*(i+1))+1
  let S := (range w).sigma (fun i => Ioc (-((i:ℤ)+1)) ((i:ℤ)+1) ×ˢ range (n i))
  let f : (Σ _ : ℕ, ℤ × ℕ) → ℕ := fun x =>
    let a := x.1+1
    3*a*a + (a^2-x.2.1.natAbs^2+(if x.2.1<0 then 4*a else 0)) + 4*a*x.2.2
  let g : (Σ _ : ℕ, ℤ × ℕ) → ℕ := fun x =>
    let a := x.1+1
    a*a-F a + (F a - F x.2.1.natAbs + (if x.2.1<0 then a else 0)) + a*x.2.2
  let r : (Σ _ : ℕ, ℤ × ℕ) → ℕ := fun x => x.2.1.natAbs%2
  have hF : Monotone F := by
    intro a b h
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul h h) 3)
  have hrel : ∀ x ∈ S, r x < 2 ∧ f x = 4*g x + 3*r x := by
    rintro ⟨i,b,j⟩ hx
    have hbi : -((i:ℤ)+1)<b ∧ b≤(i:ℤ)+1 :=
      mem_Ioc.mp (mem_product.mp (mem_sigma.mp hx).2).1
    refine ⟨Nat.mod_lt _ (by decide : 0<2),?_⟩
    have h := exponent_link (j:=j) (show b.natAbs ≤ i+1 by omega) (if b<0 then i+1 else 0)
    simpa only [f,g,r,F,mul_ite,mul_zero] using h
  have hf (i : ℕ) (b : ℤ) (j j' : ℕ) (h : f ⟨i,b,j⟩ = f ⟨i,b,j'⟩) : j=j' :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*(i+1)) (Nat.add_left_cancel h)
  have hs : (∑ x ∈ S, (if r x=p then 1 else 0)*(2^d:ℕ)^(g x)) = P := by
    dsimp only [S]
    rw [sum_sigma]
    exact sum_congr rfl (fun i _ => dense_row hd i (n i) F tag hF rfl)
  rw [← hs,Nat.shiftRight_eq_div_pow,pow_mul,Nat.shiftLeft_eq,one_mul]
  have hx := parity_digit S f g r hrel
    (fun z => (row_capacity w n f hf z).trans_lt hb) hp m
  rw [← he] at hx
  exact hx.trans (count_eq hD hw)

/- Read a radicand in either table. -/

lemma read_pair {d u v K : ℕ} (hd : 0<d)
    (hu : 4*K<3*(u+1)*(u+1)) (hbu : u*(u+1)<2^d)
    (hv : K<3*(v+1)*(v+1)) (hbv : v*(v+1)<2^d) :
    let F := fun i : ℕ => (i*i+3)/4
    let pack := fun (p w M : ℕ) =>
      let tag := fun t : ℕ => if t%2=p then 1 else 0
      ∑ i ∈ range w,
        let a := i+1
        let n := (M - 3*a*a)/(4*a)+1
        let q := tag a + (tag 0 <<< (d*F a)) + (1+((1:ℕ) <<< (d*a))) *
          Nat.rec (motive:=fun _ => ℕ) 0
            (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i
        q * ((((1:ℕ) <<< (d*a*n))-1)/(((1:ℕ) <<< (d*a))-1)) <<< (d*(a*a-F a))
    let E := pack 0 u (4*K)
    let O := pack 1 v K
    ∀ k : ℕ, k ≤ K →
      (if k%4=3 then (O >>> (d*(k/4))) % (1 <<< d)
        else (E >>> (d*k)) % (1 <<< d)) = classNumber k := by
  intro F pack E O k hk
  split
  · rename_i h
    have he : (fundDisc k).natAbs=k := by unfold fundDisc; rw [if_pos h]; omega
    exact dense_read hd hv hbv (show 1<2 by decide) (k:=k) (m:=k/4) (by omega) (by omega)
  rename_i h
  have he : (fundDisc k).natAbs=4*k := by unfold fundDisc; rw [if_neg h]; omega
  exact dense_read hd hu hbu (show 0<2 by decide) (k:=k) (m:=k) (by omega) (by omega)

/- Top bits serve as simultaneous strict comparisons, even if a lower digit carries. -/

lemma high_bit {d : ℕ} (hd : 0 < d) (P i : ℕ) :
    P.testBit (d*i+(d-1)) =
      decide (2^(d-1) ≤ P / (2^d)^i % 2^d) := by
  have he : 2^d=(2:ℕ)^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_add,← Nat.div_div_eq_div_mul,pow_mul,
    ← Nat.mod_mul_right_div_self,← he]
  have h : P/(2^d)^i%2^d < 2^(d-1)*2 := by rw [← he]; exact Nat.mod_lt _ (by positivity)
  have hp : 0 < 2^(d-1) := by positivity
  apply decide_eq_decide.mpr
  constructor
  · intro hs
    have hx := (Nat.le_div_iff_mul_le hp).mp hs.ge
    simpa using hx
  intro hs
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith))
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa)

lemma masked_lt {d A i P : ℕ} (hd : 0 < d)
    (hm : A.testBit (d*i+(d-1)) = true) (h : (P &&& A) = 0) :
    P/(2^d)^i % 2^d < 2^(d-1) := by
  have hb := congrArg (fun t : ℕ => t.testBit (d*i+(d-1))) h
  change (P &&& A).testBit (d*i+(d-1)) = (0:ℕ).testBit (d*i+(d-1)) at hb
  rw [Nat.testBit_and,hm,Bool.and_true,high_bit hd,Nat.testBit_eq_false_of_lt (by positivity),
    decide_eq_false_iff_not,not_le] at hb
  exact hb

lemma digit_comparison {X Y B H n q : ℕ} (hb : B=H*2) (hq : 0<q)
    (hn : 0<n) (hn' : n≤H)
    (ht : Y / q % B = H-n) (hx : X / q % B < H) (hz : (X+Y)/q%B < H) :
    X/q%B < n := by
  rw [Nat.add_div hq,Nat.add_mod, Nat.add_mod (X/q) (Y/q),ht] at hz
  have ha : (X/q%B + (H-n)) < B := by omega
  rw [Nat.mod_eq_of_lt ha] at hz
  split at hz
  · rw [Nat.mod_eq_of_lt (show 1<B by omega),Nat.mod_eq_of_lt (by omega)] at hz
    omega
  rw [Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt ha] at hz
  omega

/- Compare every digit in a prefix against the same threshold. -/

lemma repeated_digit {B T l i : ℕ} (ht : T < B) (hi : i < l) :
    (T * ∑ t ∈ range l, B^t) / B^i % B = T := by
  have hb : 0<B := by omega
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    have he : T * (∑ t ∈ range (l+1), B^t) = T + B*(T * ∑ t ∈ range l, B^t) := by
      rw [sum_range_succ',pow_zero,mul_add,mul_one,add_comm,← mul_assoc B T,mul_sum,mul_sum]
      congr 1
      exact sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
    rw [he]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt ht,zero_add]
      exact ih (by omega)

lemma lower_by_mask {d P A n l i : ℕ} (hd : 0<d) (hn : 0<n) (hn' : n≤2^(d-1))
    (hm : A.testBit (d*i+(d-1)) = true) (hi : i<l)
    (hp : (P &&& A) = 0)
    (hx :
      let z := (1:ℕ) <<< (d*l)
      ((P % z + ((1 <<< (d-1))-n)*((z-1)/((1 <<< d)-1))) &&& A) = 0) :
    (P >>> (d*i)) % (1 <<< d) < n := by
  have he : (2:ℕ)^d=2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
  have hge : (∑ t ∈ range l, ((2:ℕ)^d)^t) =
       (((1:ℕ) <<< (d*l))-1) / (((1:ℕ) <<< d)-1) := by
    simpa only [one_mul,mul_one] using geometric_step (by decide : 0<1) hd l
  dsimp only at hx
  rw [← hge,Nat.shiftLeft_eq _ (d-1),one_mul] at hx
  have hcut : P % ((1:ℕ) <<< (d*l)) / (2^d)^i % 2^d = P / (2^d)^i % 2^d := by
    have h := digit_window P 0 (d*i) (d*l) d (by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left d hi)
    simpa only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,zero_add,pow_zero,
      Nat.div_one,pow_mul] using h
  rw [Nat.shiftRight_eq_div_pow,pow_mul,Nat.shiftLeft_eq,one_mul,← hcut]
  exact digit_comparison he (by positivity) hn hn' (repeated_digit (by omega) hi)
    (hcut.trans_lt (masked_lt hd hm hp)) (masked_lt hd hm hx)

/- A periodic mask built by a geometric progression. -/

lemma marker {m q d i : ℕ} {ok : ℕ → Bool}
    (hm : 0 < m) (hd : 0<d) (hi : i < m*q) (hok : ok (i%m) = true) :
    ((1 <<< (d-1)) * (∑ a ∈ (range m).filter (fun t => ok t = true), ((1:ℕ) <<< (d*a))) *
      ((((1:ℕ) <<< (d*m*q))-1) / (((1:ℕ) <<< (d*m))-1))).testBit (d*i+(d-1)) = true := by
  let U := (range m).filter (fun t => ok t=true)
  let S := U ×ˢ range q
  let g := fun x : ℕ × ℕ => x.1+m*x.2
  have small (j : ℕ) : (S.filter (fun x => g x=j)).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨a,b⟩ ht ⟨c,e⟩ hu
    simp only [S,U,g,mem_filter,mem_product,mem_range] at ht hu
    have he := ht.2.trans hu.2.symm
    have hh := congrArg (· % m) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ht.1.1.1,Nat.mod_eq_of_lt hu.1.1.1] at hh
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he))
  have hs : 0 < (S.filter (fun x => g x=i)).card := by
    apply card_pos.mpr
    refine ⟨(i%m,i/m),?_⟩
    simp only [S,U,g,mem_filter,mem_product,mem_range]
    exact ⟨⟨⟨Nat.mod_lt _ hm,hok⟩,(Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])⟩,
      Nat.mod_add_div _ _⟩
  have he : (∑ a ∈ U, ((1:ℕ) <<< (d*a))) *
      ((((1:ℕ) <<< (d*m*q))-1) / (((1:ℕ) <<< (d*m))-1)) =
      ∑ x ∈ S, (2^d:ℕ)^(g x) := by
    rw [← geometric_step hm hd,sum_mul]
    dsimp only [S]
    rw [sum_product]
    apply sum_congr rfl
    intro a ha
    rw [Nat.one_shiftLeft,pow_mul,mul_sum]
    exact sum_congr rfl (fun j _ => (pow_add _ _ _).symm)
  have hx := packed_digit S g (fun j => (small j).trans_lt (Nat.one_lt_two_pow hd.ne')) i
  have h1 := small i
  rw [show (S.filter (fun x => g x=i)).card = 1 by omega] at hx
  rw [mul_assoc,he,Nat.one_shiftLeft,mul_comm,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,
    decide_eq_true (show d*i+(d-1)≥d-1 by omega),Bool.true_and,Nat.add_sub_cancel,
    Nat.testBit_eq_decide_div_mod_eq,pow_mul]
  have hdiv : (2:ℕ) ∣ 2^d := dvd_pow_self 2 hd.ne'
  rw [← Nat.mod_mod_of_dvd _ hdiv,hx]
  decide

/- Only the residues 1 and 2 modulo four use the even discriminant.
The remaining possible residue is 3, encoded at index k/4 in the odd table. -/

lemma mask_bound {E O d K q : ℕ} (hd : 0<d) (hQ : K+1=36*q)
    (ht : ∀ k : ℕ, k ≤ K →
      (if k%4=3 then (O >>> (d*(k/4))) % (1 <<< d)
        else (E >>> (d*k)) % (1 <<< d)) = classNumber k)
    {L n : ℕ} (hn : 0 < n) (hh : n ≤ 2^(d-1)) (hl : L≤K)
    (test :
      let radix := 1 <<< d
      let half := 1 <<< (d-1)
      let mask := fun (m : ℕ) (ok : ℕ → Bool) =>
        let piece := ∑ i ∈ (range m).filter (fun i => ok i = true), ((1:ℕ) <<< (d*i))
        half * piece * ((((1:ℕ) <<< (d*m*q))-1) / (((1:ℕ) <<< (d*m))-1))
      let valid := fun t : ℕ => t%3 != 2 && t%9 != 0
      let A0 := mask 36 (fun t => t%4 != 0 && t%4 != 3 && valid t)
      let A1 := mask 9 (fun t => valid (4*t+3))
      let ok := fun (P A n l : ℕ) =>
        let z := (1:ℕ) <<< (d*l)
        ((P % z + (half-n)*((z-1)/(radix-1))) &&& A) == 0
      (E &&& A0) = 0 ∧ (O &&& A1) = 0 ∧
        ok E A0 n L ∧ ok O A1 n (L/4))
    {k : ℕ} (hk : k<L) (hf : Squarefree k) (hr : k%3≠2) : classNumber k < n := by
  obtain ⟨hE,hO,he,ho⟩ := test
  have hk9 : ¬ 9 ∣ k := fun h => (by decide : (3:ℕ)≠1) (Nat.isUnit_iff.mp (hf 3 h))
  have hk4 : ¬ 4 ∣ k := fun h => (by decide : (2:ℕ)≠1) (Nat.isUnit_iff.mp (hf 2 h))
  rw [← ht _ (by omega)]
  split
  · rename_i hk3
    apply lower_by_mask (l:=L/4) hd hn hh _ (by omega) hO (beq_iff_eq.mp ho)
    apply marker (by decide : 0<9) hd (by omega)
    simp only [Bool.and_eq_true,bne_iff_ne]
    omega
  apply lower_by_mask hd hn hh _ hk hE (beq_iff_eq.mp he)
  apply marker (by decide : 0<36) hd (by omega)
  simp only [Bool.and_eq_true,bne_iff_ne]
  omega

/- Certify that all the specified even levels are reached at residue two
before either of the other two residues reaches or exceeds that level. -/

theorem domination {E O d K q r : ℕ} (hd : 0<d) (hQ : K+1=36*q) (hs : 2*r ≤ 2^(d-1))
    (ht : ∀ k : ℕ, k ≤ K →
      (if k%4=3 then (O >>> (d*(k/4))) % (1 <<< d)
        else (E >>> (d*k)) % (1 <<< d)) = classNumber k)
    (pick : ℕ → ℕ)
    (test :
      let radix := 1 <<< d
      let half := 1 <<< (d-1)
      let mask := fun (m : ℕ) (ok : ℕ → Bool) =>
        let piece := ∑ i ∈ (range m).filter (fun i => ok i = true), ((1:ℕ) <<< (d*i))
        half * piece * ((((1:ℕ) <<< (d*m*q))-1) / (((1:ℕ) <<< (d*m))-1))
      let valid := fun t : ℕ => t%3 != 2 && t%9 != 0
      let A0 := mask 36 (fun t => t%4 != 0 && t%4 != 3 && valid t)
      let A1 := mask 9 (fun t => valid (4*t+3))
      let ok := fun (P A n l : ℕ) =>
        let z := (1:ℕ) <<< (d*l)
        ((P % z + (half-n)*((z-1)/(radix-1))) &&& A) == 0
      (E &&& A0) = 0 ∧ (O &&& A1) = 0 ∧
      ((List.range r).all fun i =>
        let k := pick (i+1)
        let n := if k%4=3 then (O >>> (d*(k/4))) % radix else (E >>> (d*k)) % radix
        decide (0 < k ∧ k ≤ K ∧ k%3=2 ∧ Squarefree k ∧ n = 2*(i+1) ∧
          ok E A0 (2*(i+1)) k ∧ ok O A1 (2*(i+1)) (k/4))) = true)
    {n : ℕ} (hn : 1≤n) (he : Even n) (hr : n≤2*r) :
    ∃ j : ℕ, 0 < j ∧ Squarefree j ∧ j%3=2 ∧ classNumber j = n ∧
      ∀ k < j, Squarefree k → k%3≠2 → classNumber k < n := by
  rw [Nat.even_iff] at he
  obtain ⟨hE,hO,h⟩ := test
  have hi : n/2-1 ∈ List.range r := List.mem_range.mpr (by omega)
  have hx := List.all_eq_true.mp h _ hi
  dsimp only at hx
  rw [decide_eq_true_eq,show n/2-1+1=n/2 by omega,show 2*(n/2)=n by omega] at hx
  obtain ⟨hp,hk,hm,hf,heq,he',ho⟩ := hx
  rw [ht _ hk] at heq
  exact ⟨_,hp,hf,hm,heq,fun _ ha hb hc =>
    mask_bound hd hQ ht hn (hr.trans hs) hk ⟨hE,hO,he',ho⟩ ha hb hc⟩

/- Against the even levels through 636, test the two possible discriminant types. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem stripe_table_636 :
    let d := 18
    let F := fun i : ℕ => (i*i+3)/4
    let pack := fun (p w M : ℕ) =>
      let tag := fun t : ℕ => if t%2=p then 1 else 0
      ∑ i ∈ range w,
        let a := i+1
        let n := (M - 3*a*a)/(4*a)+1
        let q := tag a + (tag 0 <<< (d*F a)) + (1+((1:ℕ) <<< (d*a))) *
          Nat.rec (motive:=fun _ => ℕ) 0
            (fun t r => (r + tag (t+1)) <<< (d*(F (t+2)-F (t+1)))) i
        q * ((((1:ℕ) <<< (d*a*n))-1)/(((1:ℕ) <<< (d*a))-1)) <<< (d*(a*a-F a))
    let E := pack 0 437 573692
    let O := pack 1 218 143423
    let e := 18
    let A := 0x1d6ae894bde2b16a029a2c17d9b5aea9741d58b8d635b5b3d1769f58692713a9bc32737fdeb1e73719a6f98c0d995fe63b19c3fd88fdd83026d0e98a52719198afa4fb6964967ae1d956577355852d6d3e976de587d93cfd604f5516168ca957497c2bd506e5c7d55e0667095374e55e994f7251d2966fd4d71534216173d392e4a17514717639530be4ad691999566553bc25e86915a961c295a4659174fbd23ea68fd6a4e07513ba551b5401545ea90d69453d4e7ad4a319025648494f2f93c7f5078d3d0950ca65c35510ea494fd08e641114ef1e4a9a8e67e446b4d619416a906d933398e5d938618d2c23d118c1fd33a28cee1499e8b8252f174c0b6428b4cc32421f4bc152d518aff138ca8b6ea2d4e8d30d32f54a7b12cbf4a4393bc3c9ce92c168ab322fe28aa51290a8a6ee27ed89566295289965250e88ed626fd88d712ccb4841130d949e4e24668753e2dbb48759301dc7d0927bd876e224b5485b5261987b9e2be98718d26c18844a206d86d0a1bea85ff9236a8714e1935874a521f745aa11c328633e1bfd45b0a178585a6518674654e19b14526114c545cae1597458c11b81867b51e11c55a917ee84cb214f184622144d44895173b44d8112f7449a60f19445411659841ba16a5440be137a846b5176b4368913b68336e0e25844120f5d834521081434310ccd42dc20bca82fae0a7542efd0db982b790c4282da10c0982b3a0aff4291e09bd822460a71822d9098541fbe08828273207e14203907fe8267e07a542066070f4186e06ed81cf10792815b906de81ae10541419820675812da053a813d90549810c105b28109104d180db2057680d7903e180ffe036140d49039d40c3e02e580a3102b940a9a0217408f6031e8076101e7406f50241406620269c05510141804820189805c901154045200eb4035600c6802b1012bc02720099801be007340155004e801490043400c200494009200194005900128002900068000e000140000
    let pick := fun i => (A >>> (e*i)) % (1 <<< e)
    let radix := 1 <<< d
    let half := 1 <<< (d-1)
    let mask := fun (m : ℕ) (ok : ℕ → Bool) =>
      let piece := ∑ i ∈ (range m).filter (fun i => ok i = true), ((1:ℕ) <<< (d*i))
      half * piece * ((((1:ℕ) <<< (d*m*3984))-1) / (((1:ℕ) <<< (d*m))-1))
    let valid := fun t : ℕ => t%3 != 2 && t%9 != 0
    let A0 := mask 36 (fun t => t%4 != 0 && t%4 != 3 && valid t)
    let A1 := mask 9 (fun t => valid (4*t+3))
    let ok := fun (P A n l : ℕ) =>
      let z := (1:ℕ) <<< (d*l)
      ((P % z + (half-n)*((z-1)/(radix-1))) &&& A) == 0
    (E &&& A0) = 0 ∧ (O &&& A1) = 0 ∧
    ((List.range 318).all fun i =>
      let k := pick (i+1)
      let n := if k%4=3 then (O >>> (d*(k/4))) % radix else (E >>> (d*k)) % radix
      decide (0 < k ∧ k ≤ 143423 ∧ k%3=2 ∧ Squarefree k ∧ n = 2*(i+1) ∧
        ok E A0 (2*(i+1)) k ∧ ok O A1 (2*(i+1)) (k/4))) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
/-- The finite part of the record comparison. For every even level in this
range, an occurrence in residue two precedes the first time either of the
other two residues reaches or passes the level. -/
theorem stripe_certified_636 {n : ℕ} (hn : 1≤n) (he : Even n) (hr : n≤636) :
    ∃ j : ℕ, 0 < j ∧ Squarefree j ∧ j%3=2 ∧ classNumber j = n ∧
      ∀ k < j, Squarefree k → k%3≠2 → classNumber k < n :=
  domination (d:=18) (K:=143423) (q:=3984) (r:=318) (by decide) (by decide) (by decide)
    (read_pair (d:=18) (u:=437) (v:=218) (K:=143423)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun i => ((0x1d6ae894bde2b16a029a2c17d9b5aea9741d58b8d635b5b3d1769f58692713a9bc32737fdeb1e73719a6f98c0d995fe63b19c3fd88fdd83026d0e98a52719198afa4fb6964967ae1d956577355852d6d3e976de587d93cfd604f5516168ca957497c2bd506e5c7d55e0667095374e55e994f7251d2966fd4d71534216173d392e4a17514717639530be4ad691999566553bc25e86915a961c295a4659174fbd23ea68fd6a4e07513ba551b5401545ea90d69453d4e7ad4a319025648494f2f93c7f5078d3d0950ca65c35510ea494fd08e641114ef1e4a9a8e67e446b4d619416a906d933398e5d938618d2c23d118c1fd33a28cee1499e8b8252f174c0b6428b4cc32421f4bc152d518aff138ca8b6ea2d4e8d30d32f54a7b12cbf4a4393bc3c9ce92c168ab322fe28aa51290a8a6ee27ed89566295289965250e88ed626fd88d712ccb4841130d949e4e24668753e2dbb48759301dc7d0927bd876e224b5485b5261987b9e2be98718d26c18844a206d86d0a1bea85ff9236a8714e1935874a521f745aa11c328633e1bfd45b0a178585a6518674654e19b14526114c545cae1597458c11b81867b51e11c55a917ee84cb214f184622144d44895173b44d8112f7449a60f19445411659841ba16a5440be137a846b5176b4368913b68336e0e25844120f5d834521081434310ccd42dc20bca82fae0a7542efd0db982b790c4282da10c0982b3a0aff4291e09bd822460a71822d9098541fbe08828273207e14203907fe8267e07a542066070f4186e06ed81cf10792815b906de81ae10541419820675812da053a813d90549810c105b28109104d180db2057680d7903e180ffe036140d49039d40c3e02e580a3102b940a9a0217408f6031e8076101e7406f50241406620269c05510141804820189805c901154045200eb4035600c6802b1012bc02720099801be007340155004e801490043400c200494009200194005900128002900068000e000140000 : ℕ) >>> (18*i)) % (1 <<< 18))
    stripe_table_636 hn he hr

/- Elementary restrictions on the leading coefficient and the discriminant. -/

lemma square_mod_four (x : ℤ) : x^2 % 4=0 ∨ x^2 % 4=1 := by
  rcases Int.even_or_odd x with ⟨y,h⟩|⟨y,h⟩
  · left
    rw [h,show (y+y)^2=4*y^2 by ring]
    omega
  right
  rw [h,show (2*y+1)^2=4*(y^2+y)+1 by ring]
  omega

lemma middle_even {k : ℕ} {a b c : ℤ}
    (h : b^2 - 4*a*c = -4*(k:ℤ)) : ∃ x : ℤ, b=2*x ∧ x^2+k=a*c := by
  have hb : Even (b^2) := by
    refine ⟨2*(a*c-k),?_⟩
    linear_combination h
  obtain ⟨x,hx⟩ := (Int.even_pow.mp hb).1
  refine ⟨x,by omega,?_⟩
  rw [hx] at h
  linarith

lemma no_four {k : ℕ} (hk : Squarefree k) (hk' : k%4≠3) {a b c : ℤ}
    (h : b^2 - 4*a*c = -4*(k:ℤ)) : ¬(4:ℤ) ∣ a := by
  have h4 : ¬4 ∣ k := fun h => (by decide : (2:ℕ) ≠ 1) (Nat.isUnit_iff.mp (hk 2 h))
  obtain ⟨x,_,hx⟩ := middle_even h
  rintro ⟨t,rfl⟩
  rw [mul_assoc] at hx
  have := square_mod_four x
  omega

lemma discriminant_primitive {k : ℕ} (hk : Squarefree k) {a b c : ℤ}
    (h : b^2 - 4*a*c = fundDisc k) {m : ℕ}
    (hb : (m:ℤ) ∣ b) (ha : (m:ℤ)^2 ∣ a) : m=1 := by
  have hd : (m:ℤ)^2 ∣ fundDisc k := by
    rw [← h]
    exact dvd_sub (pow_dvd_pow_of_dvd hb 2)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
  unfold fundDisc at hd h
  apply Nat.isUnit_iff.mp
  apply hk
  split at hd
  · rw [dvd_neg, sq, ← Nat.cast_mul,Int.natCast_dvd_natCast] at hd
    exact hd
  rename_i hn
  rw [if_neg hn] at h
  have h2 : ¬2 ∣ m := by
    rintro ⟨z,rfl⟩
    apply no_four hk hn h
    apply dvd_trans _ ha
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact dvd_mul_right 4 _
  have hco : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  rw [neg_mul,dvd_neg,sq,← Nat.cast_mul,← Nat.cast_ofNat (n:=4),← Nat.cast_mul,
    Int.natCast_dvd_natCast] at hd
  exact ((hco.mul_left hco).mul_right (hco.mul_left hco)).dvd_of_dvd_mul_left hd

/- Comparison with a fixed reduced form of the same leading coefficient. -/

lemma two_roots {a b c b₀ c₀ D : ℤ} (h : b^2-4*a*c=D) (h₀ : b₀^2-4*a*c₀=D) :
    b-b₀ = 2*((b-b₀)/2) ∧ b+b₀ = 2*((b+b₀)/2) ∧ a ∣ ((b-b₀)/2) * ((b+b₀)/2) := by
  have h4 : 4 ∣ (b-b₀)^2 + 2*b₀*(b-b₀) :=
    ⟨a*(c-c₀),by linear_combination h - h₀⟩
  have h2 : Even ((b-b₀)^2) := by
    obtain ⟨x,hx⟩ := h4
    exact ⟨2*x-b₀*(b-b₀),by linear_combination hx⟩
  obtain ⟨u,hu⟩ := (Int.even_pow.mp h2).1
  have h1 : b-b₀ = 2*((b-b₀)/2) := by omega
  have h3 : b+b₀ = 2*((b+b₀)/2) := by omega
  refine ⟨h1,h3,c-c₀,?_⟩
  have h5 : (b-b₀)*(b+b₀)=4*a*(c-c₀) := by linear_combination h - h₀
  rw [h1,h3] at h5
  linarith

lemma second_factor {a y z : ℤ} (ha : 0 < a) (h : a ∣ y*z) :
    ((a.natAbs / a.natAbs.gcd y.natAbs : ℕ) : ℤ) ∣ z := by
  let g := a.natAbs.gcd y.natAbs
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  rw [Int.natCast_dvd]
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  have he := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul] at he
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact he

lemma complementary {k : ℕ} (hk : Squarefree k) {a b c : ℤ}
    (h : b^2-4*a*c = fundDisc k) {u v : ℕ} (huv : (u:ℤ)*v=a)
    {y z : ℤ} (hy : (u:ℤ) ∣ y) (hz : (v:ℤ) ∣ z) (hb : b=y+z) :
    Nat.Coprime u v := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have h1 : (↑(u.gcd v) : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (↑(u.gcd v) : ℤ) ∣ v := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  apply discriminant_primitive hk h
  · rw [hb]
    exact dvd_add (h1.trans hy) (h2.trans hz)
  rw [← huv,sq]
  exact mul_dvd_mul h1 h2

/- A unitary divisor attached to a root relative to a reference root. -/

lemma coordinates {k : ℕ} (hk : Squarefree k) {a b c r s : ℤ}
    (ha : 0 < a) (h : b^2-4*a*c = fundDisc k) (h₀ : r^2-4*a*s = fundDisc k) :
    let y := (b-r)/2
    let u := a.natAbs.gcd y.natAbs
    let v := a.natAbs / u
    u*v=a.natAbs ∧ Nat.Coprime u v ∧ Nat.Coprime v r.natAbs ∧
      (u:ℤ) ∣ y ∧ (v:ℤ) ∣ y+r ∧ b-r = 2*y := by
  intro y u v
  obtain ⟨hy,hz,hp⟩ := two_roots h h₀
  have hu : (u:ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hv : (v:ℤ) ∣ (b+r)/2 := second_factor ha hp
  have hy' : b-r = 2*y := hy
  have hev : y+r = (b+r)/2 := by omega
  rw [← hev] at hv
  have he : u*v = a.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he' : (u:ℤ)*v = a := by rw [← Nat.cast_mul,he]; omega
  have hc := complementary hk h he' hu hv (by omega)
  refine ⟨he,hc,?_,hu,hv,hy'⟩
  apply Nat.coprime_of_dvd
  intro p hpr hpv hpr'
  have hdv : (p:ℤ) ∣ v := Int.natCast_dvd_natCast.mpr hpv
  have hd : (p:ℤ) ∣ y := (dvd_add_left (Int.natCast_dvd.mpr hpr')).mp (hdv.trans hv)
  have hpu : p ∣ u := Nat.dvd_gcd (he ▸ dvd_mul_of_dvd_right hpv _) (Int.natCast_dvd.mp hd)
  exact hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)

lemma square_mod_three (x : ℤ) : x^2 % 3=0 ∧ 3 ∣ x ∨ x^2 % 3=1 := by
  have h : x=3*(x/3) ∨ x=3*(x/3)+1 ∨ x=3*(x/3)+2 := by omega
  rcases h with h|h|h
  · left
    have : x^2=3*(3*(x/3)^2) := by linear_combination (x+3*(x/3))*h
    omega
  · right
    have : x^2=3*(3*(x/3)^2+2*(x/3))+1 := by linear_combination (x+3*(x/3)+1)*h
    omega
  right
  have : x^2=3*(3*(x/3)^2+4*(x/3)+1)+1 := by linear_combination (x+3*(x/3)+2)*h
  omega

lemma over_three {k : ℕ} (hbad : k%3≠2) {a b c : ℤ}
    (h : b^2-4*a*c = fundDisc k) (ha : (3:ℤ) ∣ a) : (3:ℤ) ∣ b ∧ 3 ∣ k := by
  obtain ⟨t,rfl⟩ := ha
  rw [show 4*(3*t)*c = 12*(t*c) by ring] at h
  have := square_mod_three b
  unfold fundDisc at h
  split at h <;> omega

/- Squarefree radicands divisible by six with arbitrarily many diagonal forms. -/

lemma many_divisors (n : ℕ) :
    ∃ k : ℕ, 6 ∣ k ∧ 6 ≤ k ∧ Squarefree k ∧
      ∃ S : Finset ℕ, S.card = n ∧ ∀ d ∈ S, d ∣ k ∧ d^2 ≤ k := by
  induction n with
  | zero => exact ⟨6,dvd_refl _,le_rfl,by decide +kernel,∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨k,h6,hk,hf,S,hcard,hS⟩ := ih
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (k+1)
    have hp' : 1≤p := by omega
    have hne : k ∉ S := by
      intro h
      nlinarith [(hS k h).2]
    refine ⟨p*k,dvd_mul_of_dvd_right h6 _,hk.trans (Nat.le_mul_of_pos_left _ hp'),
      (Nat.squarefree_mul (Nat.coprime_of_lt_prime (by omega) hp hprime)).mpr
        ⟨hprime.prime.squarefree,hf⟩,insert k S,by rw [card_insert_of_notMem hne,hcard],?_⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨dvd_mul_left _ _,by rw [sq]; gcongr; omega⟩
    exact ⟨dvd_mul_of_dvd_right (hS d hd).1 _,(hS d hd).2.trans (Nat.le_mul_of_pos_left _ hp')⟩

lemma unbounded_classes (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ Squarefree k ∧ k%3=0 ∧ n ≤ classNumber k := by
  obtain ⟨k,h6,hk,hf,S,hS,hd⟩ := many_divisors n
  have hD : fundDisc k = -4*(k:ℤ) := if_neg (by omega)
  refine ⟨k,by omega,hf,by omega,?_⟩
  unfold classNumber
  rw [← hS]
  apply card_le_card_of_injOn (fun d : ℕ => ((d:ℤ),(0:ℤ),((k/d:ℕ):ℤ)))
  · intro d hmem
    obtain ⟨hdv,hsq⟩ := hd d hmem
    have hd' : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
    have hlo : d ≤ k / d := (Nat.le_div_iff_mul_le hd').mpr (by rwa [← sq])
    have hup : k / d ≤ k := Nat.div_le_self _ _
    have he : (d:ℤ) * (↑(k/d):ℤ) = k := by exact_mod_cast Nat.mul_div_cancel' hdv
    change _ ∈ Finset.filter _ _
    simp only [mem_filter,mem_product,mem_Icc,hD]
    refine ⟨by omega,?_,by omega,by omega,by omega,by omega⟩
    linear_combination -4 * he
  intro a ha b hb hab
  exact Int.ofNat_inj.mp (congrArg Prod.fst hab)

/- The pair (u,v) determines the full form. The two primes 2 and 3 give
additional restrictions on the possible pairs. -/

lemma identify {a r b b' y y' : ℤ} (hb : -a < b ∧ b ≤ a) (hb' : -a < b' ∧ b' ≤ a)
    {u v : ℕ} (he : u*v=a.natAbs) (hc : Nat.Coprime u v)
    (hu : (u:ℤ) ∣ y) (hu' : (u:ℤ) ∣ y') (hv : (v:ℤ) ∣ y+r) (hv' : (v:ℤ) ∣ y'+r)
    (hy : b-r=2*y) (hy' : b'-r=2*y') : b=b' := by
  have hx : v ∣ (y-y').natAbs := by
    apply Int.natCast_dvd.mp
    simpa only [add_sub_add_right_eq_sub] using dvd_sub hv hv'
  have hd : a ∣ y-y' := Int.natAbs_dvd_natAbs.mp
    (he ▸ hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (dvd_sub hu hu')) hx)
  have : y-y'=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

lemma exclusions {k : ℕ} (hk : Squarefree k) (hbad : k%3≠2) {a r s : ℤ}
    (h : r^2-4*a*s=fundDisc k) {u v : ℕ} (he : u*v=a.natAbs)
    (hc : Nat.Coprime v r.natAbs) :
    ¬ 3 ∣ v ∧ ¬ 9 ∣ u ∧ (3 ∣ u → 3 ∣ k) ∧
      (k%4≠3 → ¬ 2 ∣ v ∧ ¬ 4 ∣ u) := by
  have ha (p : ℕ) (hp : p ∣ u*v) : (p:ℤ) ∣ a := Int.natCast_dvd.mpr (he ▸ hp)
  refine ⟨?_,?_,?_,?_⟩
  · intro h3
    have hdr := (over_three hbad h (ha 3 (dvd_mul_of_dvd_right h3 _))).1
    have hr : 3 ∣ r.natAbs := Int.natCast_dvd.mp hdr
    exact Nat.prime_three.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h3 hr)
  · intro h9
    have h3 : 3 ∣ u := dvd_trans (by decide : 3 ∣ (9:ℕ)) h9
    have hdr := (over_three hbad h (ha 3 (dvd_mul_of_dvd_left h3 _))).1
    have hh := discriminant_primitive hk h (m:=3) hdr (ha 9 (dvd_mul_of_dvd_left h9 _))
    omega
  · exact fun h3 => (over_three hbad h (ha 3 (dvd_mul_of_dvd_left h3 _))).2
  intro h4
  rw [fundDisc,if_neg h4] at h
  refine ⟨?_,fun hdu => no_four hk h4 h (ha 4 (dvd_mul_of_dvd_left hdu _))⟩
  intro h2
  obtain ⟨x,hx,_⟩ := middle_even h
  have hr : 2 ∣ r.natAbs := Int.natCast_dvd.mp ⟨x,hx⟩
  exact Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2 hr)

/- Bound the number of reduced forms by an explicit divisor count. -/

lemma pair_bound {k : ℕ} (hf : Squarefree k) (hmod : k%3≠2) :
    let w := ((fundDisc k).natAbs / 3).sqrt
    classNumber k ≤ (((Icc 1 w) ×ˢ (Icc 1 w)).filter
      (fun p => p.1*p.2 ≤ w ∧ Nat.Coprime p.1 p.2 ∧ ¬ 3 ∣ p.2 ∧ ¬ 9 ∣ p.1 ∧
        (3 ∣ p.1 → 3 ∣ k) ∧ (k%4≠3 → ¬ 2 ∣ p.2 ∧ ¬ 4 ∣ p.1))).card := by
  classical
  intro w
  have hroot (a : ℤ) : ∃ r s : ℤ, ∀ b c : ℤ, b^2-4*a*c=fundDisc k → r^2-4*a*s=fundDisc k := by
    by_cases h : ∃ b c : ℤ, b^2-4*a*c=fundDisc k
    · obtain ⟨r,s,hrs⟩ := h
      exact ⟨r,s,fun _ _ _ => hrs⟩
    exact ⟨0,0,fun b c he => (h ⟨b,c,he⟩).elim⟩
  choose r s hrs using hroot
  let u := fun a b : ℤ => a.natAbs.gcd ((b-r a)/2).natAbs
  let v := fun a b : ℤ => a.natAbs / u a b
  unfold classNumber
  apply card_le_card_of_injOn (fun x : ℤ × ℤ × ℤ => (u x.1 x.2.1,v x.1 x.2.1))
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨hm,he,hb,hb',hc,_⟩ := mem_filter.mp ht
    have ha : 1 ≤ a := (mem_Icc.mp (mem_product.mp hm).1).1
    have h0 := hrs a b c he
    obtain ⟨hprod,hcop,hco,_⟩ := coordinates hf ha he h0
    have hp : u a b * v a b=a.natAbs := hprod
    have hpos : 0 < u a b * v a b := by rw [hp]; omega
    have hu := Nat.pos_of_mul_pos_right hpos
    have hv := Nat.pos_of_mul_pos_left hpos
    have hbound : u a b * v a b ≤ w := by
      rw [hp,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide)]
      have hd := (disc_size ha ⟨hb,hb'⟩ hc (he.trans (disc_sign k))).1
      have hd' : (a.natAbs:ℤ)*a.natAbs*3 ≤ (fundDisc k).natAbs := by
        rw [Int.natAbs_of_nonneg (by omega)]
        linarith
      exact_mod_cast hd'
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hu,(Nat.le_mul_of_pos_right _ hv).trans hbound⟩,
       mem_Icc.mpr ⟨hv,(Nat.le_mul_of_pos_left _ hu).trans hbound⟩⟩,
      hbound,hcop,exclusions hf hmod h0 hp hco⟩
  rintro ⟨a,b,c⟩ ht ⟨a',b',c'⟩ ht' hh
  obtain ⟨hm,he,hb,hb',_⟩ := mem_filter.mp ht
  obtain ⟨hm',he',hb0,hb1,_⟩ := mem_filter.mp ht'
  have ha : 1 ≤ a := (mem_Icc.mp (mem_product.mp hm).1).1
  have ha' : 1 ≤ a' := (mem_Icc.mp (mem_product.mp hm').1).1
  change (u a b,v a b) = (u a' b',v a' b') at hh
  have hp : u a b * v a b = a.natAbs := (coordinates hf ha he (hrs a b c he)).1
  have hp' : u a' b' * v a' b' = a'.natAbs := (coordinates hf ha' he' (hrs a' b' c' he')).1
  obtain ⟨hu,hv⟩ := Prod.mk.inj hh
  rw [hu,hv] at hp
  have heqa : a=a' := by omega
  subst a'
  obtain ⟨hprod,hco,_,h1,h2,h3⟩ := coordinates hf ha he (hrs a b c he)
  obtain ⟨_,_,_,h1',h2',h3'⟩ := coordinates hf ha he' (hrs a b' c' he')
  have hbb := identify ⟨hb,hb'⟩ ⟨hb0,hb1⟩ hprod hco h1
    (show ((u a b:ℕ):ℤ) ∣ (b'-r a)/2 by rw [hu]; exact h1') h2
    (show ((v a b:ℕ):ℤ) ∣ (b'-r a)/2+r a by rw [hv]; exact h2') h3 h3'
  subst b'
  have hcc : c=c' := mul_left_cancel₀ (show (4:ℤ)*a≠0 by omega)
    (by linarith)
  subst c'
  rfl

/- The first crossing of a given height exists, independently of attainment
of any particular class number. Its height is bounded by the divisor test. -/

lemma first_crossing (i : ℕ) (hi : 0 < i) :
    ∃ k : ℕ, 0 < k ∧ Squarefree k ∧ k%3≠2 ∧ i ≤ classNumber k / 2 ∧
      (((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3≠2)).sup
        (fun t => classNumber t/2)) < i := by
  let S := {k : ℕ | 0 < k ∧ Squarefree k ∧ k%3≠2 ∧ i ≤ classNumber k/2}
  obtain ⟨u,hp,hf,hm,hh⟩ := unbounded_classes (2*i)
  have hx : u ∈ S := ⟨hp,hf,by omega,by omega⟩
  obtain ⟨hk,hs,hr,hc⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hx⟩)
  refine ⟨sInf S,hk,hs,hr,hc,(Finset.sup_lt_iff hi).mpr ?_⟩
  intro t ht
  obtain ⟨ht',htp,hts,htr⟩ := mem_filter.mp ht
  apply Nat.lt_of_not_le
  exact fun h => (mem_range.mp ht').not_ge
    (Nat.sInf_le (show t ∈ S from ⟨htp,hts,htr,h⟩))

lemma covered_level {V : Finset ℕ} {b h i : ℕ} (hb : b < i) (hi : i ≤ h)
    (hc : h-b ≤ ((Ioc b h).filter (fun t => 2*t ∈ V)).card) :
    2*i ∈ V := by
  have hs : (Ioc b h).filter (fun t => 2*t ∈ V) = Ioc b h := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rwa [Nat.card_Ioc]
  have hx : i ∈ (Ioc b h).filter (fun t => 2*t ∈ V) := by
    rw [hs]
    exact mem_Ioc.mpr ⟨hb,hi⟩
  exact (mem_filter.mp hx).2

lemma exact_residue {n : ℕ} (hr :
    ∃ j : ℕ, 0 < j ∧ Squarefree j ∧ j%3=2 ∧ classNumber j = n ∧
      ∀ k < j, Squarefree k → k%3≠2 → classNumber k < n) : a n % 3=2 := by
  obtain ⟨j,hj,hf,hm,he,hless⟩ := hr
  let S := {k : ℕ | 0 < k ∧ Squarefree k ∧ classNumber k=n}
  have hu : j ∈ S := ⟨hj,hf,he⟩
  have ha : a n ∈ S := Nat.sInf_mem ⟨_,hu⟩
  have hb : a n ≤ j := Nat.sInf_le hu
  rcases hb.eq_or_lt with h|h
  · rwa [h]
  by_contra hn
  exact (hless _ h ha.2.1 hn).ne ha.2.2

/-- Every positive even level in the tail is attained in residue two
before the first crossing in the other two residues. -/
lemma tail_comparison (h₁ : H1) (h₂ : H2) {n : ℕ} (he : Even n) (hn : 636 < n) :
    ∃ j : ℕ, 0 < j ∧ Squarefree j ∧ j%3=2 ∧ classNumber j = n ∧
      ∀ k < j, Squarefree k → k%3≠2 → classNumber k < n := by
  rw [Nat.even_iff] at he
  obtain ⟨k,hk,hf,hr,hh,hm⟩ := first_crossing (n/2) (by omega)
  let b := max 318 (((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3≠2)).sup
    (fun t => classNumber t / 2))
  let V := ((range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3=2)).image classNumber
  have hb : b < n/2 := max_lt (by omega) hm
  have hx : b < classNumber k/2 := hb.trans_le hh
  have hcap := hx.trans_le (Nat.div_le_div_right (pair_bound hf hr))
  have hcov : classNumber k/2-b ≤ ((Ioc b (classNumber k/2)).filter
      (fun t => 2*t ∈ V)).card := by
    rcases Nat.even_or_odd k with h|h
    · exact h₁ k hk hf hr h hcap hx
    exact h₂ k hk hf hr h hcap hx
  have hy : 2*(n/2) ∈ V := covered_level hb hh hcov
  rw [show 2*(n/2)=n by omega] at hy
  obtain ⟨j,hj,heq⟩ := mem_image.mp hy
  obtain ⟨hj',hp,hs,hj2⟩ := mem_filter.mp hj
  have hjk := mem_range.mp hj'
  refine ⟨j,hp,hs,hj2,heq,?_⟩
  intro t ht hsf hbad
  have hl : t ∈ (range k).filter (fun t => 0 < t ∧ Squarefree t ∧ t%3≠2) :=
    mem_filter.mpr ⟨mem_range.mpr (ht.trans hjk),Nat.pos_of_ne_zero hsf.ne_zero,hsf,hbad⟩
  have hm' := (Finset.sup_lt_iff (show ⊥ < n/2 from (by change 0 < n/2; omega))).mp hm t hl
  change classNumber t/2 < n/2 at hm'
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081319.main := by
  intro h₁ h₂ n hn he
  apply exact_residue
  rcases le_or_gt n 636 with h|h
  · exact stripe_certified_636 hn he h
  exact tail_comparison h₁ h₂ he h

end OMA.R_oeis_a081319_R1
