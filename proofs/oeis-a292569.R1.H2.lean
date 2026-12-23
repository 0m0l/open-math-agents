import OMAReductions.R_oeis_a292569_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293543 (proofs/oeis-a292569.lean, @Cameron-Lyons)

/-!
# Ten-column partners for pandigital numbers

Credit to @Cameron-Lyons. The column calculation is inspired by @thehalvo's
notes on the problem desk. The pivot before the trailing nines also appears
in @CheeseKirby's reduction of A292569.R1.H2.

Write the input as ten low digits x and a prefix p. The output carry
from column i is c i. When the input carry has been included, the
difference between sum digit and partner digit is shift x c i minus ten.
Greedily mark the largest effective digits, with a tie rule ensuring
that the unmarked digits stay below the marked ones. This bounds the
width of the differences by ten. Their total recovers the missing
vertical offset and the prefix digit to be incremented.

Up to permutation, only 92,378 shapes and nine residues remain. Bound
the alphabet required of the output using the two possible input digits
at each column and the digit supplied by the prefix. Try assignments
of partner digits. If a witness fails only because of a leading zero,
any obstruction must put that very column first. A second witness can
exploit this restriction.

For 16,412 shapes with residue we still need to distinguish the carry
out of the last column and whether the prefix ends in nines. A final
branching step can change one carry, treating each possible successor
position. The empty prefix and the all-nines prefix have their own
boundary conditions.

The finite part is a bit-parallel proof. One bit position represents
one case. The hexadecimal naturals provide search hints and intermediate
masks. Each proposed assignment is checked by validate, independently
of how it was found. Compression is checked to preserve every live case.
All finite evaluations take place in the Lean kernel.
-/

namespace DigitPartners

open OMA.S_oeis_a292569

/-! ## Decimal columns -/

section

abbrev D := Fin 10
abbrev Row := D → ℕ
abbrev high : D := 9

def dec {n : ℕ} (a : Fin n → ℕ) := Nat.ofDigits 10 (List.ofFn a)

lemma dec_tail {n : ℕ} (a : Fin (n+1) → ℕ) :
    dec a = a 0 + 10 * dec (fun i : Fin n => a i.succ) := by
  simp only [dec, List.ofFn_succ, Nat.ofDigits_cons]

lemma takePlaces (n k : ℕ) :
    ∃ (x : Fin k → ℕ) (p : ℕ), (∀ i, x i < 10) ∧ n = dec x + 10^k*p ∧
      ∀ d ∈ Nat.digits 10 n, d ∈ Nat.digits 10 p ∨ ∃ i, x i = d := by
  induction k generalizing n with
  | zero =>
    exact ⟨Fin.elim0,n,fun i => Fin.elim0 i,by simp [dec],fun d h => .inl h⟩
  | succ k ih =>
    obtain ⟨x,p,hx,he,hm⟩ := ih (n / 10)
    refine ⟨Fin.cons (α := fun _ => ℕ) (n % 10) x, p, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Nat.mod_lt _ (by decide)
      | succ i => exact hx i
    · simp only [dec_tail, Fin.cons_zero, Fin.cons_succ, pow_succ]
      change n = n % 10 + 10 * dec x + (10 ^ k * 10) * p
      rw [Nat.mul_right_comm (10 ^ k) 10 p]
      omega
    · intro d hd
      have ne : n ≠ 0 := by rintro rfl; simp at hd
      rw [Nat.digits_eq_cons_digits_div (by decide) ne, List.mem_cons] at hd
      rcases hd with h | h
      · exact .inr ⟨0,h.symm⟩
      rcases hm d h with hp | ⟨i,hi⟩
      · exact .inl hp
      · exact .inr ⟨i.succ,hi⟩

lemma showPlaces (a : Row) (p : ℕ) (ha : ∀ i, a i < 10)
    (hn : p = 0 → a high ≠ 0) :
    Nat.digits 10 (dec a + 10^10 * p) = List.ofFn a ++ Nat.digits 10 p := by
  have h : Nat.ofDigits 10 (List.ofFn a ++ Nat.digits 10 p) = dec a + 10^10 * p := by
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, List.length_ofFn]
    rfl
  rw [← h]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    rcases List.mem_append.mp hd with hx | hp
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ha _
    exact Nat.digits_lt_base (by decide) hp
  · intro hne
    by_cases hp : p = 0
    · subst p
      simp only [Nat.digits_zero, List.append_nil, List.getLast_ofFn]
      exact hn rfl
    rw [List.getLast_append_of_right_ne_nil _ _ (mt Nat.digits_eq_nil_iff_eq_zero.mp hp)]
    exact Nat.getLast_digit_ne_zero _ hp

/-- Column relation, from the least significant end. -/
lemma totalCarry {n : ℕ} (x m y : Fin n → ℕ) (b : Fin (n+1) → ℕ)
    (h : ∀ i, x i + m i + b i.castSucc = y i + 10 * b i.succ) :
    dec x + dec m + b 0 = dec y + 10 ^ n * b (Fin.last n) := by
  induction n with
  | zero => simp [dec, Fin.last_zero]
  | succ n ih =>
    have tail := ih (fun i => x i.succ) (fun i => m i.succ) (fun i => y i.succ)
      (fun i => b i.succ) (fun i => h i.succ)
    have head := h 0
    simp only [Fin.castSucc_zero] at head
    simp only [Fin.succ_last] at tail
    change _ = _ + 10 ^ n * b (Fin.last (n+1)) at tail
    rw [dec_tail x, dec_tail m, dec_tail y, pow_succ, Nat.mul_right_comm (10^n)]
    omega

def enter (c : Row) (i : D) : ℕ :=
  if h : i.val = 0 then 0 else c ⟨i.val-1,by omega⟩

def shift (x c : Row) (i : D) := x i + enter c i + 10 - 10 * c i

def Valid (x : Row) := ∀ i, x i < 10
def Binary (c : Row) := ∀ i, c i ≤ 1
def Uses (x : Row) (d : D) := ∃ i, x i = d.val

def Joined (x : Row) (p : ℕ) : Prop :=
  ∃ c m y : Row, Binary c ∧ Valid m ∧ (∀ d, Uses m d) ∧ m high ≠ 0 ∧
    Valid y ∧ (∀ i, shift x c i + m i = y i + 10) ∧
    ∀ d : D, d.val ∉ Nat.digits 10 (p + c high) → Uses y d

def running (c : Row) : Fin 11 → ℕ := Fin.cons 0 c

lemma running_enter (c : Row) (i : D) : running c i.castSucc = enter c i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change c i.castSucc = _
    unfold enter
    rw [dif_neg (by simp)]
    rfl

lemma boundedDigit {m : Row} (hm : Valid m) :
    dec m < 10^10 := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
    (l := List.ofFn m) (by
      intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hm i)
  simpa only [dec, List.length_ofFn] using h

lemma finish {x : Row} {p : ℕ} (h : Joined x p) :
    ∃ m < 10^10, Pandigital m ∧ Pandigital (dec x + 10^10*p + m) := by
  obtain ⟨c,m,y,hc,hm,hmall,hm9,hy,hcol,hyall⟩ := h
  have hcol' (i : D) : x i + m i + running c i.castSucc =
      y i + 10 * running c i.succ := by
    rw [running_enter]
    change _ = y i + 10 * c i
    have hci := hc i
    have hi := hcol i
    unfold shift at hi
    omega
  have hsum := totalCarry x m y (running c) hcol'
  change dec x + dec m + 0 = dec y + 10^10 * c high at hsum
  have h9 : p + c high = 0 → y high ≠ 0 := by
    have h9 := hcol high
    unfold shift at h9
    omega
  refine ⟨dec m,boundedDigit hm,?_,?_⟩
  · intro d hd
    have em := showPlaces m 0 hm (fun _ => hm9)
    simp only [Nat.mul_zero, add_zero, Nat.digits_zero, List.append_nil] at em
    rw [em, List.mem_ofFn]
    exact hmall ⟨d,hd⟩
  · have he : dec x + 10^10 * p + dec m = dec y + 10^10 * (p+c high) := by
      rw [Nat.mul_add]
      omega
    intro d hd
    rw [he, showPlaces y _ hy h9, List.mem_append, List.mem_ofFn]
    by_cases hmem : d ∈ Nat.digits 10 (p + c high)
    · exact .inr hmem
    exact .inl (hyall ⟨d,hd⟩ hmem)

end

/-! ## Incrementing the higher digits -/

section

/-- The pivot before the final nines. A virtual zero is used when the run
exhausts the prefix. The normal and exceptional alternatives are disjoint
unless one can use a real zero as pivot. -/
structure Pivot (p e : ℕ) (t : Bool) : Prop where
  small : e < 9
  next : e+1 ∈ Nat.digits 10 (p+1)
  nine : t = true → 9 ∈ Nat.digits 10 p
  zero : t = true → 0 ∈ Nat.digits 10 (p+1)
  keep : ∀ d ∈ Nat.digits 10 p, d ≠ e → (t = true → d ≠ 9) →
    d ∈ Nat.digits 10 (p+1)
  cases : e ∈ Nat.digits 10 p ∨
    (e = 0 ∧ (∀ d ∈ Nat.digits 10 p, d = 9) ∧ (t = true ∨ p = 0))

lemma pivot_exists (p : ℕ) : ∃ (e : ℕ) (t : Bool), Pivot p e t := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0,false,by constructor <;> decide⟩
    let b := p / 10
    have eq : Nat.digits 10 p = p%10 :: Nat.digits 10 b :=
      Nat.digits_eq_cons_digits_div (by decide) hp
    by_cases h9 : p % 10 = 9
    · obtain ⟨e,t,h⟩ := ih b (by unfold b; omega)
      have es : Nat.digits 10 (p+1) = 0 :: Nat.digits 10 (b+1) := by
        rw [show p+1 = 0 + 10*(b+1) by dsimp [b]; omega]
        exact Nat.digits_add 10 (by decide) _ _ (by decide) (.inr (by omega))
      refine ⟨e,true,h.small,?_,?_,?_,?_,?_⟩
      · rw [es]
        exact List.mem_cons_of_mem _ h.next
      · simp [eq,h9]
      · intro _
        rw [es]
        exact List.mem_cons_self
      · intro d hd he hne
        rw [eq,h9,List.mem_cons] at hd
        rw [es]
        exact List.mem_cons_of_mem _ (h.keep d (hd.resolve_left (hne rfl)) he (fun _ => hne rfl))
      · rw [eq,h9,List.mem_cons]
        rcases h.cases with he | ⟨he,hb,_⟩
        · exact .inl (.inr he)
        exact .inr ⟨he,fun d hd => (List.mem_cons.mp hd).elim id (hb d),.inl rfl⟩
    · have es : Nat.digits 10 (p+1) = (p % 10 + 1) :: Nat.digits 10 b := by
        rw [show p+1 = (p % 10 + 1) + 10*b by dsimp [b]; omega]
        exact Nat.digits_add 10 (by decide) _ _ (by omega) (.inl (by omega))
      refine ⟨p % 10,false,by omega,?_,by simp,by simp,?_,?_⟩
      · rw [es]
        exact List.mem_cons_self
      · intro d hd he _
        rw [eq,List.mem_cons] at hd
        rw [es]
        exact List.mem_cons_of_mem _ (hd.resolve_left he)
      · exact .inl (eq.symm ▸ List.mem_cons_self)

lemma allSum {x : Row} (hx : Valid x) (h : ∀ d, Uses x d) : ∑ i, x i = 45 := by
  let f : D → D := fun i => ⟨x i,hx i⟩
  have onto : Function.Surjective f := by
    intro d
    obtain ⟨i,hi⟩ := h d
    exact ⟨i,Fin.ext hi⟩
  exact ((Equiv.ofBijective f onto.bijective_of_finite).sum_comp Fin.val).trans
    (by decide +kernel)

end

/-! ## Balancing the carries -/

section

open Finset

lemma enter_le {c : Row} (hc : Binary c) (i : D) : enter c i ≤ 1 := by
  unfold enter
  split
  · decide
  exact hc _

lemma enter_same {c b : Row} {i : D} (he : ∀ j, j ≠ i → b j = c j)
    (j : D) (hj : j.val ≠ i.val + 1) : enter b j = enter c j := by
  unfold enter
  split
  · rfl
  apply he
  intro h
  have h' := congrArg Fin.val h
  simp only at h'
  omega

lemma enter_succ {i j : D} (c : Row) (hj : j.val = i.val + 1) :
    enter c j = c i := by
  unfold enter
  rw [dif_neg (by omega)]
  congr 1
  apply Fin.ext
  simp only
  omega

def Separated (x c : Row) := ∀ i j, c i = 0 → c j = 1 →
  x i + enter c i ≤ x j + enter c j

/-- Insert the largest unmarked effective digit, breaking ties towards the more
significant end. The only possible increase is at its successor, which could
not have been an unmarked maximizer. -/
lemma select (x : Row) {k : ℕ} (hk : k ≤ 10) :
    ∃ c : Row, Binary c ∧ (∑ i, c i) = k ∧ Separated x c := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp,fun _ _ _ h => by contradiction⟩
  | succ k ih =>
    obtain ⟨c,hc,hs,ho⟩ := ih (by omega)
    let s := univ.filter (fun i => c i = 0)
    have mem (i) : i ∈ s ↔ c i = 0 := by simp [s]
    have ne : s.Nonempty := by
      by_contra he
      have ha : c = fun _ => 1 := by
        funext i
        have hn : c i ≠ 0 := fun hi => he ⟨i,(mem i).mpr hi⟩
        have := hc i
        omega
      simp [ha,D] at hs
      omega
    obtain ⟨i,hi,hmax⟩ := exists_max_image s
      (fun i => 10 * (x i + enter c i) + i.val) ne
    have zi := (mem _).mp hi
    let b : Row := fun j => c j + if i = j then 1 else 0
    have bi : b i = 1 := by simp [b,zi]
    have same (j) (h : j ≠ i) : b j = c j := by simp [b,Ne.symm h]
    have ins (j : D) (h : j.val ≠ i.val+1) := enter_same same j h
    have lower (j : D) : enter c j ≤ enter b j := by
      by_cases h : j.val = i.val+1
      · rw [enter_succ _ h,enter_succ _ h,zi,bi]
        decide
      rw [ins _ h]
    refine ⟨b,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · rw [h,bi]
      rw [same _ h]
      exact hc j
    · simp [b,sum_add_distrib,hs]
    · intro j l hj hl
      have j0 : c j = 0 := by rw [← same j (by rintro rfl; omega)]; exact hj
      have h1 : x j + enter b j ≤ x i + enter c i := by
        have hm := hmax j ((mem _).mpr j0)
        by_cases h : j.val = i.val+1
        · rw [enter_succ _ h,bi]
          omega
        rw [ins _ h]
        omega
      refine h1.trans ?_
      by_cases h : l = i
      · subst l
        exact Nat.add_le_add_left (lower _) _
      rw [same _ h] at hl
      exact (ho i l zi hl).trans (Nat.add_le_add_left (lower _) _)

lemma tot_enter (c : Row) : (∑ i, enter c i) + c high = ∑ i, c i := by
  have h := (Fin.sum_univ_castSucc (running c)).symm.trans
    (Fin.sum_univ_succ (running c))
  simp only [running_enter] at h
  change _ + c high = 0 + ∑ i, c i at h
  rwa [zero_add] at h

lemma shift_sum {x c : Row} (hc : Binary c) :
    (∑ i, shift x c i) + c high + 9 * (∑ i, c i) = (∑ i, x i) + 100 := by
  have hs : (∑ i, (shift x c i + 10 * c i)) =
      ∑ i, (x i + enter c i + 10) := by
    apply sum_congr rfl
    intro i _
    have := hc i
    unfold shift
    omega
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,D,
    smul_eq_mul] at hs
  have := tot_enter c
  change (∑ i, shift x c i) + 10 * (∑ i, c i) =
    (∑ i, x i) + (∑ i, enter c i) + 10*10 at hs
  omega

lemma extremes {x c : Row} (hx : Valid x) (hc : Binary c) (ho : Separated x c)
    {e : ℕ} (he : e < 9) (hs : (∑ i, c i) = ((∑ i, x i) + e) / 9) (i : D) :
    1 ≤ shift x c i ∧ shift x c i ≤ 19 := by
  have xi := hx i
  have ci := hc i
  have ei := enter_le hc i
  unfold shift
  constructor
  · by_contra hl
    have ci' : c i = 1 := by omega
    have hle : ∑ j, (x j + if i = j then 9 else 0) ≤ ∑ j, 9*c j := by
      apply sum_le_sum
      intro j _
      split
      · next h => subst j; omega
      have := hx j
      by_cases h : c j = 0
      · have := ho j i h ci'
        omega
      omega
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum] at hle
    omega
  · by_contra hl
    have ci' : c i = 0 := by omega
    have hle : ∑ j, (9*c j + if i = j then 9 else 0) ≤ ∑ j, x j := by
      apply sum_le_sum
      intro j _
      split
      · next h => subst j; omega
      have := hc j
      by_cases h : c j = 1
      · have := ho i j ci' h
        have := enter_le hc j
        omega
      omega
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum] at hle
    omega

lemma width {x c : Row} (hx : Valid x) (hc : Binary c) (ho : Separated x c)
    (i j : D) : shift x c i ≤ shift x c j + 10 := by
  have := hx i
  have := enter_le hc i
  have := hc i
  have := hc j
  have := ho i j
  unfold shift
  omega

end

/-! ## Normal form -/

section

open Finset

/-- A fixed decimal input that would have no partner. -/
structure Obstruction (x : Row) (p : ℕ) : Prop where
  valid : Valid x
  all : ∀ d : D, d.val ∉ Nat.digits 10 p → Uses x d
  bad : ¬ Joined x p

structure Normal (a : Row) (h : ℕ) : Prop where
  zero : a 0 = 0
  sorted : Monotone a
  small : ∀ i, a i ≤ 10
  rem : h < 9

def offset (s h : ℕ) := (s + 9 - h) / 10
def target (s h : ℕ) := h + 10 * offset s h - s

/-- After sorting, the total of the shifted columns and the residue h
recover both the vertical offset and the pivot plus final carry. -/
def Seed (a : Row) (h : ℕ) : Prop :=
  Normal a h ∧ ∃ (x c : Row) (p e : ℕ) (t : Bool) (π : Equiv.Perm D),
    Obstruction x p ∧ Binary c ∧ Pivot p e t ∧
    target (∑ i, a i) h = e + c high ∧ (p = 0 → h = 0) ∧
    ∀ i, shift x c (π i) = a i + 10 - offset (∑ j, a j) h

lemma normalize {x : Row} {p : ℕ} (bad : Obstruction x p) :
    ∃ (a : Row) (h : ℕ), Seed a h := by
  obtain ⟨e,t,hp⟩ := pivot_exists p
  have he := hp.small
  let h := ((∑ i, x i) + e) % 9
  have hh : h < 9 := Nat.mod_lt _ (by decide)
  have hx := bad.valid
  have hs : ∑ i, x i ≤ 90 := by
    have : ∑ i, x i ≤ ∑ _ : D, (9:ℕ) := sum_le_sum (fun i _ => Nat.le_of_lt_succ (hx i))
    simpa [D] using this
  obtain ⟨c,hc,hk,ho⟩ := select x (k := ((∑ i, x i) + e) / 9) (by omega)
  let π := Tuple.sort (shift x c)
  let r := shift x c (π 0)
  let a : Row := fun i => shift x c (π i) - r
  have hm : Monotone (fun i => shift x c (π i)) := Tuple.monotone_sort (shift x c)
  have bot (i : D) : r ≤ shift x c (π i) := hm (Fin.zero_le i)
  have heq (i : D) : a i + r = shift x c (π i) := Nat.sub_add_cancel (bot i)
  have su : (∑ i, a i) + 10*r = ∑ i, shift x c i := by
    have b := (sum_congr (s₁ := univ) rfl (fun i _ => heq i)).trans
      (Equiv.sum_comp π (shift x c))
    simpa [sum_add_distrib, D] using b
  have hr : 1 ≤ r := (extremes hx hc ho he hk _).1
  have cf := hc high
  have sc := shift_sum (x := x) hc
  have ofst : offset (∑ i, a i) h + r = 10 := by unfold offset h; omega
  refine ⟨a,h,⟨?_,?_,?_,hh⟩,x,c,p,e,t,π,bad,hc,hp,?_,?_,?_⟩
  · exact Nat.sub_self _
  · intro i j hij
    exact Nat.sub_le_sub_right (hm hij) _
  · intro i
    exact Nat.sub_le_iff_le_add.mpr ((width hx hc ho _ _).trans_eq (Nat.add_comm _ _))
  · unfold target
    dsimp only [h] at *
    omega
  · intro p0
    subst p
    have ez : e = 0 := hp.cases.elim (fun h => by simp at h) And.left
    have ax := allSum hx (fun d => bad.all d (by simp))
    simp [h,ax,ez]
  · intro i
    have := heq i
    omega

end

/-! ## Bit sets and proposed assignments -/

section

abbrev V := ℕ → ℕ
abbrev Mat := ℕ → V

def minus (a b : ℕ) := a ^^^ (a &&& b)

def joinBits (f : V) : ℕ → ℕ
  | 0 => 0
  | i+1 => joinBits f i ||| f i

def anyD (f : V) := joinBits f 10

def bit (a i : ℕ) : Prop := a.testBit i = true

def spanMask (n : ℕ) := (1 <<< n) - 1

def mergeOut (z m : V) (e : ℕ) : ℕ := anyD fun d => m d &&& z (10+e-d)

def clash (v : V) : ℕ := anyD fun d => v d &&& joinBits v d

def appears (m : Mat) (d : ℕ) := anyD fun i => m i d

/-- A proposed assignment in each bit position. Check uniqueness within
each row, coverage of the input alphabet, defined sums and the required
output digits. -/
def validate (full : ℕ) (z : Mat) (ban need : V) (m : Mat) : ℕ :=
  let y := fun i => mergeOut (z i) (m i)
  minus full (anyD fun i => clash (m i) ||| (ban i &&& m i 0) |||
    minus full (appears m i) ||| minus full (anyD (y i)) |||
    minus (need i) (appears y i))

@[simp] lemma bit_zero (r : ℕ) : ¬ bit 0 r := by simp [bit]

@[simp] lemma bit_and (a b r : ℕ) : bit (a &&& b) r ↔ bit a r ∧ bit b r := by
  simp [bit,Nat.testBit_and]

@[simp] lemma bit_or (a b r : ℕ) : bit (a ||| b) r ↔ bit a r ∨ bit b r := by
  simp [bit,Nat.testBit_or]

@[simp] lemma bit_minus (a b r : ℕ) : bit (minus a b) r ↔ bit a r ∧ ¬ bit b r := by
  simp only [minus,bit,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit r <;> cases b.testBit r <;> decide

@[simp] lemma bit_mask (n r : ℕ) : bit (spanMask n) r ↔ r < n := by
  simp [bit,spanMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

@[simp] lemma bit_left (a n r : ℕ) : bit (a <<< n) r ↔ n ≤ r ∧ bit a (r-n) := by
  simp [bit,Nat.testBit_shiftLeft]

@[simp] lemma bit_right (a n r : ℕ) : bit (a >>> n) r ↔ bit a (n+r) := by
  simp [bit,Nat.testBit_shiftRight]

lemma bit_join (f : V) (n r : ℕ) :
    bit (joinBits f n) r ↔ ∃ i, i < n ∧ bit (f i) r := by
  induction n with
  | zero => simp [joinBits]
  | succ n ih =>
    rw [joinBits,bit_or,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      exact ⟨n,by omega,h⟩
    rintro ⟨i,hi,h⟩
    by_cases e : i = n
    · exact .inr (e ▸ h)
    exact .inl ⟨i,by omega,h⟩

lemma bit_any (f : V) (r : ℕ) :
    bit (anyD f) r ↔ ∃ i : D, bit (f i.val) r := by
  rw [anyD,bit_join]
  exact ⟨fun ⟨i,h,k⟩ => ⟨⟨i,h⟩,k⟩,fun ⟨i,k⟩ => ⟨i.val,i.isLt,k⟩⟩

/-- The permutation sends each abstract column to a decimal position. -/
def Fits (z : Mat) (r : ℕ) (x c : Row) (π : Equiv.Perm D) :=
  ∀ i : D, ∀ b ≤ 20, bit (z i.val b) r ↔ shift x c (π i) = b

lemma bit_sum {r : ℕ} {x c : Row} {π : Equiv.Perm D} {z : Mat}
    (hz : Fits z r x c π) (m : Mat) (i e : D) :
    bit (mergeOut (z i.val) (m i.val) e.val) r ↔
    ∃ d : D, bit (m i.val d.val) r ∧ shift x c (π i) + d.val = e.val + 10 := by
  rw [mergeOut,bit_any]
  apply exists_congr
  intro d
  rw [bit_and,hz i _ (by omega)]
  exact and_congr_right fun _ => by omega

lemma row_unique {r : ℕ} {v : V} (hn : ¬ bit (clash v) r)
    {a b : D} (ha : bit (v a.val) r) (hb : bit (v b.val) r) : a = b := by
  rcases lt_trichotomy a.val b.val with h|h|h
  · exact False.elim (hn ((bit_any _ _).mpr ⟨b,(bit_and _ _ _).mpr
      ⟨hb,(bit_join _ _ _).mpr ⟨a.val,h,ha⟩⟩⟩))
  · exact Fin.ext h
  exact False.elim (hn ((bit_any _ _).mpr ⟨a,(bit_and _ _ _).mpr
      ⟨ha,(bit_join _ _ _).mpr ⟨b.val,h,hb⟩⟩⟩))

end

/-! ## Soundness of one assignment -/

section

def Protect (ban : V) (r : ℕ) (x c : Row) (π : Equiv.Perm D) :=
  ∀ i : D, π i = high → bit (ban i.val) r ∨
    ∃ j, j ≠ i ∧ shift x c (π j) = shift x c (π i)

def Require (need : V) (r : ℕ) (p : ℕ) (c : Row) :=
  ∀ d : D, d.val ∉ Nat.digits 10 (p + c high) → bit (need d.val) r

lemma relabel {x c : Row} {π : Equiv.Perm D} {m : D → D}
    {ban : V} {r : ℕ} (hb : Protect ban r x c π)
    (hs : Function.Surjective m) (avoid : ∀ i : D, bit (ban i.val) r → m i ≠ 0) :
    ∃ σ : Equiv.Perm D, m (σ.symm high) ≠ 0 ∧
      ∀ i, shift x c (σ i) = shift x c (π i) := by
  let i := π.symm high
  by_cases hi : m i = 0
  · obtain ⟨j,hj,he⟩ := (hb i (π.apply_symm_apply _)).resolve_left (fun h => avoid _ h hi)
    let σ := (Equiv.swap i j).trans π
    have sj : σ.symm high = j := by
      rw [Equiv.symm_apply_eq]
      simp only [σ,Equiv.trans_apply,Equiv.swap_apply_right,i,Equiv.apply_symm_apply]
    refine ⟨σ,?_,?_⟩
    · rw [sj,← hi]
      exact fun e => hj (hs.bijective_of_finite.1 e)
    intro k
    dsimp [σ]
    by_cases h : k = i
    · rw [h,Equiv.swap_apply_left]
      exact he
    by_cases h' : k = j
    · rw [h',Equiv.swap_apply_right]
      exact he.symm
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact ⟨π,hi,fun _ => rfl⟩

lemma validate_sound {full r p : ℕ} {z m : Mat} {ban need : V}
    {x c : Row} {π : Equiv.Perm D} (hc : Binary c)
    (hz : Fits z r x c π) (hb : Protect ban r x c π) (hn : Require need r p c)
    (h : bit (validate full z ban need m) r) : Joined x p := by
  let y : Mat := fun i => mergeOut (z i) (m i)
  rw [validate,bit_minus] at h
  have per (i : D) :
      (¬ bit (clash (m i.val)) r) ∧
      (bit (ban i.val) r → ¬ bit (m i.val 0) r) ∧
      (∃ j : D, bit (m j.val i.val) r) ∧
      (∃ e : D, bit (y i.val e.val) r) ∧
      (bit (need i.val) r → ∃ j : D, bit (y j.val i.val) r) := by
    have hi := not_exists.mp (mt (bit_any _ _).mpr h.2) i
    simp only [bit_or,bit_minus,bit_and,not_or,not_and,not_not,appears,bit_any] at hi
    exact ⟨hi.1.1.1.1,hi.1.1.1.2,hi.1.1.2 h.1,hi.1.2 h.1,hi.2⟩
  choose b hy using fun i => (per i).2.2.2.1
  choose a ha he using fun i => (bit_sum hz m i (b i)).mp (hy i)
  have eq {i d : D} (h : bit (m i.val d.val) r) : d = a i :=
    row_unique (per i).1 h (ha i)
  have onto : Function.Surjective a := by
    intro d
    obtain ⟨i,hi⟩ := (per d).2.2.1
    exact ⟨i,(eq hi).symm⟩
  have avoid (i : D) (h : bit (ban i.val) r) : a i ≠ 0 := by
    intro e
    have := ha i
    rw [e] at this
    exact (per i).2.1 h this
  obtain ⟨σ,hs,hσ⟩ := relabel hb onto avoid
  refine ⟨c,fun i => (a (σ.symm i)).val,fun i => (b (σ.symm i)).val,hc,
    fun _ => (a _).isLt,?_,?_,fun _ => (b _).isLt,?_,?_⟩
  · intro d
    obtain ⟨i,hi⟩ := onto d
    exact ⟨σ i,by simp only [σ.symm_apply_apply,hi]⟩
  · exact fun h => hs (Fin.ext h)
  · intro j
    have hj := he (σ.symm j)
    rw [← hσ (σ.symm j),σ.apply_symm_apply] at hj
    exact hj
  intro d hd
  obtain ⟨i,hi⟩ := (per d).2.2.2.2 (hn d hd)
  obtain ⟨l,hl,hl'⟩ := (bit_sum hz m i d).mp hi
  rw [eq hl] at hl'
  have hi' := he i
  exact ⟨σ i,by simp only [σ.symm_apply_apply]; omega⟩

end

/-! ## Compacting unresolved cases -/

section

/-- A step in stable compression. The two elementary tests rule out a
lost bit at the bottom and a collision at the destination. -/
def slide (d m a : ℕ) := minus a m ||| ((a &&& m) >>> d)

def legal (d m u : ℕ) := (m &&& spanMask d) ||| (minus u m &&& (m >>> d))

lemma slide_preserve {d m u r : ℕ} (hm : legal d m u = 0) (h : bit u r) :
    ∃ j, bit (slide d m u) j ∧
      ∀ a, (∀ k, bit a k → bit u k) → (bit (slide d m a) j ↔ bit a r) := by
  have clean (k : ℕ) : ¬ bit (legal d m u) k := by rw [hm]; simp
  simp only [legal,bit_or,bit_and,bit_mask,bit_minus,bit_right] at clean
  by_cases hr : bit m r
  · have hd : d ≤ r := le_of_not_gt (fun e => clean r (.inl ⟨hr,e⟩))
    have e : d + (r-d) = r := by omega
    refine ⟨r-d,?_,?_⟩
    · simp only [slide,bit_or,bit_minus,bit_right,bit_and,e]
      exact .inr ⟨h,hr⟩
    intro a hu
    simp only [slide,bit_or,bit_minus,bit_right,bit_and,e]
    exact ⟨fun f => f.elim (fun g => False.elim
      (clean (r-d) (.inr ⟨⟨hu _ g.1,g.2⟩,e.symm ▸ hr⟩))) And.left,
      fun ha => .inr ⟨ha,hr⟩⟩
  refine ⟨r,?_,?_⟩
  · simp only [slide,bit_or,bit_minus,bit_right,bit_and]
    exact .inl ⟨h,hr⟩
  intro a _
  simp only [slide,bit_or,bit_minus,bit_right,bit_and]
  exact ⟨fun f => f.elim And.left
    (fun g => False.elim (clean r (.inr ⟨⟨h,hr⟩,g.2⟩))),fun ha => .inl ⟨ha,hr⟩⟩

lemma slide_mono {d m u a : ℕ} (ha : ∀ k, bit a k → bit u k) :
    ∀ k, bit (slide d m a) k → bit (slide d m u) k := by
  intro k
  simp only [slide,bit_or,bit_and,bit_minus,bit_right]
  exact fun h => h.imp (And.imp_left (ha _)) (And.imp_left (ha _))

/-- The planner only suggests which bits to move. Each selected move is
checked independently. The same list also lets us expand compressed advice. -/
structure Move where
  delta : ℕ
  mask : ℕ

def parity (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => let y := parity x i; y ^^^ (y <<< (1 <<< i))

def moves (width depth : ℕ) : ℕ → ℕ → ℕ → ℕ → List Move
  | 0,_,_,_ => []
  | n+1,d,u,g =>
    let p := parity g depth &&& spanMask width
    let m := p &&& u
    if legal d m u = 0 then
      ⟨d,m⟩ :: moves width depth n (d+d) (slide d m u) (minus g p)
    else []

def schedule (n u : ℕ) : List Move :=
  let d := Nat.log2 n + 1
  moves n d d 1 u ((minus (spanMask n) u <<< 1) &&& spanMask n)

def forward : List Move → V
  | [] => id
  | a :: l => fun x => forward l (slide a.delta a.mask x)

def backward : List Move → V
  | [] => id
  | a :: l => fun x =>
    let y := backward l x
    minus y (a.mask >>> a.delta) ||| ((y <<< a.delta) &&& a.mask)

def compress (n u x : ℕ) := forward (schedule n u) (x &&& u)

lemma moves_preserve (w f n d u g : ℕ) {r : ℕ} (hr : bit u r) :
    let t := forward (moves w f n d u g)
    ∃ j, bit (t u) j ∧ ∀ a, (∀ k, bit a k → bit u k) → (bit (t a) j ↔ bit a r) := by
  induction n generalizing d u g r with
  | zero => exact ⟨r,hr,fun _ _ => Iff.rfl⟩
  | succ n ih =>
    dsimp only
    rw [moves]
    split
    · next h =>
        obtain ⟨k,hk,he⟩ := slide_preserve h hr
        obtain ⟨j,hj,hj'⟩ := ih (d+d) _ (minus g (parity g f &&& spanMask w)) hk
        exact ⟨j,hj,fun a ha => (hj' _ (slide_mono ha)).trans (he a ha)⟩
    exact ⟨r,hr,fun _ _ => Iff.rfl⟩

lemma compact {r u : ℕ} (n : ℕ) (hr : bit u r) :
    ∃ j, ∀ a, bit (compress n u a) j ↔ bit a r := by
  unfold compress schedule
  obtain ⟨j,_,h⟩ := moves_preserve n (Nat.log2 n+1) (Nat.log2 n+1) 1 u
    ((minus (spanMask n) u <<< 1) &&& spanMask n) hr
  refine ⟨j,fun a => (h _ (fun k hk => ((bit_and _ _ _).mp hk).2)).trans ?_⟩
  exact (bit_and _ _ _).trans (and_iff_left hr)

end

/-! ## Parallel trials -/

section

/-- Run 2^b trials in parallel. Each trial sees a copy of the original
columns, but it can propose an entirely different permutation. -/
def widthAt (w : ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 => let k := widthAt w i; k+k

def tile (w : ℕ) : ℕ → V
  | 0 => fun x => x &&& spanMask w
  | i+1 => fun x =>
    let k := widthAt w i
    let v := tile w i x &&& spanMask k
    v ||| (v <<< k)

def collect (w : ℕ) : ℕ → V
  | 0 => fun x => x &&& spanMask w
  | i+1 => fun x => collect w i (x ||| (x >>> widthAt w i))

lemma collect_witness (w b : ℕ) {x r : ℕ} (h : bit (collect w b x) r) :
    ∃ j, j < widthAt w b ∧ bit x j ∧ ∀ a, bit (tile w b a) j ↔ bit a r := by
  induction b generalizing x with
  | zero =>
    simp only [collect,bit_and,bit_mask] at h
    exact ⟨r,h.2,h.1,fun a => by simp [tile,h.2]⟩
  | succ b ih =>
    rw [collect] at h
    obtain ⟨j,hj,hx,ha⟩ := ih h
    rw [bit_or,bit_right] at hx
    rw [widthAt]
    rcases hx with h1|h2
    · refine ⟨j,by omega,h1,fun a => ?_⟩
      simp only [tile,bit_or,bit_left,bit_and,bit_mask,hj,ha,not_le.mpr hj]
      simp
    refine ⟨widthAt w b + j,by omega,h2,fun a => ?_⟩
    rw [tile,bit_or,bit_left,bit_and,bit_mask,bit_and,bit_mask]
    rw [Nat.add_sub_cancel_left,ha]
    simp [hj]

/-- Witness decoder. Each bit position carries a separate greedy search.
The advice lists skipped options as runs of ones separated by zeroes. -/
structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Four.diff (x y : Four) : Four :=
  let u := minus y.a x.a
  let v := (y.b &&& u) ||| minus (y.b ||| u) x.b
  let w := (y.c &&& v) ||| minus (y.c ||| v) x.c
  ⟨x.a ^^^ y.a,x.b ^^^ y.b ^^^ u,x.c ^^^ y.c ^^^ v,x.d ^^^ y.d ^^^ w⟩

def pointer (allBits : ℕ) (hint : V) : ℕ → V
  | 0 => fun j => if j = 0 then allBits else 0
  | b+1 => fun j => (pointer allBits hint b j &&& hint b) |||
      (match j with
      | 0 => 0
      | i+1 => minus (pointer allBits hint b i) (hint b))

def stopAt (allBits n : ℕ) (hint : V) (i : ℕ) : Four :=
  let part := fun j => joinBits (fun b => if (b+16-i).testBit j then
    minus (pointer allBits hint b i) (hint b) else 0) (n+10)
  ⟨part 0,part 1,part 2,part 3⟩

def skip (allBits n : ℕ) (hint : V) (i : ℕ) : Four :=
  match i with
  | 0 => stopAt allBits n hint 0
  | j+1 => (stopAt allBits n hint (j+1)).diff (stopAt allBits n hint j)

structure Choice where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  done : ℕ
  here : ℕ

def Choice.step (x : Choice) (w : ℕ) : Choice :=
  let u := minus w x.a
  let v := minus u x.b
  let l := minus v x.c
  let h := minus (minus l x.d) x.done
  ⟨x.a ^^^ w,x.b ^^^ u,x.c ^^^ v,x.d ^^^ l,x.done ||| h,h⟩

def scanOpt (r : Four) (options : V) : ℕ → Choice
  | 0 => ⟨r.a,r.b,r.c,r.d,0,0⟩
  | k+1 => (scanOpt r options k).step (options k)

structure Greedy where
  left : V
  want : V
  more : V
  pick : V

def guess (s : Greedy) (z : V) (forbid : ℕ) (r : Four) : Greedy :=
  let mask := fun d => if d = 0 then minus (s.left d) forbid else s.left d
  let best := fun d => mask d &&& anyD (fun e => z (10+e-d) &&& s.want e)
  let rest := fun d => minus (mask d &&& anyD (fun e => z (10+e-d))) (best d)
  let run := scanOpt r (fun k => if k < 10 then best k else rest (k-10))
  let m := fun d => (run (d+1)).here ||| (run (d+11)).here
  let y := mergeOut z m
  ⟨fun d => minus (s.left d) (m d), fun d => minus (s.want d) (minus (y d) (s.more d)),
    fun d => minus (s.more d) (y d),m⟩

def build (full n : ℕ) (z : Mat) (ban want more hint : V) : ℕ → Greedy
  | 0 => ⟨fun _ => full,want,more,fun _ => 0⟩
  | i+1 => guess (build full n z ban want more hint i) (z i) (ban i) (skip full n hint i)

def choices (full n : ℕ) (z : Mat) (ban want more hint : V) : Mat :=
  fun i => (build full n z ban want more hint (i+1)).pick

def linePart (n a i : ℕ) := (a >>> (n*i)) &&& spanMask n

def zig (i : ℕ) := if i%2 = 0 then i/2 else 9-i/2
def zag (i : ℕ) := if i<5 then 2*i else 19-2*i

/-- The table checked by validate can be obtained from any search.
For efficiency we take columns alternately from the two ends. -/
def trial (n b : ℕ) (z : Mat) (ban need want more hint : V) : ℕ :=
  let w := widthAt n b
  let full := spanMask w
  let Z := fun i e => tile n b (z i e)
  let B := fun i => tile n b (ban i)
  let N := fun i => tile n b (need i)
  let m := choices full 26 (fun i => Z (zig i)) (fun i => B (zig i))
    (fun d => tile n b (want d)) (fun d => tile n b (more d)) hint
  collect n b (validate full Z B N (fun i => m (zag i)))

lemma trial_sound {n b r p : ℕ} {z : Mat} {ban need want more hint : V}
    {x c : Row} {π : Equiv.Perm D} (hc : Binary c)
    (hz : Fits z r x c π) (hb : Protect ban r x c π) (hn : Require need r p c)
    (h : bit (trial n b z ban need want more hint) r) : Joined x p := by
  unfold trial at h
  obtain ⟨j,_,hj,he⟩ := collect_witness n b h
  refine validate_sound (π := π) hc ?_ ?_ ?_ hj
  · exact fun i d hd => (he _).trans (hz i d hd)
  · exact fun i hi => (hb i hi).imp_left (he _).mpr
  exact fun d h => (he _).mpr (hn d h)

end

/-! ## Compressed hints -/

section

/-- Locate the highest occupied bit by bisection. -/
def sizeSearch : ℕ → ℕ → ℕ
  | 0,x => if x = 0 then 0 else 1
  | i+1,x =>
    let k := 1 <<< i
    let y := x >>> k
    if y = 0 then sizeSearch i x else k + sizeSearch i y

def used (n x : ℕ) := sizeSearch (Nat.log2 n + 1) x

/-- A zero code extends a field to the next size. Unpack only these
fields at each step, restoring their positions by reversing the schedule. -/
def unpack : List ℕ → ℕ → ℕ → ℕ → V × ℕ
  | [],_,_,data => (fun _ => 0,data)
  | b::bs,n,u,data =>
    if u = 0 then (fun _ => 0,data) else
    let p := schedule n u
    let w := used n (forward p u)
    let v := linePart w data
    let todo := minus (spanMask w) (joinBits v b)
    let tail := unpack bs w todo (data >>> (b*w))
    (fun i => backward p ((if i < b then v i else 0) ||| tail.1 i),tail.2)

def sizes (b : ℕ) : List ℕ := if b < 4 then [3,6,9,13,23] else [2,5,8,12,22]

/-- The low b bits are free trial indices, one for each of the 2^b
copies of the board. The remaining bits are supplied by the advice. -/
def lowTrial (n b i : ℕ) :=
  let k := widthAt n i
  tile (k+k) (b-i-1) (spanMask k <<< k)

def advice (n b data : ℕ) : V × ℕ :=
  let ans := unpack (sizes b) n (data &&& spanMask n) (data >>> n)
  (fun i => if i < b then lowTrial n b i else
    if i < 26 then tile n b (ans.1 (i-b)) else 0, ans.2)

def solve (n b : ℕ) (z : Mat) (ban need want more : V) (data : ℕ) : ℕ × ℕ :=
  let a := advice n b data
  (trial n b z ban need want more a.1, a.2)

end

/-! ## Enumerating sorted words -/

section

/-- A row of this table is a sorted word beginning with zero. The n-th
bit of each column is an equality test for the entry or for the row sum. -/
structure Words where
  size : ℕ
  cols : Mat
  total : V

def unitAt (d : ℕ) (u : ℕ) : V := fun x => if x = d then u else 0

def single : Words := ⟨1,fun _ => unitAt 0 1,unitAt 0 1⟩

def atNat (f : V) : V
  | 0 => f 0
  | n+1 => f (n+1)

lemma atNat_eq (f : V) (i : ℕ) : atNat f i = f i := by cases i <;> rfl

def snocWord (i e : ℕ) (a : Words) : Words :=
  ⟨a.size,fun j => if j = i then unitAt e (spanMask a.size) else a.cols j,
    fun s => if e ≤ s then atNat a.total (s-e) else 0⟩

def catBits (w l r : ℕ) := (l &&& spanMask w) ||| (r <<< w)

def catWords (a b : Words) : Words :=
  ⟨a.size+b.size,fun i d => catBits a.size (a.cols i d) (b.cols i d),
    fun s => catBits a.size (a.total s) (b.total s)⟩

def buildLevel (g : ℕ → Words) (i : ℕ) : ℕ → Words
  | 0 => single
  | e+1 => catWords (buildLevel g i e) (snocWord i (e+1) (g (e+1)))

def generate : ℕ → ℕ → Words
  | 0 => fun _ => single
  | k+1 => buildLevel (generate k) (k+1)

lemma bit_cat_l {w r : ℕ} (hr : r < w) (u v : ℕ) :
    bit (catBits w u v) r ↔ bit u r := by simp [catBits,hr,not_le.mpr hr]

lemma bit_cat_r (w u v r : ℕ) :
    bit (catBits w u v) (w+r) ↔ bit v r := by simp [catBits]

@[simp] lemma bit_unit (v u d r : ℕ) : bit (unitAt v u d) r ↔ d = v ∧ bit u r := by
  by_cases h : d = v <;> simp [unitAt,h]

def Represents {n : ℕ} (a : Fin n → ℕ) (w : Words) :=
  ∃ r < w.size, (∀ i, ∀ d, bit (w.cols i.val d) r ↔ a i = d) ∧
    ∀ s, bit (w.total s) r ↔ (∑ i, a i) = s

lemma coveredL {n : ℕ} {a : Fin n → ℕ} {u : Words}
    (v : Words) (ha : Represents a u) : Represents a (catWords u v) := by
  obtain ⟨r,hr,hc,ht⟩ := ha
  exact ⟨r,Nat.lt_add_right _ hr,fun i d => (bit_cat_l hr _ _).trans (hc i d),
    fun s => (bit_cat_l hr _ _).trans (ht s)⟩

lemma coveredR {n : ℕ} {a : Fin n → ℕ} {v : Words}
    (u : Words) (ha : Represents a v) : Represents a (catWords u v) := by
  obtain ⟨r,hr,hc,ht⟩ := ha
  exact ⟨u.size+r,Nat.add_lt_add_left hr _,fun i d => (bit_cat_r _ _ _ _).trans (hc i d),
    fun s => (bit_cat_r _ _ _ _).trans (ht s)⟩

lemma coveredSnoc {n : ℕ} {a : Fin (n+1) → ℕ} {e : ℕ} {w : Words}
    (he : a (Fin.last n) = e) (hc : Represents (fun i : Fin n => a i.castSucc) w) :
    Represents a (snocWord n e w) := by
  obtain ⟨r,hr,hc,ht⟩ := hc
  refine ⟨r,hr,?_,?_⟩
  · intro i d
    cases i using Fin.lastCases with
    | last => simp [snocWord,he,hr,eq_comm]
    | cast j =>
      simp only [snocWord,Fin.val_castSucc,if_neg (Nat.ne_of_lt j.isLt)]
      exact hc _ _
  intro s
  rw [Fin.sum_univ_castSucc,he]
  simp only [snocWord,atNat_eq]
  split
  · rw [ht]
    exact ⟨fun h => (congrArg (· + e) h).trans (Nat.sub_add_cancel (by assumption)),Nat.eq_sub_of_add_eq⟩
  simp only [bit_zero, false_iff]
  intro h
  omega

lemma coveredSingle {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i = 0) :
    Represents a single := by
  exact ⟨0,Nat.zero_lt_one,fun i d => by simp [single,ha,eq_comm,show bit 1 0 by rfl],
    fun s => by simp [single,ha,eq_comm,show bit 1 0 by rfl]⟩

lemma complete (k e : ℕ) (a : Fin (k+1) → ℕ) (h0 : a 0 = 0) (hm : Monotone a)
    (he : ∀ i, a i ≤ e) : Represents a (generate k e) := by
  induction k generalizing e with
  | zero =>
    apply coveredSingle
    intro i
    exact (congrArg a (Fin.eq_zero i)).trans h0
  | succ k ih =>
    induction e with
    | zero => exact coveredSingle a (fun i => Nat.eq_zero_of_le_zero (he i))
    | succ e ie =>
      rw [generate,buildLevel]
      by_cases h : a (Fin.last (k+1)) = e+1
      · apply coveredR
        apply coveredSnoc h
        exact ih (e+1) _ h0 (fun i j hij => hm (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun i => he _)
      apply coveredL
      apply ie
      intro i
      have := hm (Fin.le_last i)
      have := he (Fin.last (k+1))
      omega

end

/-! ## Recovering the shifts -/

section

lemma sum_limit {a : Row} {h : ℕ} (ha : Normal a h) :
    (∑ i, a i) ≤ 90 := by
  rw [Fin.sum_univ_succ,ha.zero,zero_add]
  have : (∑ i : Fin 9, a i.succ) ≤ ∑ _ : Fin 9, (10:ℕ) :=
    Finset.sum_le_sum (fun i _ => ha.small i.succ)
  simpa using this

def allWords := generate 9 10
def slice (start n a : ℕ) := (a >>> start) &&& spanMask n

def cached (m : Mat) : Mat := fun i b => atNat (fun j => atNat (m j) b) i

@[simp] lemma cached_eq (m : Mat) (i b : ℕ) : cached m i b = m i b := by
  simp only [cached,atNat_eq]

structure Initial where
  z : Mat
  key : V

def bySum (start n : ℕ) (f : ℕ → ℕ) : V :=
  fun k => joinBits (fun s =>
    if f s = k then slice start n (allWords.total s) else 0) 91

def init (start n h : ℕ) : Initial :=
  let delta := bySum start n (fun s => offset s h)
  let t := bySum start n (fun s => target s h)
  let z := fun i b => anyD fun k =>
    if 10 ≤ b+k then delta k &&& slice start n (atNat (allWords.cols i) (b+k-10))
    else 0
  ⟨cached z,t⟩

lemma bit_slice {n r : ℕ} (start a : ℕ) (hr : r < n) :
    bit (slice start n a) r ↔ bit a (start+r) := by simp [slice,hr]

lemma bit_bySum {start n r s : ℕ} (hr : r < n) (hs : s ≤ 90)
    (ht : ∀ m, bit (allWords.total m) (start+r) ↔ s = m) (f : ℕ → ℕ) (k : ℕ) :
    bit (bySum start n f k) r ↔ f s = k := by
  rw [bySum,bit_join]
  constructor
  · rintro ⟨m,_,hm⟩
    split at hm
    · rw [bit_slice _ _ hr,ht] at hm
      exact hm.symm ▸ (by assumption : f m = k)
    exact False.elim (bit_zero _ hm)
  intro he
  refine ⟨s,by omega,?_⟩
  rw [if_pos he,bit_slice _ _ hr,ht]

def Root (h : ℕ) (g : Initial) (r : ℕ) : Prop :=
  ∃ (x c : Row) (p e : ℕ) (t : Bool) (π : Equiv.Perm D),
    Obstruction x p ∧ Binary c ∧ Pivot p e t ∧ (p = 0 → h = 0) ∧
    Fits g.z r x c π ∧ ∀ k, bit (g.key k) r ↔ e + c high = k

lemma init_sound {a : Row} {h start n r : ℕ} (ha : Seed a h) (hr : r < n)
    (hc : ∀ i : D, ∀ d, bit (allWords.cols i.val d) (start+r) ↔ a i = d)
    (ht : ∀ s, bit (allWords.total s) (start+r) ↔ (∑ i, a i) = s) :
    Root h (init start n h) r := by
  obtain ⟨ha,x,c,p,e,t,π,hx,hb,hp,he,h0,hz⟩ := ha
  have hs := sum_limit ha
  have delta := bit_bySum hr hs ht (fun s => offset s h)
  refine ⟨x,c,p,e,t,π,hx,hb,hp,h0,?_,fun k =>
    (bit_bySum hr hs ht (fun s => target s h) k).trans (by rw [he])⟩
  intro i b _
  simp only [init,cached_eq,bit_any,hz]
  have hk : offset (∑ j, a j) h < 10 := by unfold offset; omega
  constructor
  · rintro ⟨k,hk'⟩
    split at hk'
    · rw [bit_and,delta,atNat_eq,bit_slice _ _ hr,hc] at hk'
      omega
    exact False.elim (bit_zero _ hk')
  intro hi
  refine ⟨⟨_,hk⟩,?_⟩
  simp only [atNat_eq]
  rw [if_pos (by omega),bit_and,delta,bit_slice _ _ hr,hc]
  exact ⟨rfl,by omega⟩

end

/-! ## Interchangeable columns -/

section

lemma shift_bound {x c : Row} (hx : Valid x) (hc : Binary c) (i : D) :
    shift x c i ≤ 20 := by
  unfold shift
  have := hx i
  have := enter_le hc i
  omega

def sameCol (z : Mat) (i j : ℕ) := joinBits (fun d => z i d &&& z j d) 21

lemma bit_sameCol {r : ℕ} {x c : Row} {z : Mat} {π : Equiv.Perm D}
    (hx : Valid x) (hc : Binary c) (hz : Fits z r x c π) (i j : D) :
    bit (sameCol z i.val j.val) r ↔ shift x c (π i) = shift x c (π j) := by
  rw [sameCol,bit_join]
  constructor
  · rintro ⟨d,hd,h⟩
    rw [bit_and,hz i d (by omega),hz j d (by omega)] at h
    exact h.1.trans h.2.symm
  intro h
  have hd := shift_bound hx hc (π j)
  exact ⟨_,Nat.lt_succ_of_le hd,(bit_and _ _ _).mpr
    ⟨(hz i _ hd).mpr h,(hz j _ hd).mpr rfl⟩⟩

def sameOther (z : Mat) (i : ℕ) := anyD fun j => if j = i then 0 else sameCol z i j

def singletonMask (u : ℕ) (z : Mat) : V := fun i => minus u (sameOther z i)

lemma protect_single {u r : ℕ} {x c : Row} {z : Mat} {π : Equiv.Perm D}
    (hu : bit u r) (hx : Valid x) (hc : Binary c) (hz : Fits z r x c π) :
    Protect (singletonMask u z) r x c π := by
  intro i _
  rw [singletonMask,bit_minus]
  by_cases h : bit (sameOther z i.val) r
  · obtain ⟨j,hj⟩ := (bit_any _ _).mp h
    split at hj
    · exact False.elim (bit_zero _ hj)
    next hne =>
      exact .inr ⟨j,fun e => hne (congrArg Fin.val e),((bit_sameCol hx hc hz i j).mp hj).symm⟩
  exact .inl ⟨hu,h⟩

def Ordinary (g : Initial) (r : ℕ) : Prop :=
  ∃ (x c : Row) (p e : ℕ) (t : Bool) (π : Equiv.Perm D),
    Obstruction x p ∧ Binary c ∧ Pivot p e t ∧ e ∈ Nat.digits 10 p ∧
    Fits g.z r x c π ∧ ∀ k, bit (g.key k) r ↔ e + c high = k

end

/-! ## Exceptional leading positions -/

section

def useBit (x : ℕ) (b : Bool) (u : ℕ) := if b then u &&& x else minus u x

def tag (s : ℕ) (v : V) : V := fun k =>
  useBit (v 3) (k.testBit 3) (useBit (v 2) (k.testBit 2)
    (useBit (v 1) (k.testBit 1) (useBit (v 0) (k.testBit 0) s)))

lemma bit_use (x u r : ℕ) (b : Bool) :
    bit (useBit x b u) r ↔ bit u r ∧ x.testBit r = b := by
  cases b <;> simp [useBit,bit,Nat.testBit_and,minus,Nat.testBit_xor]

lemma bit_tag (s : ℕ) (v : V) (k r : ℕ) :
    bit (tag s v k) r ↔ bit s r ∧ ∀ b < 4, (v b).testBit r = k.testBit b := by
  simp only [tag,bit_use]
  constructor
  · rintro ⟨⟨⟨⟨h,h0⟩,h1⟩,h2⟩,h3⟩
    refine ⟨h,?_⟩
    intro b hb
    interval_cases b <;> assumption
  exact fun ⟨h,f⟩ => ⟨⟨⟨⟨h,f 0 (by decide)⟩,f 1 (by decide)⟩,f 2 (by decide)⟩,f 3 (by decide)⟩

lemma tag_unique {s r i j : ℕ} {v : V} (hi : i < 16) (hj : j < 16)
    (a : bit (tag s v i) r) (b : bit (tag s v j) r) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < 4
  · exact (((bit_tag _ _ _ _).mp a).2 d hd).symm.trans (((bit_tag _ _ _ _).mp b).2 d hd)
  have h : 16 ≤ 2^d := (show 16 = 2^4 by decide) ▸
    Nat.pow_le_pow_right (by decide) (not_lt.mp hd)
  rw [Nat.testBit_lt_two_pow (hi.trans_le h),Nat.testBit_lt_two_pow (hj.trans_le h)]

structure Fork where
  sel : ℕ
  addr : V

def Fork.place (f : Fork) := tag f.sel f.addr

def readFork (n data : ℕ) : Fork × ℕ :=
  let s := data &&& spanMask n
  let a := unpack [4] n s (data >>> n)
  (⟨s,a.1⟩,a.2)

def Pinned (lock : V) (r : ℕ) (π : Equiv.Perm D) :=
  ∀ i : D, bit (lock i.val) r → π i = high

lemma solve_sound {n b r p data : ℕ} {z : Mat} {ban need : V}
    {x c : Row} {π : Equiv.Perm D} (hc : Binary c)
    (hz : Fits z r x c π) (hb : Protect ban r x c π) (hn : Require need r p c)
    (h : bit (solve n b z ban need need (fun _ => 0) data).1 r) : Joined x p :=
  trial_sound hc hz hb hn h

end

/-! ## Restricting the required alphabet -/

section

/-- Either the displayed column value or its predecessor modulo ten
is the unadjusted input digit, according to its incoming carry. -/
def raw (z : Mat) : V := fun d => anyD fun i =>
  z i d ||| z i (d+10) ||| z i (d+1) ||| z i (d+11)

lemma raw_bound {x c : Row} {z : Mat} {π : Equiv.Perm D} {r : ℕ}
    (hc : Binary c) (hz : Fits z r x c π) (d : D) (hd : Uses x d) :
    bit (raw z d.val) r := by
  obtain ⟨i,hi⟩ := hd
  refine (bit_any _ _).mpr ⟨π.symm i,?_⟩
  simp only [bit_or,hz _ _ (show d.val ≤ 20 by omega),
    hz _ _ (show d.val+10 ≤ 20 by omega),hz _ _ (show d.val+1 ≤ 20 by omega),
    hz _ _ (show d.val+11 ≤ 20 by omega),π.apply_symm_apply]
  have h := hc i
  have h' := enter_le hc i
  unfold shift
  omega

def extraDigit (n k : ℕ) := if k = 9 then spanMask n else 0

def stronger (n : ℕ) (g : Initial) : V := fun d =>
  minus (raw g.z d ||| extraDigit n d ||| g.key (d+1)) (g.key d)

lemma stronger_need {n p r e : ℕ} {x c : Row} {g : Initial} {π : Equiv.Perm D} {t : Bool}
    (hr : r < n) (hx : Obstruction x p) (hc : Binary c) (hp : Pivot p e t)
    (he : e ∈ Nat.digits 10 p) (hz : Fits g.z r x c π)
    (hk : ∀ k, bit (g.key k) r ↔ e + c high = k) :
    Require (stronger n g) r p c := by
  intro d hd
  simp only [stronger,bit_minus,bit_or,hk]
  have := hc high
  rcases (by omega : c high = 0 ∨ c high = 1) with h|h
  · rw [h,add_zero] at hd ⊢
    exact ⟨.inl (.inl (raw_bound hc hz d (hx.all d hd))),fun k => hd (k ▸ he)⟩
  rw [h] at hd ⊢
  refine ⟨?_,fun k => hd (k ▸ hp.next)⟩
  by_cases h1 : d.val = e
  · exact .inr (by omega)
  by_cases h2 : d.val = 9
  · exact .inl (.inr (by rw [extraDigit,if_pos h2,bit_mask]; exact hr))
  exact .inl (.inl (raw_bound hc hz d (hx.all d
    (fun h => hd (hp.keep _ h h1 (fun _ => h2))))))

def countBits (n u : ℕ) := used n (compress n u u)

def spill (n u : ℕ) := minus (compress n u u) (spanMask (countBits n u))

lemma bit_diff {u v r : ℕ} (he : minus u v = 0) (hu : bit u r) : bit v r := by
  by_contra h
  have hh := (bit_minus _ _ _).mpr ⟨hu,h⟩
  rw [he] at hh
  exact bit_zero _ hh

def Deferred (g : Initial) (u : ℕ) (lock : V) (r : ℕ) : Prop :=
  bit u r ∧ ∃ (x c : Row) (p e : ℕ) (t : Bool) (π : Equiv.Perm D),
    Obstruction x p ∧ Binary c ∧ Pivot p e t ∧ e ∈ Nat.digits 10 p ∧
    Fits g.z r x c π ∧ (∀ k, bit (g.key k) r ↔ e + c high = k) ∧ Pinned lock r π

end

/-! ## Data retained under changes of carry -/

section

/-- A family of remaining cases, one per occupied bit. Besides the
columns we retain the leading-position restriction, the last carry, an
upper and a lower bound on the raw alphabet, and the two possible sets of
required outputs according as the high prefix is incremented or not. -/
structure Field where
  on : ℕ
  z : Mat
  pin : V
  dir : ℕ
  cap : V
  must : V
  lo : V
  hi : V
  add : V

structure Realizes (g : Field) (r : ℕ) (x : Row) (p : ℕ) (c : Row) (π : Equiv.Perm D) :
    Prop where
  live : bit g.on r
  bad : Obstruction x p
  binary : Binary c
  fits : Fits g.z r x c π
  locked : Pinned g.pin r π
  last : bit g.dir r ↔ c high = 1
  upper : ∀ d : D, Uses x d → bit (g.cap d.val) r
  lower : ∀ d : D, bit (g.must d.val) r → Uses x d
  low : ∀ d : D, d.val ∉ Nat.digits 10 p → bit (g.lo d.val) r
  highNeed : ∀ d : D, d.val ∉ Nat.digits 10 (p+1) → bit (g.hi d.val) r ∧
    (Uses x d ∨ bit (g.add d.val) r)

def Trouble (g : Field) := ∃ r x p c π, Realizes g r x p c π

def Field.demand (g : Field) : V := fun d =>
  (minus (g.cap d &&& g.lo d) g.dir) ||| (g.dir &&& g.hi d &&& (g.cap d ||| g.add d))

variable {g : Field} {r p : ℕ} {x c : Row} {π : Equiv.Perm D}

lemma Realizes.needs (h : Realizes g r x p c π) : Require g.demand r p c := by
  intro d hd
  simp only [Field.demand,bit_or,bit_and,bit_minus,h.last]
  have := h.binary high
  rcases (by omega : c high = 0 ∨ c high = 1) with e|e
  · rw [e,add_zero] at hd
    exact .inl ⟨⟨h.upper d (h.bad.all d hd),h.low d hd⟩,by omega⟩
  rw [e] at hd
  have h' := h.highNeed d hd
  exact .inr ⟨⟨e,h'.1⟩,h'.2.imp_left (h.upper d)⟩

def mapField (f : V) (a : Field) : Field :=
  ⟨f a.on,cached (fun i d => f (a.z i d)),fun i => f (a.pin i),f a.dir,
    fun d => f (a.cap d),fun d => f (a.must d),fun d => f (a.lo d),
    fun d => f (a.hi d),fun d => f (a.add d)⟩

def combine (f : ℕ → V) (a b : Field) : Field :=
  ⟨f a.on b.on, cached (fun i d => f (a.z i d) (b.z i d)),
    fun i => f (a.pin i) (b.pin i), f a.dir b.dir,fun d => f (a.cap d) (b.cap d),
    fun d => f (a.must d) (b.must d),fun d => f (a.lo d) (b.lo d),
    fun d => f (a.hi d) (b.hi d),fun d => f (a.add d) (b.add d)⟩

lemma Realizes.map {j : ℕ} {f : V} (h : Realizes g r x p c π)
    (e : ∀ a, bit (f a) j ↔ bit a r) : Realizes (mapField f g) j x p c π := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  refine ⟨?_,h₁,h₂,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [mapField,cached_eq,Fits,Pinned,e] <;> assumption

lemma Realizes.left {j : ℕ} {f : ℕ → V} (h : Realizes g r x p c π)
    (b : Field) (e : ∀ a v, bit (f a v) j ↔ bit a r) :
    Realizes (combine f g b) j x p c π := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  refine ⟨?_,h₁,h₂,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [combine,cached_eq,Fits,Pinned,e] <;> assumption

lemma Realizes.right {j : ℕ} {f : ℕ → V} (h : Realizes g r x p c π)
    (b : Field) (e : ∀ u a, bit (f u a) j ↔ bit a r) :
    Realizes (combine f b g) j x p c π := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  refine ⟨?_,h₁,h₂,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [combine,cached_eq,Fits,Pinned,e] <;> assumption

def blank : Field := ⟨0,fun _ _ => 0,fun _ => 0,0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def gather (n : ℕ) (a : ℕ → Field) : ℕ → Field
  | 0 => blank
  | i+1 => combine (catBits (i*n)) (gather n a i) (a i)

lemma gathered {a : ℕ → Field} {i n : ℕ} (hr : r < n) (h : Realizes (a i) r x p c π)
    (k : ℕ) (hi : i < k) : Realizes (gather n a k) (i*n+r) x p c π := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [gather]
    by_cases e : i = k
    · subst i
      exact h.right _ (fun _ _ => bit_cat_r _ _ _ _)
    have hl : i*n+r < k*n := calc
      i*n+r < (i+1)*n := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ k*n := Nat.mul_le_mul_right _ (by omega)
    exact (ih (by omega)).left _ (bit_cat_l hl)

def squeeze (n : ℕ) (g : Field) := mapField (compress n g.on) g

lemma squeeze_sound (n : ℕ) (h : Trouble g) : Trouble (squeeze n g) := by
  obtain ⟨r,x,p,c,π,h⟩ := h
  obtain ⟨j,hj⟩ := compact n h.live
  exact ⟨j,x,p,c,π,h.map hj⟩

end

/-! ## Necessary conditions on a case -/

section

variable {g : Field} {r p : ℕ} {x c : Row} {π : Equiv.Perm D}

def neg (z : Mat) (i : ℕ) := anyD (z i)
def pos (z : Mat) (i : ℕ) := anyD fun j => z i (j+11)

lemma bit_neg {z : Mat} (hz : Fits z r x c π) (i : D) :
    bit (neg z i.val) r ↔ shift x c (π i) < 10 := by
  rw [neg,bit_any]
  constructor
  · rintro ⟨d,hd⟩
    rw [hz i d.val (by omega)] at hd
    omega
  intro h
  exact ⟨⟨_,h⟩,(hz _ _ (by omega)).mpr rfl⟩

lemma bit_pos {z : Mat} (hx : Valid x) (hc : Binary c) (hz : Fits z r x c π) (i : D) :
    bit (pos z i.val) r ↔ 10 < shift x c (π i) := by
  rw [pos,bit_any]
  constructor
  · rintro ⟨d,hd⟩
    rw [hz i (d.val+11) (by omega)] at hd
    omega
  intro h
  have := shift_bound hx hc (π i)
  exact ⟨⟨shift x c (π i)-11,by omega⟩,(hz _ _ (by simp only; omega)).mpr (by simp only; omega)⟩

def mayLead (g : Field) : V := fun i =>
  minus g.on ((g.dir &&& pos g.z i) ||| minus (neg g.z i) g.dir)

lemma Realizes.may (h : Realizes g r x p c π) (i : D) (hi : π i = high) :
    bit (mayLead g i.val) r := by
  rw [mayLead,bit_minus,bit_or,bit_and,bit_minus,h.last,bit_neg h.fits,
    bit_pos h.bad.valid h.binary h.fits,hi]
  have := h.binary high
  have := enter_le h.binary high
  have := h.bad.valid high
  refine ⟨h.live,?_⟩
  unfold shift
  omega

def canLead (g : Field) (i : ℕ) :=
  mayLead g i &&& (g.pin i ||| minus g.on (anyD g.pin))

lemma Realizes.can (h : Realizes g r x p c π) (i : D) (hi : π i = high) :
    bit (canLead g i.val) r := by
  rw [canLead,bit_and,bit_or,bit_minus,bit_any]
  refine ⟨h.may i hi,?_⟩
  by_cases e : ∃ j : D, bit (g.pin j.val) r
  · obtain ⟨j,hj⟩ := e
    exact .inl (π.injective ((h.locked _ hj).trans hi.symm) ▸ hj)
  exact .inr ⟨h.live,e⟩

def banTop (g : Field) : V := fun i =>
  g.pin i ||| minus (mayLead g i) (anyD g.pin ||| sameOther g.z i)

lemma Realizes.protected (h : Realizes g r x p c π) :
    Protect (banTop g) r x c π := by
  intro i hi
  rw [banTop,bit_or,bit_minus,bit_or]
  rcases h.can i hi |> (bit_and _ _ _).mp with ⟨h1,h2⟩
  rw [bit_or,bit_minus] at h2
  rcases h2 with hp | ⟨_,hp⟩
  · exact .inl (.inl hp)
  rcases protect_single h.live h.bad.valid h.binary h.fits i hi with hs | hs
  · exact .inl (.inr ⟨h1,not_or.mpr ⟨hp,((bit_minus _ _ _).mp hs).2⟩⟩)
  exact .inr hs

lemma Realizes.negative (h : Realizes g r x p c π) (hc : c high = 1) :
    bit (anyD (neg g.z)) r := by
  let s := Finset.univ.filter (fun i => c i = 1)
  have hs : s.Nonempty := ⟨high,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  let i := s.min' hs
  have ci : c i = 1 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have ei : enter c i = 0 := by
    unfold enter
    split
    · rfl
    next hi =>
      let j : D := ⟨i.val-1,by omega⟩
      change c j = 0
      by_contra hj
      have := h.binary j
      have hl : i ≤ j := s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
      have hl' : i.val ≤ j.val := hl
      dsimp [j] at hl'
      omega
  refine (bit_any _ _).mpr ⟨π.symm i,(bit_neg h.fits _).mpr ?_⟩
  rw [π.apply_symm_apply,shift,ei,ci]
  have := h.bad.valid i
  omega

def viable (g : Field) :=
  minus (g.on &&& anyD (canLead g)) (minus g.dir (anyD (neg g.z)) |||
    anyD (fun d => minus (g.must d) (g.cap d)))

def screen (g : Field) := {g with on := viable g}

lemma screen_sound (h : Trouble g) : Trouble (screen g) := by
  obtain ⟨r,x,p,c,π,h⟩ := h
  have hv : bit (viable g) r := by
    simp only [viable,bit_minus,bit_or,bit_and,bit_any,h.last]
    refine ⟨⟨h.live,⟨π.symm high,h.can _ (π.apply_symm_apply _)⟩⟩,?_⟩
    rintro (⟨hc,hn⟩ | ⟨d,hm,hn⟩)
    · exact hn ((bit_any _ _).mp (h.negative hc))
    exact hn (h.upper _ (h.lower d hm))
  exact ⟨r,x,p,c,π,{h with live := hv}⟩

end

/-! ## Changing a carry -/

section

def toggle (c : Row) (i : D) : Row := fun j => if j = i then 1-c i else c j

lemma toggled {c : Row} (h : Binary c) (i : D) : Binary (toggle c i) := by
  intro j
  unfold toggle
  split
  · omega
  exact h _

lemma toggled_at {x c : Row} (hx : Valid x) (hc : Binary c)
    {i : D} (hne : shift x c i ≠ 10) :
    shift x (toggle c i) i =
      if 10 < shift x c i then shift x c i - 10 else shift x c i + 10 := by
  have he : enter (toggle c i) i = enter c i :=
    enter_same (fun j h => if_neg h) i (by omega)
  have := hx i
  have := hc i
  have := enter_le hc i
  unfold shift at *
  rw [he,toggle,if_pos rfl]
  split <;> omega

lemma toggled_next {x c : Row} (hx : Valid x) (hc : Binary c)
    {i j : D} (hne : shift x c i ≠ 10) (hj : j.val = i.val + 1) :
    shift x (toggle c i) j =
      if 10 < shift x c i then shift x c j + 1 else shift x c j - 1 := by
  have := hx i
  have := hc i
  have := hc j
  have := enter_le hc i
  have he : j ≠ i := by
    intro e
    rw [e] at hj
    omega
  unfold shift at *
  rw [enter_succ _ hj]
  simp [enter_succ c hj,toggle,he]
  split <;> omega

lemma toggled_other (x c : Row) {i j : D} (hi : j ≠ i) (hj : j.val ≠ i.val+1) :
    shift x (toggle c i) j = shift x c j := by
  have he : enter (toggle c i) j = enter c j :=
    enter_same (fun _ h => if_neg h) j hj
  unfold shift
  rw [he,toggle,if_neg hi]

def mux (u a b : ℕ) := (u &&& a) ||| minus b u

lemma mux_bit {r u : ℕ} (hu : bit u r) (a b : ℕ) :
    bit (mux u a b) r ↔ bit a r := by simp [mux,hu]

lemma mux_not {r u : ℕ} (hu : ¬bit u r) (a b : ℕ) :
    bit (mux u a b) r ↔ bit b r := by simp [mux,hu]

/-- The selected column changes by ten, its successor by one. -/
def pivotChange (up : ℕ) (v : V) : V := fun b =>
  mux up (if b ≤ 10 then v (b+10) else 0) (if 10 ≤ b then v (b-10) else 0)

def nextChange (up : ℕ) (v : V) : V := fun b =>
  mux up (if 0 < b then v (b-1) else 0) (if b < 20 then v (b+1) else 0)

variable {x c : Row} {π : Equiv.Perm D} {z : Mat} {r up : ℕ} {i j : D}

lemma pivotChange_ok (hx : Valid x) (hc : Binary c) (hz : Fits z r x c π)
    (hne : shift x c (π i) ≠ 10) (hu : bit up r ↔ 10 < shift x c (π i))
    (b : ℕ) (hb : b ≤ 20) : bit (pivotChange up (z i.val) b) r ↔
    shift x (toggle c (π i)) (π i) = b := by
  rw [pivotChange,toggled_at hx hc hne]
  have h := shift_bound hx hc (π i)
  by_cases e : 10 < shift x c (π i)
  · rw [mux_bit (hu.mpr e),if_pos e]
    split
    · rw [hz _ _ (by omega)]; omega
    simp only [bit_zero,false_iff]
    omega
  rw [mux_not (mt hu.mp e),if_neg e]
  split
  · rw [hz _ _ (by omega)]; omega
  simp only [bit_zero,false_iff]
  omega

lemma nextChange_ok (hx : Valid x) (hc : Binary c) (hz : Fits z r x c π)
    (hne : shift x c (π i) ≠ 10) (hu : bit up r ↔ 10 < shift x c (π i))
    (hj : (π j).val = (π i).val + 1) (b : ℕ) (hb : b ≤ 20) :
    bit (nextChange up (z j.val) b) r ↔ shift x (toggle c (π i)) (π j) = b := by
  rw [nextChange,toggled_next hx hc hne hj]
  have h := shift_bound hx hc (π j)
  by_cases e : 10 < shift x c (π i)
  · rw [mux_bit (hu.mpr e),if_pos e]
    split
    · rw [hz _ _ (by omega)]; omega
    simp only [bit_zero,false_iff]
    omega
  have h0 : 1 ≤ shift x c (π j) := by
    have := hc (π i)
    have := hc (π j)
    unfold shift at *
    rw [enter_succ c hj]
    omega
  rw [mux_not (mt hu.mp e),if_neg e]
  split
  · rw [hz _ _ (by omega)]; omega
  simp only [bit_zero,false_iff]
  omega

end

/-! ## Successor choices -/

section

/-- Pick one nonzero signed shift. Any unused code splits by the
leading position instead. The test 'earlier' eliminates successors
equivalent under a permutation of unpinned, equal columns. -/
def pick (g : Field) (f : Fork) : V := fun i => minus (f.place i) (g.z i 10)
def active (g : Field) (f : Fork) := anyD (pick g f)
def rising (g : Field) (f : Fork) := anyD fun i => pick g f i &&& pos g.z i
def atLead (g : Field) (f : Fork) := anyD fun i => pick g f i &&& g.pin i
def onTop (g : Field) (f : Fork) (j : ℕ) := pick g f j ||| minus g.on (active g f)
def earlier (g : Field) (f : Fork) (j : ℕ) :=
  joinBits (fun k => minus (sameCol g.z j k) (g.pin k ||| pick g f k)) j

def takeChild (g : Field) (f : Fork) (j : ℕ) :=
  ((g.on &&& f.sel) &&& mux (onTop g f j) (canLead g j)
    (minus g.on (atLead g f ||| minus (earlier g f j) (g.pin j))))

def changed (g : Field) (f : Fork) (j : ℕ) : Mat :=
  cached fun k b => mux (pick g f k)
    (pivotChange (rising g f) (g.z k) b)
    (if k = j then mux (active g f) (nextChange (rising g f) (g.z k) b) (g.z k b)
     else g.z k b)

def child (g : Field) (f : Fork) (j : ℕ) : Field :=
  let z := changed g f j
  { g with
    on := takeChild g f j
    z := z
    pin := fun k => if k = j then g.pin k ||| onTop g f j else g.pin k
    dir := mux (pick g f j) (minus g.on g.dir) g.dir
    cap := fun d => g.cap d &&& raw z d }

variable {g : Field} {r p : ℕ} {x c : Row} {π : Equiv.Perm D}
  {f : Fork} {i j : D}

lemma pick_only (hi : bit (pick g f i.val) r) (k : D) :
    bit (pick g f k.val) r ↔ k = i := by
  refine ⟨fun hk => Fin.ext (tag_unique (by omega : k.val < 16) (by omega : i.val < 16)
    ((bit_minus _ _ _).mp hk).1 ((bit_minus _ _ _).mp hi).1),fun h => h.symm ▸ hi⟩

lemma pick_info (h : Realizes g r x p c π) (hi : bit (pick g f i.val) r) :
    shift x c (π i) ≠ 10 ∧ (bit (rising g f) r ↔ 10 < shift x c (π i)) := by
  have hn := ((bit_minus _ _ _).mp hi).2
  rw [h.fits _ _ (by decide)] at hn
  refine ⟨hn,?_⟩
  simp only [rising,bit_any,bit_and,pick_only hi]
  exact ⟨fun ⟨k,e,hk⟩ => (bit_pos h.bad.valid h.binary h.fits i).mp (e ▸ hk),
    fun hp => ⟨i,rfl,(bit_pos h.bad.valid h.binary h.fits i).mpr hp⟩⟩

lemma split_top (h : Realizes g r x p c π) (hs : bit f.sel r)
    (hact : ¬bit (active g f) r) (hj : π j = high) :
    Realizes (child g f j.val) r x p c π := by
  have hno (k : D) : ¬bit (pick g f k.val) r := fun e => hact ((bit_any _ _).mpr ⟨k,e⟩)
  have ht : bit (onTop g f j.val) r :=
    (bit_or _ _ _).mpr (.inr ((bit_minus _ _ _).mpr ⟨h.live,hact⟩))
  have hz : Fits (changed g f j.val) r x c π := by
    intro k b hb
    simp only [changed,cached_eq,mux_not (hno k)]
    split
    · rw [mux_not hact]
      exact h.fits k b hb
    exact h.fits k b hb
  refine ⟨?_,h.bad,h.binary,hz,?_,?_,?_,h.lower,h.low,h.highNeed⟩
  · simp only [child,takeChild,bit_and,mux_bit ht]
    exact ⟨⟨h.live,hs⟩,h.can j hj⟩
  · intro k hk
    simp only [child] at hk
    split at hk
    · next hkj => exact (congrArg π (Fin.ext hkj)).trans hj
    exact h.locked _ hk
  · exact (mux_not (hno j) _ _).trans h.last
  exact fun d hd => (bit_and _ _ _).mpr ⟨h.upper d hd,raw_bound h.binary hz d hd⟩

def Follows (π : Equiv.Perm D) (i j : D) :=
  (i = j ∧ π i = high) ∨ (π j).val = (π i).val + 1

lemma child_fits (h : Realizes g r x p c π) (hi : bit (pick g f i.val) r)
    (hj : Follows π i j) : Fits (changed g f j.val) r x (toggle c (π i)) π := by
  obtain ⟨hne,hu⟩ := pick_info h hi
  have act : bit (active g f) r := (bit_any _ _).mpr ⟨i,hi⟩
  intro k b hb
  simp only [changed,cached_eq]
  by_cases e : k = i
  · subst k
    rw [mux_bit hi]
    exact pivotChange_ok h.bad.valid h.binary h.fits hne hu b hb
  rw [mux_not (mt (pick_only hi k).mp e)]
  by_cases ej : k = j
  · subst k
    have hsucc := hj.resolve_left (fun h => e h.1.symm)
    rw [if_pos rfl,mux_bit act]
    exact nextChange_ok h.bad.valid h.binary h.fits hne hu hsucc b hb
  have hs : (π k).val ≠ (π i).val+1 := by
    intro hk
    rcases hj with ⟨_,ht⟩ | ht
    · rw [ht] at hk
      change _ = 9+1 at hk
      omega
    exact ej (π.injective (Fin.ext (hk.trans ht.symm)))
  rw [if_neg (fun h => ej (Fin.ext h)),toggled_other _ _ (fun h => e (π.injective h)) hs]
  exact h.fits k b hb

end

/-! ## Soundness of a carry change -/

section

variable {g : Field} {r p : ℕ} {x c : Row} {π : Equiv.Perm D}
  {f : Fork} {i j : D}

lemma child_ready (h : Realizes g r x p c π) (hi : bit (pick g f i.val) r)
    (hj : Follows π i j) (hlive : bit (takeChild g f j.val) r) :
    Realizes (child g f j.val) r x p (toggle c (π i)) π := by
  have hz := child_fits h hi hj
  have hb := toggled h.binary (π i)
  have ha : bit (active g f) r := (bit_any _ _).mpr ⟨i,hi⟩
  have hjh : i = j ↔ high = π i := by
    rcases hj with ⟨e,h'⟩|h'
    · exact iff_of_true e h'.symm
    apply iff_of_false
    · rintro rfl
      omega
    intro e
    rw [← e] at h'
    change _ = 9+1 at h'
    omega
  refine ⟨hlive,h.bad,hb,hz,?_,?_,?_,h.lower,h.low,h.highNeed⟩
  · intro k hk
    simp only [child] at hk
    split at hk
    · next e =>
      rcases (bit_or _ _ _).mp hk with hp|ht
      · exact h.locked _ hp
      have he := (pick_only hi j).mp (((bit_or _ _ _).mp ht).resolve_right
        (fun u => ((bit_minus _ _ _).mp u).2 ha))
      exact (congrArg π ((Fin.ext e).trans he)).trans (hjh.mp he.symm).symm
    exact h.locked _ hk
  · simp only [child,toggle]
    by_cases e : i = j
    · rw [mux_bit ((pick_only hi j).mpr e.symm),bit_minus,h.last,if_pos (hjh.mp e)]
      have := h.binary high
      rw [and_iff_right h.live,← hjh.mp e]
      omega
    rw [mux_not (mt (pick_only hi j).mp (Ne.symm e)),if_neg (mt hjh.mpr e)]
    exact h.last
  exact fun d hd => (bit_and _ _ _).mpr ⟨h.upper d hd,raw_bound hb hz d hd⟩

lemma take_top (h : Realizes g r x p c π) (hs : bit f.sel r)
    (hi : bit (pick g f i.val) r) (ht : π i = high) :
    Realizes (child g f i.val) r x p (toggle c (π i)) π := by
  refine child_ready h hi (.inl ⟨rfl,ht⟩) ?_
  have ht' : bit (onTop g f i.val) r := (bit_or _ _ _).mpr (.inl hi)
  rw [takeChild,bit_and,bit_and,mux_bit ht']
  exact ⟨⟨h.live,hs⟩,h.can i ht⟩

lemma take_next (h : Realizes g r x p c π) (hs : bit f.sel r)
    (hi : bit (pick g f i.val) r) (hj : (π j).val = (π i).val + 1)
    (hk : bit (g.pin j.val) r ∨ ¬bit (earlier g f j.val) r) :
    Realizes (child g f j.val) r x p (toggle c (π i)) π := by
  refine child_ready h hi (.inr hj) ?_
  have hnt : ¬ bit (onTop g f j.val) r := by
    rw [onTop,bit_or,bit_minus,pick_only hi]
    rintro (rfl|⟨_,hn⟩)
    · omega
    exact hn ((bit_any _ _).mpr ⟨i,hi⟩)
  rw [takeChild,bit_and,bit_and,mux_not hnt,bit_minus,bit_or]
  refine ⟨⟨h.live,hs⟩,h.live,?_⟩
  rintro (ht|ht)
  · obtain ⟨k,hk⟩ := (bit_any _ _).mp ht
    obtain ⟨hki,hkp⟩ := (bit_and _ _ _).mp hk
    have e := (pick_only hi k).mp hki
    rw [← e,h.locked k hkp] at hj
    change _ = 9+1 at hj
    omega
  have hp := (bit_minus _ _ _).mp ht
  exact hk.elim hp.2 (fun hn => hn hp.1)

lemma Realizes.swap (h : Realizes g r x p c π)
    (hi : ¬ bit (g.pin i.val) r) (hj : ¬ bit (g.pin j.val) r)
    (he : shift x c (π i) = shift x c (π j)) :
    Realizes g r x p c ((Equiv.swap i j).trans π) := by
  refine ⟨h.live,h.bad,h.binary,?_,?_,h.last,h.upper,h.lower,h.low,h.highNeed⟩
  · intro k b hb
    rw [h.fits k b hb,Equiv.trans_apply]
    by_cases ei : k = i
    · rw [ei,Equiv.swap_apply_left,he]
    by_cases ej : k = j
    · rw [ej,Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne ei ej]
  intro k hk
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne]
  · exact h.locked _ hk
  · exact fun h => hi (h ▸ hk)
  exact fun h => hj (h ▸ hk)

end

/-! ## Representatives of equal columns -/

section

variable {g : Field} {r p : ℕ} {x c : Row} {π : Equiv.Perm D}
  {f : Fork} {i j : D}

/-- For a successor whose place is not known, use the first unpinned
representative of its value, other than the selected place itself. -/
lemma advance (h : Realizes g r x p c π) (hs : bit f.sel r) :
    ∃ (k : D) (c' : Row) (σ : Equiv.Perm D), Realizes (child g f k.val) r x p c' σ := by
  classical
  by_cases ha : bit (active g f) r
  case neg =>
    exact ⟨π.symm high,c,π,split_top h hs ha (π.apply_symm_apply _)⟩
  obtain ⟨i,hi⟩ := (bit_any _ _).mp ha
  by_cases ht : π i = high
  · exact ⟨i,_,_,take_top h hs hi ht⟩
  have lt : (π i).val + 1 < 10 := by
    by_contra he
    exact ht (Fin.ext (show (π i).val = 9 by omega))
  let j := π.symm ⟨(π i).val+1,lt⟩
  have hj : (π j).val = (π i).val+1 := by simp only [j,π.apply_symm_apply]
  have hji : j ≠ i := by
    intro e
    rw [e] at hj
    omega
  by_cases hp : bit (g.pin j.val) r
  · exact ⟨j,_,_,take_next h hs hi hj (.inl hp)⟩
  let s := Finset.univ.filter fun k : D =>
    k ≠ i ∧ ¬bit (g.pin k.val) r ∧ shift x c (π k) = shift x c (π j)
  have ne : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji,hp,rfl⟩⟩
  let k := s.min' ne
  obtain ⟨hki,hkp,hk⟩ := (Finset.mem_filter.mp (s.min'_mem ne)).2
  have keep : ¬bit (earlier g f k.val) r := by
    intro he
    obtain ⟨l,hl,hm⟩ := (bit_join _ _ _).mp he
    let d : D := ⟨l,by omega⟩
    change bit (minus (sameCol g.z k.val d.val) (g.pin d.val ||| pick g f d.val)) r at hm
    rw [bit_minus,bit_or,pick_only hi,bit_sameCol h.bad.valid h.binary h.fits] at hm
    have hd : d ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun e => hm.2 (.inr e),fun e => hm.2 (.inl e),hm.1.symm.trans hk⟩
    exact Nat.not_le.mpr hl (show k.val ≤ d.val from s.min'_le d hd)
  change k ≠ i at hki
  have hj' : (((Equiv.swap k j).trans π) k).val = (((Equiv.swap k j).trans π) i).val+1 := by
    simp only [Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) (Ne.symm hji),hj]
  exact ⟨k,_,_,take_next (h.swap hkp hp hk) hs hi hj' (.inr keep)⟩

def children (n : ℕ) (g : Field) (f : Fork) := gather n (child g f) 10

lemma children_sound {n : ℕ} (h : Realizes g r x p c π) (hr : r < n)
    (hs : bit f.sel r) : Trouble (children n g f) := by
  obtain ⟨k,b,σ,hk⟩ := advance h hs
  exact ⟨_,_,_,_,_,gathered hr hk 10 k.isLt⟩

end

/-! ## The four ordinary prefix cases -/

section

/-- The four cases are two end carries and two possible tail flags.
Each set of requirements will remain valid as the carry word changes. -/
def regular (n : ℕ) (g : Initial) (u : ℕ) (lock : V) (stage : ℕ) : Field :=
  let c := stage / 2
  let tr := stage % 2
  let v := spanMask n
  let exc := fun d => g.key (d+c) ||| (if tr = 1 then extraDigit n d else 0)
  let sup := fun d =>
    if d = 0 then (if tr = 1 then v else 0) else g.key (d-1+c)
  ⟨minus u (g.key (if c = 0 then 9 else 0)),g.z,lock,if c = 1 then v else 0,
    raw g.z,fun _ => 0, fun d => minus v (exc d),fun d => minus v (sup d),exc⟩

lemma regular_case {g : Initial} {n u r p e s : ℕ} {lock : V} {x c : Row}
    {π : Equiv.Perm D} {t : Bool} (hr : r < n) (ha : bit u r)
    (hx : Obstruction x p) (hc : Binary c) (hp : Pivot p e t) (he : e ∈ Nat.digits 10 p)
    (hz : Fits g.z r x c π) (hk : ∀ k, bit (g.key k) r ↔ e + c high = k)
    (hl : Pinned lock r π) (hs : s/2 = c high) (ht : s%2 = 1 ↔ t = true) :
    Realizes (regular n g u lock s) r x p c π := by
  have hh := hc high
  have h₉ := hp.small
  have hv := (bit_mask _ _).mpr hr
  refine ⟨?_,hx,hc,hz,hl,?_,raw_bound hc hz,?_,?_,?_⟩
  · simp only [regular,bit_minus,hk,hs]
    exact ⟨ha,by split <;> omega⟩
  · simp only [regular,hs]
    split <;> simp [*]
  · intro d h
    exact False.elim (bit_zero _ h)
  · intro d hd
    simp only [regular,bit_minus,bit_or,hk,hs]
    refine ⟨hv,?_⟩
    rintro (h|h)
    · exact hd ((show e = d.val by omega) ▸ he)
    split at h
    · next heq =>
        have hn := hp.nine (ht.mp heq)
        unfold extraDigit at h
        split at h
        · next h' => exact hd (h'.symm ▸ hn)
        exact bit_zero _ h
    exact bit_zero _ h
  intro d hd
  simp only [regular,bit_minus,bit_or,hk,hs]
  constructor
  · refine ⟨hv,?_⟩
    split
    · next e₀ =>
        split
        · next e' => exact False.elim (hd (e₀.symm ▸ hp.zero (ht.mp e')))
        exact bit_zero _
    rw [hk]
    exact fun k => hd ((show e+1 = d.val by omega) ▸ hp.next)
  by_cases h : d.val ∈ Nat.digits 10 p
  · right
    by_cases eq : d.val = e
    · exact .inl (by omega)
    right
    by_cases h₉ : d.val = 9
    · by_cases h' : t = true
      · rw [if_pos (ht.mpr h'),extraDigit,if_pos h₉]
        exact hv
      exact False.elim (hd (hp.keep _ h eq (fun v => (h' v).elim)))
    exact False.elim (hd (hp.keep _ h eq (fun _ => h₉)))
  exact .inl (hx.all _ h)

end

/-! ## Empty and all-nine prefixes -/

section

/-- A virtual zero pivot covers separately the prefix consisting entirely
of nines and the empty prefix. With an empty prefix the residue must be
zero because all ten digits occur in the ten low columns. -/
def special (n h : ℕ) (g : Initial) (stage : ℕ) : Field :=
  let c := stage%2
  let v := spanMask n
  let lo := fun d => if stage < 2 ∧ d = 9 then 0 else v
  let hi := fun d => if d = 1 ∨ (stage < 2 ∧ d = 0) then 0 else v
  ⟨if stage < 2 ∨ h = 0 then g.key c else 0,g.z,fun _ => 0,
    if c = 1 then v else 0,raw g.z,lo,lo,hi,fun _ => v⟩

def specials (n h : ℕ) (g : Initial) := gather n (special n h g) 4

lemma special_case {g : Initial} {n r p s h : ℕ} {x c : Row}
    {π : Equiv.Perm D} {t : Bool} (hr : r < n) (hx : Obstruction x p)
    (hc : Binary c) (hp : Pivot p 0 t) (hz : Fits g.z r x c π)
    (hk : ∀ k, bit (g.key k) r ↔ 0 + c high = k) (he : ∀ d ∈ Nat.digits 10 p, d = 9)
    (ht : s < 2 → t = true) (hs : s%2 = c high) (hzero : 2 ≤ s → p = 0 ∧ h = 0) :
    Realizes (special n h g s) r x p c π := by
  have hv := (bit_mask _ _).mpr hr
  have hst : s < 2 ∨ h = 0 := or_iff_not_imp_left.mpr (fun h => (hzero (not_lt.mp h)).2)
  refine ⟨?_,hx,hc,hz,fun _ e => (bit_zero _ e).elim,?_,raw_bound hc hz,?_,?_,?_⟩
  · simp only [special,if_pos hst,hk,hs,zero_add]
  · simp only [special,hs]
    split <;> simp [*]
  · intro d hd
    apply hx.all
    intro hmem
    by_cases hlt : s < 2
    · simp only [special,if_pos (show s < 2 ∧ d.val = 9 from ⟨hlt,he _ hmem⟩)] at hd
      exact bit_zero _ hd
    simp [(hzero (not_lt.mp hlt)).1] at hmem
  · intro d hd
    simp only [special]
    split
    · next heq => exact False.elim (hd (heq.2.symm ▸ hp.nine (ht heq.1)))
    exact hv
  intro d hd
  refine ⟨?_,.inr hv⟩
  simp only [special]
  split
  · next heq =>
      rcases heq with h1|⟨h',h0⟩
      · exact False.elim (hd (h1.symm ▸ (show 1 ∈ Nat.digits 10 (p+1) from hp.next)))
      exact False.elim (hd (h0.symm ▸ hp.zero (ht h')))
  exact hv

lemma root_split {h n r : ℕ} {g : Initial} (hr : r < n) (a : Root h g r) :
    Ordinary g r ∨ Trouble (specials n h g) := by
  obtain ⟨x,c,p,e,t,π,hx,hc,hp,h0,hz,hk⟩ := a
  rcases hp.cases with he|⟨rfl,he,ht⟩
  · exact .inl ⟨x,c,p,e,t,π,hx,hc,hp,he,hz,hk⟩
  have := hc high
  by_cases hp0 : p = 0
  · have hcase := special_case (s := 2 + c high) (h := h) hr hx hc hp hz hk he
      (by omega) (by omega) (fun _ => ⟨hp0,h0 hp0⟩)
    exact .inr ⟨_,_,_,_,_,gathered hr hcase 4 (by omega)⟩
  have hcase := special_case (s := c high) (h := h) hr hx hc hp hz hk he
    (fun _ => ht.resolve_right hp0) (by omega) (by omega)
  exact .inr ⟨_,_,_,_,_,gathered hr hcase 4 (by omega)⟩

end

/-! ## Localizing an interval of the table -/

section

/-- The Pascal recursion gives the cardinality of the word table. -/
lemma word_count : allWords.size = 92378 := by decide +kernel

def Separate (h start n : ℕ) := ∀ r, r < n → start+r < 92378 →
  ¬ Ordinary (init 0 92378 h) (start+r)

lemma separate_join {h start n m : ℕ} (a : Separate h start n)
    (b : Separate h (start+n) m) : Separate h start (n+m) := by
  intro r hr hs
  by_cases e : r < n
  · exact a r e hs
  have h' : start+n+(r-n) = start+r := by omega
  have hh := b (r-n) (by omega) (by omega)
  rwa [h'] at hh

lemma local_key {r start n : ℕ} (hr : r < n) (hs : start+r < 92378)
    (f : ℕ → ℕ) (k : ℕ) :
    bit (bySum start n f k) r ↔ bit (bySum 0 92378 f k) (start+r) := by
  rw [bySum,bySum,bit_join,bit_join]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  split
  · rw [bit_slice _ _ hr,bit_slice _ _ hs,zero_add]
  simp only [bit_zero]

lemma local_entry {r start n h : ℕ} (hr : r < n) (hs : start+r < 92378)
    (a : Ordinary (init 0 92378 h) (start+r)) :
    Ordinary (init start n h) r := by
  obtain ⟨x,c,p,e,t,π,hx,hc,hp,he,hz,hk⟩ := a
  refine ⟨x,c,p,e,t,π,hx,hc,hp,he,?_,fun k =>
    (local_key hr hs (fun s => target s h) k).trans (hk k)⟩
  intro i b hb
  refine Iff.trans ?_ (hz i b hb)
  simp only [init,cached_eq,bit_any]
  refine exists_congr fun k => ?_
  split
  · rw [bit_and,bit_and,local_key hr hs,bit_slice _ _ hr,bit_slice _ _ hs,zero_add]
  simp only [bit_zero]

def Clear (h : ℕ) := ∀ a, ¬ Seed a h

lemma allInputs (hc : ∀ h < 9, Clear h) (N : ℕ) (hN : Pandigital N) :
    ∃ M : ℕ, M < 10^10 ∧ Pandigital M ∧ Pandigital (N + M) := by
  obtain ⟨x,p,hx,e,hd⟩ := takePlaces N 10
  have hall : ∀ d : D, d.val ∉ Nat.digits 10 p → Uses x d :=
    fun d hn => (hd d.val (hN d.val d.isLt)).resolve_left hn
  have hj : Joined x p := by
    by_contra h
    obtain ⟨a,u,hu⟩ := normalize ⟨hx,hall,h⟩
    exact hc u hu.1.rem a hu
  rw [e]
  exact finish hj

end

/-! ## Using failures at the leading position -/

section

lemma validate_extra {full r : ℕ} {z m : Mat} {ban ban' need : V}
    (h : bit (validate full z ban need m) r)
    (ok : ∀ i : D, bit (ban' i.val) r → ¬ bit (m i.val 0) r) :
    bit (validate full z ban' need m) r := by
  rw [validate,bit_minus,bit_any] at h ⊢
  refine ⟨h.1,?_⟩
  rintro ⟨i,hi⟩
  apply h.2
  refine ⟨i,?_⟩
  simp only [bit_or,bit_and] at hi ⊢
  exact hi.imp_left (fun e => e.imp_left (fun a => a.imp_left
    (fun b => b.imp_right (fun c => False.elim (ok i c.1 c.2)))))

/-- If just one choice of the leading position could obstruct the
permutation, the next trial need only protect that position. -/
structure Deck where
  z : Mat
  ban : V
  need : V
  want : V
  more : V
  live : ℕ
  forced : ℕ
  defer : ℕ
  lock : V

structure Pending (s : Deck) (r : ℕ) (x c : Row) (p : ℕ) (π : Equiv.Perm D) : Prop where
  hx : Obstruction x p
  hc : Binary c
  hz : Fits s.z r x c π
  hb : Protect s.ban r x c π
  hn : Require s.need r p c
  live : bit s.live r
  top : bit s.forced r → bit (s.ban (π.symm high).val) r
  avoid : bit s.defer r → ¬ Pinned s.lock r π

def Deck.guardAt (s : Deck) (i : ℕ) := s.ban i &&& s.forced

def Deck.hit (s : Deck) (n b : ℕ) (m : Mat) :=
  validate (spanMask (widthAt n b)) (fun i d => tile n b (s.z i d))
    (fun i => tile n b (s.guardAt i)) (fun d => tile n b (s.need d)) m

def prune (n b : ℕ) (s : Deck) (m : Mat) : Deck :=
  let h := s.hit n b m
  let a := collect n b h
  let ban := fun i => minus (s.ban i) (a &&& collect n b (minus h (m i 0)))
  { s with
    ban := ban
    forced := s.forced ||| a
    live := minus s.live a ||| minus (a &&& anyD ban) s.forced }

set_option maxHeartbeats 1000000 in
lemma pending_prune {n b r p : ℕ} {s : Deck} {m : Mat}
    {x c : Row} {π : Equiv.Perm D} (a : Pending s r x c p π) :
    Pending (prune n b s m) r x c p π := by
  let i := π.symm high
  have hi : π i = high := π.apply_symm_apply _
  let v := s.hit n b m
  let t := collect n b v
  let ban := fun k => minus (s.ban k) (t &&& collect n b (minus v (m k 0)))
  by_cases h : bit t r
  · have hb : bit (s.ban i.val) r ∧ ¬ bit s.forced r := by
      obtain ⟨j,_,hj,he⟩ := collect_witness n b h
      by_contra hn
      apply a.hx.bad
      refine validate_sound (π := π) a.hc ?_ ?_ ?_ hj
      · exact fun k d hd => (he _).trans (a.hz k d hd)
      case refine_3 => exact fun d hd => (he _).mpr (a.hn d hd)
      intro k hk
      have hki := π.injective (hk.trans hi.symm)
      subst k
      exact (a.hb i hi).imp_left fun e =>
        (he _).mpr ((bit_and _ _ _).mpr ⟨e,Classical.byContradiction fun f => hn ⟨e,f⟩⟩)
    have hb' : bit (ban i.val) r := by
      refine (bit_minus _ _ _).mpr ⟨hb.1,fun he => ?_⟩
      obtain ⟨j,_,hj,hh⟩ := collect_witness n b ((bit_and _ _ _).mp he).2
      rw [bit_minus] at hj
      apply a.hx.bad
      let w := fun k => minus (spanMask (widthAt n b)) (m k 0)
      have hw := validate_extra (ban' := w) hj.1 fun _ hw => ((bit_minus _ _ _).mp hw).2
      refine validate_sound (π := π) a.hc ?_ ?_ ?_ hw
      · exact fun k d hd => (hh _).trans (a.hz k d hd)
      case refine_3 => exact fun d hd => (hh _).mpr (a.hn d hd)
      intro k hk
      have hki := π.injective (hk.trans hi.symm)
      subst k
      exact .inl ((bit_minus _ _ _).mpr ⟨((bit_minus _ _ _).mp hj.1).1,hj.2⟩)
    refine ⟨a.hx,a.hc,a.hz,?_,a.hn,?_,fun _ => hb',a.avoid⟩
    · intro k hk
      exact .inl (π.injective (hi.trans hk.symm) ▸ hb')
    exact (bit_or _ _ _).mpr (.inr ((bit_minus _ _ _).mpr
      ⟨(bit_and _ _ _).mpr ⟨h,(bit_any _ _).mpr ⟨i,hb'⟩⟩,hb.2⟩))
  have keep (k : D) (hk : bit (s.ban k.val) r) : bit (ban k.val) r :=
    (bit_minus _ _ _).mpr ⟨hk,fun he => h ((bit_and _ _ _).mp he).1⟩
  exact ⟨a.hx,a.hc,a.hz,fun k hk => (a.hb k hk).imp_left (keep k),a.hn,
    (bit_or _ _ _).mpr (.inl ((bit_minus _ _ _).mpr ⟨a.live,h⟩)),
    fun hf => keep _ (a.top (((bit_or _ _ _).mp hf).resolve_right h)),a.avoid⟩

end

/-! ## Search in three passes -/

section

def stow (w : ℕ) (s : Deck) : Deck :=
  let f := compress w s.live
  ⟨cached (fun i b => f (s.z i b)),fun i => f (s.ban i),fun d => f (s.need d),
    fun d => f (s.want d),fun d => f (s.more d), f s.live,f s.forced,f s.defer,
    fun i => f (s.lock i)⟩

lemma pending_stow {r p : ℕ} {s : Deck} {x c : Row} {π : Equiv.Perm D}
    (a : Pending s r x c p π) (w : ℕ) : ∃ j, Pending (stow w s) j x c p π := by
  obtain ⟨j,hj⟩ := compact w a.live
  refine ⟨j,a.hx,a.hc,?_,fun i hi => (a.hb i hi).imp_left (hj _).mpr,
    fun d hd => (hj _).mpr (a.hn d hd),(hj _).mpr a.live,
    fun h => (hj _).mpr (a.top ((hj _).mp h)),?_⟩
  · intro i d hd
    simp only [stow,cached_eq]
    exact (hj _).trans (a.hz i d hd)
  intro hd hl
  exact a.avoid ((hj _).mp hd) fun i hi => hl i ((hj _).mpr hi)

def unaccounted (s : Deck) : ℕ :=
  minus s.live s.defer ||| (s.live &&& anyD fun i =>
    s.lock i &&& (minus s.live s.forced ||| anyD fun j => if j = i then 0 else s.ban j))

lemma pending_unaccounted {r p : ℕ} {s : Deck} {x c : Row} {π : Equiv.Perm D}
    (a : Pending s r x c p π) : Pending {s with live := unaccounted s} r x c p π := by
  refine ⟨a.hx,a.hc,a.hz,a.hb,a.hn,?_,a.top,a.avoid⟩
  rw [unaccounted,bit_or,bit_minus,bit_and,bit_any]
  by_cases he : bit s.defer r
  · refine .inr ⟨a.live,?_⟩
    by_contra h
    apply a.avoid he
    intro i hi
    by_contra hn
    apply h
    refine ⟨i,(bit_and _ _ _).mpr ⟨hi,(bit_or _ _ _).mpr ?_⟩⟩
    by_cases hf : bit s.forced r
    · have he' : (π.symm high).val ≠ i.val :=
        fun eq => hn ((congrArg π (Fin.ext eq)).symm.trans (π.apply_symm_apply _))
      exact .inr ((bit_any _ _).mpr ⟨π.symm high,by rw [if_neg he']; exact a.top hf⟩)
    exact .inl ((bit_minus _ _ _).mpr ⟨a.live,hf⟩)
  exact .inl ⟨a.live,he⟩

def probe (n b : ℕ) (s : Deck) (flip : Bool) (hint : V) : Deck :=
  let z := fun i => if flip then 9-zig i else zig i
  let inv := fun i => if flip then zag (9-i) else zag i
  let m := choices (spanMask (widthAt n b)) (if flip then b else 26)
    (fun i d => tile n b (s.z (z i) d)) (fun i => tile n b (s.guardAt (z i)))
    (fun d => tile n b (s.want d)) (fun d => tile n b (s.more d)) hint
  prune n b s (fun i => m (inv i))

def finishProbe (n b : ℕ) (s : Deck) (data : ℕ) : ℕ :=
  minus s.live (solve n b s.z s.ban s.need s.want s.more data).1

lemma pending_finish {n b data r p : ℕ} {s : Deck} {x c : Row} {π : Equiv.Perm D}
    (a : Pending s r x c p π) (h : finishProbe n b s data = 0) : False := by
  exact a.hx.bad (trial_sound a.hc a.hz a.hb a.hn (bit_diff h a.live))

def haul (n b d : ℕ) (s : Deck) (data : ℕ) : ℕ :=
  let t := probe n b s true fun i => if i < b then lowTrial n b i else 0
  let k := countBits n t.live
  let h := advice k d data
  let u := probe k d (stow n t) false h.1
  let v := {u with live := unaccounted u}
  finishProbe (countBits k v.live) d (stow k v) h.2

lemma haul_ok {n b d data r p : ℕ} {s : Deck} {x c : Row} {π : Equiv.Perm D}
    (a : Pending s r x c p π) (h : haul n b d s data = 0) : False := by
  let t := probe n b s true fun i => if i < b then lowTrial n b i else 0
  have ht : Pending t r x c p π := pending_prune a
  obtain ⟨j,hj⟩ := pending_stow ht n
  let k := countBits n t.live
  let u := probe k d (stow n t) false (advice k d data).1
  have hu : Pending u j x c p π := pending_prune hj
  obtain ⟨l,hl⟩ := pending_stow (pending_unaccounted hu) k
  exact pending_finish hl h

end

/-! ## The remaining positions -/

section

/-- The list of positions left for the carry argument is untrusted.
Read successive gaps. Both omission and a spurious restriction on the
leading position are checked by the first part of the certificate. -/
def locate : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,v =>
    let b := if v.testBit 0 then (if v.testBit 1 then 16 else 8) else 4
    let t := v >>> (if b = 4 then 1 else 2)
    let gap := t &&& spanMask b
    (1 ||| ((locate i (t >>> b)) <<< 1)) <<< gap

structure Remnant where
  mask : ℕ
  lock : V

def decode (n count gaps pins : ℕ) : Remnant :=
  let m := locate count gaps
  let f := (readFork count pins).1
  ⟨m,fun i => backward (schedule n m) (f.place i)⟩

def deck (n h : ℕ) (g : Initial) (f : Remnant) : Deck :=
  let s := spanMask n
  let need := stronger n g
  let last := minus s (anyD fun d => minus (minus s (g.key d)) (need d))
  let want := fun d => if d = h then need d ||| last else need d
  let more := fun d => if d = h then minus last (g.key d) else 0
  ⟨g.z,singletonMask s g.z,need,want,more,s,0,f.mask,f.lock⟩

lemma route {n b d r data h : ℕ} {g : Initial} {f : Remnant}
    (hr : r < n) (a : Ordinary g r) (ok : haul n b d (deck n h g f) data = 0) :
    Deferred g f.mask f.lock r := by
  obtain ⟨x,c,p,e,t,π,hx,hc,hp,he,hz,hk⟩ := a
  have hu := (bit_mask _ _).mpr hr
  by_contra hn
  apply haul_ok (s := deck n h g f) (x := x) (c := c) (p := p) (π := π) (r := r) _ ok
  exact ⟨hx,hc,hz,protect_single hu hx.valid hc hz,stronger_need hr hx hc hp he hz hk,
    hu,fun h => False.elim (bit_zero r h),
    fun hm hl => hn ⟨hm,x,c,p,e,t,π,hx,hc,hp,he,hz,hk,hl⟩⟩

end

/-! ## Assignment tests within a branch -/

section

/-- First try a fixed set of permutations, then supply explicit search
hints on the remaining cases. A pair of different permutations may be
used to avoid zero at every possible leading position. -/
def thin (n b : ℕ) (g : Field) : Field :=
  let a := trial n b g.z (banTop g) g.demand g.demand (fun _ => 0)
    (fun i => if i < b then lowTrial n b i else 0)
  {g with on := minus g.on a}

lemma thin_sound {g : Field} (h : Trouble g) (n b : ℕ) : Trouble (thin n b g) := by
  obtain ⟨r,x,p,c,π,a⟩ := h
  refine ⟨r,x,p,c,π,?_,a.bad,a.binary,a.fits,a.locked,a.last,a.upper,a.lower,a.low,a.highNeed⟩
  exact (bit_minus _ _ _).mpr ⟨a.live,fun h => a.bad.bad
    (trial_sound a.binary a.fits a.protected a.needs h)⟩

def expandData (n m data : ℕ) :=
  let w := countBits n m
  backward (schedule n m) (data &&& spanMask w) ||| ((data >>> w) <<< n)

def pairTest (n b d : ℕ) (g : Field) (f : Fork) (data : ℕ) : ℕ × ℕ :=
  let p := solve n b g.z (fun i => minus (banTop g i) (f.place i)) g.demand g.demand
    (fun _ => 0) data
  let q := if f.sel = 0 then (0,p.2) else
    solve n d g.z f.place g.demand g.demand (fun _ => 0) (expandData n f.sel p.2)
  (minus g.on p.1 ||| minus f.sel q.1, q.2)

lemma pair_test_sound {n b d r p data : ℕ} {g : Field} {f : Fork}
    {x c : Row} {π : Equiv.Perm D} (a : Realizes g r x p c π) :
    bit (pairTest n b d g f data).1 r := by
  rw [pairTest]
  simp only [bit_or,bit_minus]
  by_cases he : ∃ i : D, π i = high ∧ bit (f.place i.val) r
  · obtain ⟨i,hi,hj⟩ := he
    have hs := ((bit_tag _ _ _ _).mp hj).1
    refine .inr ⟨hs,?_⟩
    rw [if_neg (show f.sel ≠ 0 from fun e => bit_zero r (e ▸ hs))]
    intro h
    exact a.bad.bad (solve_sound a.binary a.fits
      (fun j h => .inl (π.injective (hi.trans h.symm) ▸ hj)) a.needs h)
  have hnb : Protect (fun i => minus (banTop g i) (f.place i)) r x c π := by
    intro i hi
    exact (a.protected i hi).imp_left fun h => (bit_minus _ _ _).mpr
      ⟨h,fun h' => he ⟨i,hi,h'⟩⟩
  exact .inl ⟨a.live,fun h => a.bad.bad (solve_sound a.binary a.fits hnb a.needs h)⟩

def direction (n m data : ℕ) : Fork × ℕ :=
  let a := readFork (countBits n m) data
  (⟨m,fun i => backward (schedule n m) (a.1.addr i)⟩,a.2)

end

/-! ## Checking the tree -/

section

def narrow (n b : ℕ) (g : Field) :=
  thin (countBits n (viable g)) b (squeeze n (screen g))

lemma narrow_sound {g : Field} (h : Trouble g) (n b : ℕ) :
    Trouble (narrow n b g) := thin_sound (squeeze_sound n (screen_sound h)) _ _

/-- Breadth-first expansion. The rows which pass neither of the two
tests are precisely the rows whose children are examined next. -/
def hike (b d e : ℕ) : ℕ → ℕ → Field → ℕ → Bool
  | 0,_,g,_ => decide (g.on = 0)
  | depth+1,n,g,data =>
    let u := narrow n b g
    if u.on = 0 then true else
    let w := countBits n (viable g)
    let k := countBits w u.on
    let a := squeeze w u
    let f := readFork k data
    let tests := pairTest k d e a f.1 f.2
    let step := direction k tests.1 tests.2
    decide (spill w u.on = 0) &&
      (if tests.1 = 0 then true else hike b d e depth (10*k) (children k a step.1) step.2)

lemma hike_sound {b d e depth n : ℕ} {g : Field} {data : ℕ}
    (h : hike b d e depth n g data = true) : ¬Trouble g := by
  induction depth generalizing n g data with
  | zero =>
    rw [hike,decide_eq_true_eq] at h
    rintro ⟨r,x,p,c,π,hx⟩
    exact bit_zero r (h ▸ hx.live)
  | succ depth ih =>
    intro hg
    have hs := narrow_sound hg n b
    rw [hike] at h
    split at h
    · next h0 =>
      obtain ⟨r,x,p,c,π,hx⟩ := hs
      exact bit_zero r (h0 ▸ hx.live)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    let w := countBits n (viable g)
    let u := narrow n b g
    let k := countBits w u.on
    obtain ⟨r,x,p,c,π,hx⟩ := squeeze_sound w hs
    have hr : r < k := (bit_mask _ _).mp (bit_diff h.1 hx.live)
    let f := readFork k data
    have he := pair_test_sound (n := k) (b := d) (d := e) (f := f.1) (data := f.2) hx
    split at h
    · next eq => exact bit_zero r (eq ▸ he)
    apply ih h.2
    exact children_sound hx hr he

end

/-! ## Assembling the certificate -/

section

/-- A piece certifies a consecutive portion of the shape table. If
there were an obstruction, it would reach one of four prefix cases at
the very same index. -/
structure Piece (h start n : ℕ) where
  rows : ℕ → Field
  enterCase : ∀ r, r < n → start+r < 92378 → Ordinary (init 0 92378 h) (start+r) →
    ∃ i < 4, ∃ x p c π, Realizes (rows i) r x p c π

structure Ticket (h start n : ℕ) where
  count : ℕ
  gaps : ℕ
  pins : ℕ
  data : ℕ
  ok : haul n 5 5 (deck n h (init start n h) (decode n count gaps pins)) data = 0

def Ticket.piece {h start n : ℕ} (a : Ticket h start n) : Piece h start n where
  rows := let f := decode n a.count a.gaps a.pins
          regular n (init start n h) f.mask f.lock
  enterCase := by
    intro r hr hs h'
    obtain ⟨ha,x,c,p,e,t,π,hx,hc,hp,he,hz,hk,hl⟩ :=
      route hr (local_entry hr hs h') a.ok
    let s := 2*c high + t.toNat
    have := hc high
    have hs : s/2 = c high := by cases t <;> simp [s]; omega
    have ht : s%2 = 1 ↔ t = true := by cases t <;> simp [s]
    have hu : s < 4 := by cases t <;> simp [s] <;> omega
    exact ⟨s,hu,x,p,c,π,regular_case hr ha hx hc hp he hz hk hl hs ht⟩

def joinPieces {h start n m : ℕ} (a : Piece h start n) (b : Piece h (start+n) m) :
    Piece h start (n+m) where
  rows := fun i => combine (catBits n) (a.rows i) (b.rows i)
  enterCase := by
    intro r hr hs h'
    by_cases e : r < n
    · obtain ⟨i,hi,x,p,c,π,he⟩ := a.enterCase r e hs h'
      exact ⟨i,hi,x,p,c,π,he.left _ (bit_cat_l e)⟩
    have heq : start+n+(r-n) = start+r := by omega
    obtain ⟨i,hi,x,p,c,π,he⟩ := b.enterCase (r-n) (by omega) (by omega) (by rwa [heq])
    refine ⟨i,hi,x,p,c,π,?_⟩
    rw [show r = n+(r-n) by omega]
    exact he.right _ (fun _ _ => bit_cat_r _ _ _ _)

structure RangeCert (h start n : ℕ) where
  part : Piece h start n
  height : ℕ
  data : ℕ
  ok : hike 4 5 2 height (4*n) (gather n part.rows 4) data = true

lemma RangeCert.clear {h start n : ℕ} (a : RangeCert h start n) : Separate h start n := by
  intro r hr hs h'
  obtain ⟨i,hi,x,p,c,π,hx⟩ := a.part.enterCase r hr hs h'
  exact hike_sound a.ok ⟨_,x,p,c,π,gathered hr hx 4 hi⟩

structure Margin (h : ℕ) where
  height : ℕ
  data : ℕ
  ok : hike 4 5 2 height (4*92378) (specials 92378 h (init 0 92378 h)) data = true

lemma closeAll {h : ℕ} (e : Margin h) (blocks : Separate h 0 92378) : Clear h := by
  intro a ha
  have hrep : Represents a allWords := complete 9 10 a ha.1.zero ha.1.sorted ha.1.small
  obtain ⟨r,hr,hc,ht⟩ := hrep
  rw [word_count] at hr
  have h0 := init_sound (start := 0) (n := 92378) ha hr
    (by rw [zero_add]; exact hc) (by rw [zero_add]; exact ht)
  rcases root_split hr h0 with h|h
  · exact blocks r hr (by omega) (by rw [zero_add]; exact h)
  exact hike_sound e.ok h

end

/-! ### Residue 0 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_0 : Ticket 0 0 11547 :=
  ⟨542,
   0x30000005d00000010000000215400000c00000010118908462f0c410000048ed0284000000810b470845e00c452000000c0000000008001e34708d501c2c100066e582000a1e080a000000201a000003000000000000002000000000000000004000009e81c1608007258200106af07d2080e2000000000036bc4548de0080034ba300060808000010208420000000000060ac100086d788a99202000f8bc26001dd30006080800508000800000000000003eaee980003b260192af20000080077546ecac0419234a94288006000036b5a72f1f5784c007a2020000774c03254288000100066e0a603c2a37455021f54d540028a0110510200003e2f0a9f54d55a2814900061020000222709ba01a54d000030b80a4800348000400001840002000000805714288fa4334061e44d348803448917644011a4491b801000019a4cc5342000200002765403644d0000200006edeaa7d535568a0028a41154040000fb5e15741a28149008617202ee8c2a6804e6886d001401a40050000300b9c7759d154dda46502a2449ba7081401b40a0000805aa01350acad27091ae028138b00568202,
   0x3ffff001fffffff03ffffffff00003ff80000003f00000000000001f600000007c00000000006081c7ccb03080808b998a4f7c1fc180005800000000000000000000000000010000080000000000000000010400800080a0000001bd102c01197e7e180800000390000000018602f78c09bf980db5,
   0x6a3846010042c0c802aeb92cd47409dfe7bbaee2d4eddd06ffe616c49808e419360274f18502a9080a02b0225274ec00101c01cc7da9555ac36a6d02e2cb9fec200cb45f4e3fffffb3defdcdeffb9bfeffc3afff6ea7fba3efef8105d61b3e555dd000080001156501f768b751441c809f32c39706506e24febba51851d80280008000038010004018022000280800802000004004010280280010154a93a84050591a238442628df700a043889015a0107af615585dcdfe3dacf1b59004bc6f67bbd6b56fffa73fbdda2ff8faa78dd6f7c180a95681d149007c03bd84a03615f3b08ca5cb3696408c28756b5e305835279a406881f1eb81235c6e3faa8d42c60a04ca6c5821b57f040980801630480800819d5441408220184640004c88802400011242802018001002a0000851b53902511aee01000100a0090ee55480d708480559543023800602a06d410a100c4443309139811014c0432cf880300e204b048198a3e151f6a797e7a3dc380f82ec0c0452c3c2d6d88fc1bb2d1972369fdff9680f3a9f1c41ec45faa0279d4b16fff8797bf0cf7bee3ffcc9d23001d000c0170000a4400a008080440000045bac22001a60018000004f50000020000191fc145d2834600aa76c010401406966069c13b823fffe840f20400ad8ea0ec10fbcc240191ec1007a40240003a8ec4009908990100a818ffc1383567de00a5cf177e3b3f32c3a02042000e82080103c2e00148020c838800ba0752408a0a03069fc0cc022348c000cd032948100cae250d780420000ef013f6705209720410f60f8288f20004004bd080c0028e009634059fd1d1421c0c08e10dbe10299248d82b424120819d06441a038dec91001600f79584402808c009161968800003f84b6c6a00080c00,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_1 : Ticket 0 11547 11547 :=
  ⟨693,
   0x5118224886400000000001800000000000000002c050d1b4160084210280002b1f082013d24c090215465700610000000002200000000000000008102a3a47d6c728c300000000140000000000000040754ce3d45d60880010c000040010020004e4c44c11806100865005e1108062b4020800000460100400000000000362a2800befa0c00000ce48faa2201758200000000080000000000000001033103ea8a91a001100008002004003ca948f20518ca0094bea0580124603b42c1840001860100000000000078892f8bea948075048ca009f94048d134046a786700d021440c180000000000066a026434ba0100fab10568b46000000000000000794c23145831800008023f48402000340403010040000200040a4a00011980000416026093c1014000000329af081f101d2c1000a0684050000000000000010000000000000000040066207c409480750210620040001f96451c011a9e19881874600816010000000000000146d90412c889a027ba66a449324c0160040000000000003e97d4dd1640000800434dd39451000c01010d501001080000808528002000013412aa3425028e899414407937b26019e5a16322194000040f748f298e115400301d951ba2a8100000092a84410a2020000019a76bbba00040784084d408cb50021a23680000085520000001f5524005240000042a90000000001aa4,
   0x3af3ffbf9e3fdfffffffffffffffffe286002030e0100003efffcbff3fffc143000018700800000000073fefffe75e8537f3c29c1c1e00000000800003680000022000000b8c001e7000000000c00000000040000480c7e0100020084f000000c0001b80f000001870000000000000001002270000200800000010e0fc08bf18c1c0a808e39800010fb813dc2,
   0x1f3e93df197f80000200a18438182042cfe3f3b8f6d40a20dc4d407fa3a018a1d90be70f0cf6235b0ef645cd5484fbb03840884405092102000200804024210a00000050000007a28810a404a194f3884a13000c08a07443021612824319a681688f9bf0c19c7ef2d872ff5db105de2cedef904e20444e13e198ca35aa981422686203308409616c0903b19288c03eba5328c0a588c442bf768a22e8b30672010c82000203154000280628500c81482a9023704028310348b0112000d0e882080998174044605c80930980100000707e0021c81426a0e41f519e61cb8e04c109d3c5d8d03227cb4018c14418ff8f83c087315fffffdffffeffbd7ffffedffd57e7ddfd7ddfdf7c5f7feffcf7fefffffffce9fffcfefffeffffffbffdf5a3ffffffdbd001044fbc6a8a5f5cf5fd9bf29500000002002408208050380802a414560a1001fcf6bfe9477c36bdfdc81021bfb030de60c296fc141a521be1039df405bb5cb4a1f74280643fcf3bb7d459a76a435fa7080d6b0ae9edfe68160001602050420100084006a02800000081104040000804a0080000000220000030841002002008008010270010388390820001000044802000402800000583851811344118021404ea180c7d100a42c63314545b02cee8a5081022402141ec21a8093a0c5a6140ab1b2ca46f268f508c80a0b2000452e3806410c10f0698d08e9d34aeffbc2652a98f725f8c97c6fdff6cc81fe3377f5cfc51c4bfbffa39eecef2bf75db5ddb9e9f7f807522585a1b7c6dfefafea7baf3ddfade52d61c81c41b20801144f00b40693f90ab9b8252d8d06c1a4825b68142a006e34651d5196ba81856e6490f151cc8a241f400730e8c00650c5f247000575d0361230e1205448d9a7a103d463bfeec276c783da4112ddda2b00163d91012d2b113a441109aeced98322d0d76eb26dfffc90c682199ef4923e10feeec003d02200ce400924518c904b830143800af1ccd8438220db1d50040000e05090c21c000002051004c880b3013740ea0000482644958001404004820ad243d029d800cb504620a9a13490690d003a1d180000011ea6008200e404006000c08014402c98008402822431f5b0694d0079d4000624000000109500069d0143201004a00009123518002dce00044cf00595a8284000100ff000678102f63c3b93c00f67bf7cd2eb01e1267f4baaaf4b0923540200060001200c0000000e9b7bce9d899cc56f57687eb7111d305184042c91ea986fcbaf1600597a9e76c3d583cbb5a183505cfa844835e79e7cdae14a3613328c5855221571658025862b1420fd00b2fc11fea769a4aacb61012f90010551d813ee59cba860f60096c20af85c3bd758c5331fdee8f1c296314aa95dc3946935bec5fdf638033dd8f78e24c7370070001d8bb9d33c0506810a347572d82d91ebd2adcf00b00001711a2dd83102940fc28038000e12e4072678e3c003af7fdff4fef78fa935fe322ed80586006fff6d716bbae0171ebb87a1c200280026e244701dc63118302c263cdb30afe688561dc5beb057001e2800c7f320dc72f52d62970849fe0a5715ff799086bdc00f4062606b5ff37f9fa5f40007d669cd0bbc9bc05ffdbdf81fc06011154b0003c067e88102021a98e8e900000040001036904006100004c0100110000208fec00865033e79e887ea2000901b65fe2194a3c967f19061ec411426fc0180f0c9f9fa2038051d6000001cccf38cd6e008843bf1801b948065828022c003bff7fa03ffe062db0847f8443001897fcf92070b802c34b5dfbf581f20a0083039b0c0401bddd7720045552f09928958c40a0582012004a79f80b1ffde3993647000ffc887b11c11dfa403f86635ff5f307085030048000101020e00063f3e64180198940125c11a4cac6dfe3c7fe4d81228022c0949007c00033002,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_2 : Ticket 0 23094 11547 :=
  ⟨604,
   0x1c8a8822000c1090d1d68604b82608c810040321400000000088010000000000301824000194c8500800120400000000119afb20033c903e25a884900000140c0000000000032d90b4040a9496b36f84248000f00000000003eaf8b52988045000000000000004b045100000100400008002120000c830000000000180030000008001d539514002b459a30420882c1001a2bca671e201758200000000080000000000000c0cd5f5454a190086001d1325258838c88845600d021440002860000000000024ad0f28faa52022650ebc3049b2000306000000000007aadea6228800000800b4608500000284908006210001000010008020000080001fae28d30491a80a39fedba28800000bedaf45150000019ed38455000c000888c810011002100ca500040001f4e620067a060925511c2080c00000eea92c028a00000010a280000000049c8000000428a000000000000001045000000080000000008c2a8002311c808a40500802000000000518c052428908c01500471aa2288026e88100040740c0000c62000010000000000014422da229255000513000033000200000000090051e8a2030814000400084023800018552d60824048104029298245849,
   0xe7f9dbffff47eb3eab0dfb5dffdedf7effdfff001e300c480001702982a9e4094400424102004001fffc600810000200430153c812880084820400800000073fd1dfebee3f79ec9f9fb82035cde40f81f80bff787c7bc0000040000203000084c000400780fd07f0210d7814000000205bbc000094d000603f0c6dc1180101e145c7f2601bd93ffc37fc05ff0200000004000000000000000001c8800ec00,
   0x47856c0c01812020630aa587346735ceeda7e0302325a34c0756079626f713f1bf085eb39ff3cdf0d1faed2b7a4010000a002002188a04080201002b02000a2400851009901010860000a0049684100210e1098181021a56815189a00a1118587322ddf3e6013618067088c73483388804256ed8c577c587d8d265ffe664edce987f7f0dd8eff58abe985f8daedb7277ec6f1d3790650d1abc5b0f31da36820822d0c09e4e307641cba202df8d156241e10fce6d4857102b400151109239d6ae03985a0ce3b380b3076da171728e288c3fa05a60495c101924c90840041a3202904a820c14001c301083c1408b15d4a90485004001a006a70800000210881441022229820280800e0000200a00942c334061708060028083608581029335e34098009c43160b4d085222123193fd00289468020e2b1aba89e14bb002408450223300e1500000ee04030120f30352b828040007d554209bffffff6d3dffeddfdfad3fffdffffdfff9ff7ffdffafbf33ff7fefffff7fffffefbfffffffffffdff7fff7fffaffffe0dfe7effffdfffff7fffffd70efffd7effffafefff77f0355e19f382010191020c14004045208ba7083fdfab0ffe2efbc050057d14fca78b5ef8d4fefded3689f51588851f0a3842a46fc0fdf8c5fe5b49be997ad18240708880008428a02001800240010002008000000028000250000000008403001808400803008003029100000000240000400400004701802000082208b29c2049c008408d080829010100108400050ba0454920821032802d040304422620a24a056466c066d644d6050a0529a876aaef15ecbfbaf317fbfeeffffbf7afbff7f785fd2fd35ff7c2fd75f6fbffff6b7a160bed5b6ecc2a1f83e1fc4afffb77e050d726f6b282448ae1144cb24b4313006768cae0222081e8740cac3ed239b8e5a8b958bd1b1750e2b0d0d9d5c3c0165921469986504ba03504ab30efec1984c4c9db48efa1ca22b988912844d81bfc2e421040c696ca150189ae096b0f151e4008714076fc4bf170d048d7895d81f9b41894207a0684404b04452a000800089ac05d504042c0a24088214414e804aa8541160302583a00012d9401c0bcc15100214138900468fa0280cf439110000a20288800948020610040c0928a4044aa0840369023010380cc2127010194a382e20e011001420cd830aa038025221e9b2010001c8002120604e115000060a86181151100f16a4001002140494c5601028816044041a4140829103a08457ec87e95aba033700101edce55b7fdfda7efc909a1a9bf64330df3fd9abffdc849278da203e38d3d01e9653c3804c6cfd056f00401f881ea8102f6e51290fd6c8e187bdf2797e3bd2bad03680ba4018844c7fdf0c21509c65bc50257bc2d7a578ab9a0d1d9648112e4661211fbaf94101d5019a87fd499fff178ff6a8f12bd3ac4747fde8fcb641b262db3834101848c8990c25903de21bee3800001f7414dead7208e51f45f72be9fc9806c600088d928f7fe422275c73661407a0410500142753b01801e1f9ee1e1a07323812fc7972af9618040082fdf61ff9e095e7805e8800035de3f3060161777fcf8050000a63ea5701100ecfb5ef6e39c13c199d005a43216024127a00207429b6e588024899000ff66259379ca42e699c037efbb3b7d5803b802208a89ca8502a9ff014209b40906399a47f00000008a06ee00a10d9d33288424080921b11dbc9080282ebe5e36d5cb6101fc10039e0089c0f94c78fbefb5f4440614dff8222b0dcf2f2c6b020c3005000920803c1c887f0600c40dfffba0067b1c17e058bdf7a82013fcbe87fffde54df14706fdc44910c102b008018405c800000243048404000f5da1098a0ff019122480e830000fc1951d920d0314e8dd803af0f8002461ed0d887be9a611e42317f001f808160101e301f82891ff84c0288960380c8afffc0079caf8001c00002398600010090824310b4000000030458176d0d04880607810421080ddb08000020002,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_3 : Ticket 0 34641 11548 :=
  ⟨622,
   0x204060001e0131d00003d7e800f680b944042010c00000234040008000100400004300c02000020000029511b6253c40015c228805270445174c0119803400000b8210008301c030040008c000008002b51069501b460481e11852d080060000029108c11617bc36a0008000002a862084124475120c00000e0005e8000013000100020000600000000000000020000100000000089440013c02198cbc30000078048b124000001abd4807c4493640000924020c081042000440000002804df06837ac8022aa5800800500000014030f97a0001c000000573b20001c13189002001a440210800100602000000000004030004000000000dce438466af89e2569000001800000002ae1e047d900007f5a1450001618911100908ac1120232140000000008801800000000242028fb8a90021cad016434b18082260a80114000004e020000000003c29496ae69224244000082000000001f580d228830a00000000062031c14449100000080072000000400000600000101e9630020005e5c46573485194183000000000d009160c180000000048954e006113023b501f41161781c849442008002000000005009a64c0b41b9445194800000c000000014036790027000000008,
   0xf9fffffffffffffffffff83ffffffffdffbfdffbf801800000001cff1fbfefdff000005c0180000000002bc10040087e72007d0000b00000000000000000080000000910008001c118000000040000000f1d0000010c9fc00017000600008200000008000000781f0000002200000,
   0xe2f2c00014d870009f6f7d46018428e3ef5ad0f7c17caa9980010000d20405c00d12a001045d8a424a42608cb2451b8fc284e78ebab3d21617581020d030607a02807403c148ab32d72b016b9f4a81264c180144c00a2004048c9060400029048010555605004092f80c0803381813510a01003c5467fffffffffdfefbf7fffffffffffffffbffd6fe02006f331beafa5b7796600000200000080400360033218320819002307ff3b3be37fe9f3350e02c8407a5aa8098b1d528c4bc0cc54fd51092bdb7e3dacff0fcca7f7092a13a5eaad223cc7fdb86333adfba5cd2e91000140010410000825898111000534802108e881a804d0440c40010000200010201001001010808230001500200a0100800011c55608040040000000f607848e0189a3904105b205d0db70c7c4c86e0c0c069be04588a293cc1c420a036404c51c56124d0cf2002017a3d5115204dd3883f03103ec804283619d8b3e67ccca8fd78889b74c10b1a7d1704726e8602c62fbec0ff9aaece5bcbeb25ee70777adffde67befbfd13c177b09aff080d01debd84f3b6ef221120d0a8243e0f0c06c6f21dc14d54ea1288184dd81a67be12a2e00f697109ac1b991d845f68d665d05dda85d8d6308158089de2afe612b12c34cd45bd41dcca98421b0aae6801d0480258f7c5609486b1809d756de407cf4401a6e37018506e93d3a5524720003deb85cd8a296b493461ff38805504a0e8012a91195e2baea00e12ea446417b3c64580d0112221d1b0480004807fc22c0841034000485006a0000000000920b01101474d6302302c1169029e2c40806551401c0b29604182c6202201c8200889440222bc020022cf9008980025400009ce801050809427401810c021032c1648801a908000110000819f00d386000211468636198002ce801a1223d0da80c40034bdce63a9245c402655f3a81e2c15f050bf035a339ad22b00041e80f881701003a120005006084000000000ce33ae44ee7e3fbeb0019fe9b29739eb5fcb77b41592db41830138d41605340c081832f902477cf5eff6dcfc34b691971c401874a016932053afa77f658f8d9e23b37e3a2031ef20200213021e00a7124d38c4bb36cf590d39e1f5dffe483e5e07662740840c818482c0802141223850b8fbddb4f65e3e000f000420023625f1c20d18acc56674a145b871b7e8244bfe07ba3b3102030bfed605ab5feb3bf9f810b051dbe777defaf7a7ffa3802fa9ff7fff7fecfe01fffbf07e2020000002cc481847bfb2338086ec7815a25ffe67206f400e828162f995d759d6d33e29f17d06bf9b7e07809ec2b3f813dc07fa604f819f02196518eda0ffffe37836c27c21f0000000bd3e7f3d7f6731fd52bb5fff1641801db19fc41646e785871522921bb0335fb4eb097e62dfef71cc8600801b38f791289bf0b648bf9043afacb0939e053002133ca40bdc9fdfed107e01ffef87ff468059fdd9d803fb000010c840500169ddf989a002c0c9880021c084a88418100c7abbd41c029f02bad38033d80b849d9c0bfce810090131ffa908d08bc82203,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_4 : Ticket 0 46189 11547 :=
  ⟨490,
   0x2024010000500e168016bc512449e000000000490080003317d5f17e5f1bc4000005a20000001dd0139c0000822000007e4e10092000004118800080c068511440001000800001000000800018000004023525525a164a00000ca642804003040000000010039bfe2fa92a24800000b003000001b8e350139c000780600040363804902880794e11440020002300d0384004088600002000060010000080cc5f5422a0365f57d6d90092c01b0c432809908149078021000602800300073bca5c011115608860214c020000682000979c280000000021250000000004174000000000000100c268000000000008435840820c481624ed8551099201088c38a32a8492354d948a1364c4100007028201080100401004ac000200086846a2cf422610028804400804210510008000b4c6f95dd319874a422f00800004b30343e4d4500144424c144ed0000268ba41140200800000000004001980100000080010000008040004000002100400000044620010bc4d,
   0x7ff0ff83ffbf8fe3fffe1ff7bffffffff8003800f007c0040701c0001e0084000000007fff800f007c0000701c0001e0084000000000001be0f597ffcb8f81c777dfb2843607803dbffc002c0047c0600703dff3e7fc031800000c0000005deffbff0310857ff0dfff33fc2fff005c0600000001000000003908000a404c002000000000000000,
   0xd481905e393fddf7639878c956e5be435ce096f1c7fdbfeca7340884a00e0001400400c802000830000108223112085a0c90a00d02522a852c5a880600c8365e59026cf25eda90bd7b47269dd58df23bfc2f998c59b73782979958846f72c008c001468403900718819b5713604f44118e18e2e194a1548cb5e973c9d960d106ef904d03c20c48a1101002a000022b20258222aa4f67808a30000001da80e4296a84011f0125400000240e81f05188d533b91841dad0030a8040a4fea0a0c3fabb40a10fbd10002cce1abfde0b4abc19760913a05a086708030b59979dfffefbffd7ffffffffffafdd9dfadfefffe7fdeed7ff9febaffbfdf7ffffbfefffdfffefde7ffb7f7fffffeefffffd7feff8ef000003401004888264a37bd7fd9bcc808aa03593cc1d4fc67c36c1127b42e992e1bcb878d6bc03c580020120010003000000002000100080102020040012001000004070052080001000400060010000200002188041828268122c06d7880a819098c38430945329a2464c01100549948442c4030804a93544c0100c8d4813bfcf1ffcb9fff96fd7f3faff3f938b06e3b1943fe85c9fff77ed5b3559deaee799ffcf75989cf3f1bacbf63a07e43262b930b2101b098132ec758014910e001a4591d0749758d10c01c603426ec94711222045ff101368a8110b0d762d83b981430ce417aa1022b0ca42b04d237dfc11ca96c4ce5a904254057ec62422eed891a02306c6837006422d034c40140085a4b10b86390c000064d0b0058610109508210a2005003e2a580ec2b1389892000c0602084023c08905420a781b261560901520a0a53ad5a8221ed0320022b148188b807c14052102610d8602a300005820060010080410483419888854818025dc82853099688a0710742cb1806ef5f76945da9c5a7b2ea398d78b80c808d7bf7c6b63e0ab54cc299871f01d80f07c592a439f1148027041620b3b8fa803dfa3a640b36e38efe08d2b827654b5d955b8fb35acf3ef4efdbb5a48d114c1e770958cd00cf04021a3c1281e2e1ef74eb7e1daaeb2360c53c82c08406a82c9c4e9bc842582f20881cdf8fbc8b9460080407a3e32efd76a021405d634fb0f3bdfe3c019f9c161237d005998db6ff7cb49101a060c397dfc91402d1df7ded7be2f02dfef0bcc918200691b25a0021c8147ca81488a01ce6e3fde8020102c30a00a131dff7fd3083d967d3fc10101a426c3729cc482c80bc807c2e406c00b814200855b7f100121c520220099778c03e6e058488353401949b5f0098017f140002b802adaba40384600241997143721b3eeaec8839e6842e031a148020564ff5d1e1383fa84405464090501810200af2011ef0804310134017a10001867bd941fe7f9738104600000c00405e00303bfc010000209f630047d2000000020608889c420109c9a00001400200008082050092c72010020c4ad02d08011100c8881261080c0505c15f184fefc7fd20005f20804001012608407758da5,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_5 : Ticket 0 57736 11547 :=
  ⟨370,
   0x5ba289a0000055300c6e2e82401b7d9c8e222c11610fa5cb0000000040b224180001000300000000000000000400180000a35000a6e2000a362067b8e8855009c0000552000b5f186401a4003618da0a71226bf2000881218003010000000000000000401800008000295d79c5080000e9ff4a3a6e808d2210a0000000000100c8000400000733017bc911240000000012402000000806bf00000168c000002122b100002098009200230000b004d009a00000200000a0000000000000010000000021a49062440013c24f441139a66d38248000078048b124000001aaa4492004c68b2248a20368c01a446050102388400004f700b39c74619628400005436c6840014f0b5a48088a62f3aa0041608901190a0000000000100c8000800009bf8d275d,
   0x207f3be5f3fbef7fff03fec7fc89f3f0188341808210001f8027006ec17e0300682010420003f000000dd8103f9e4e17734e42667efa7ffe44ffc0e27f80b000000000fc060307000011603300026d005a81df0eff0fc3f82080094000627fc000c080d39d800001,
   0x4d9b7002700000108181e01fe67cc7fc82be12010def3063ff760207b339c7067894c7e0d932082800100000810031142804c00001080014001000184006004402021a02067f84678432c6e5e9e80850210e5d853040b6141a04690c2402441151940366845ebd71a4ee0adc1bddbf38c589eb3efc24af9d6e1260af93b5c71d2f7f6d031e81012506651cca89490025ab7e2d49f0056400c1837437408451007a5ca102a01e93f9e0903aefbacd464a419a490d0cd098640c81e850563806134c200e0080176012720c0b05024038120520982205c40280030200008a311011f04251c44120d4a2b818da4417280005048008a40385028c100008a5b5c960f42c003101c330a2ad9a270e1e709290c11a1900100688e98392a66b04d074121044d3042bc400b34c4059a200874358640a1990a8c5f000f25f7fcbffebffffbfcff87eefff9bafffff7beffabff7fff7ffdffffffdffffff7fffffffffeefffffff9feecfbfbdff1ffffffefddfffff7fe5ffffffdf7ebfffffffb77c21c195af64200004a0a0001b41c2a20449fd2f8f94f46e800144988ac4037c079ae043ea72ffd963eda8cad001b09e44ddcfe2f3b285a0006000080202600b08000020004400005000100020002120080048800001080001001041002300804000080000081b21912df00b6524284c91000940c09006a48032440a01105180540015084d5b1a0b045e2406000000470b810020e003b7b5bc8ba62e87f9ecdb539c9fdbd9fe544ffb7efdffffecde6effdff4ed2b03dce6e414eb2defefc7bd3f3366071f7c50f9d46138da4cbdd900021299aa0c2b418db3a486018c8822d80400119f60060c99016482feb870d80e74080f6730036143320c9c08a2bab128601fc11430068cc599040b8d828b2108ff4eb104418f15398c38f850c82abcf004c08858e0050107240ab10327481190502a30082d0489031108882e2d41038008000800113834302871212300c860839200c219102e6a4d0205a07014100a8a723253846511b0c832331d88490410cd854035388905ac10fe3506910038522e902a00e4068411081020512642222216cc14015804e1350c84408140802105242109f00240004a000028004c4101364491a380629fdabdf0d6babfaabf6bea374784c68d2f7041006fbd4c843b51ff2f42403e95fe7c795c1d7af1efff9b902bc7ce81acdedd91a0210086f8c26fa24cda3cb1d1ce8ff4d5c3383a2eac0f5e73561801107f1e9e37553ba5f7c0657ef5afa5fc99458901074140deb6ee3a3df3fdf9ed42c09dbe78572aa74d79d3e479a2ecfb401f4df956543301000074a7277eed1dfd519c75b819c6edffc06a2403a3208680a37ec2a0bbaa2a04181f8386fdfbbf975fe2edb0062bc33fc0c00000a1c0e292ac353b7261110a01d10017b92b00b7510108eca05fc89010821133359888021eaa7dbb04845fae41acdf9849301211dee497e38539802091017c5fa7cbff1e04512cc5bba1ffefa5d130001862fbf785bddfc1e1cf76bffae0ff145f5098ef341000e06f34c77e73012200325dcb6c3ef4d1846b80d1903be381760796009b0a7a70a084142a4d8080281010fc70060910dca06dc5934a00cf3408040c080a5010300340097e4200219a0edf9ca1104f48e01a035fffbc478f81f6600006ca8115013a7b5d66504bf5380c8005f8303481f00280194950ebda217bd97752a028cc2ce4f72cf42f50bf6183057ac104211a28826fb0a116c85e6e997bf34f84694280cf4e3b9aaff94c009b8c1a3d0a557e1049e091fbd6ac3df73,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_6 : Ticket 0 69283 11547 :=
  ⟨343,
   0x850000004038f8000f840448b26060068710897051000000000404380720000008000000000000000000000010000023d777610149f41105ad5844d0000010b2027b80cce21644e00003280d8601b7791c46d01b481a446480000000818702000c000000000000000010006000002739806e700d2001b0c710101ed045843e9b20008716188402000000000000000080400003a380bd6030540000000000201940017fc79d500000000012944d380000021544184000008a00006100000170000000200000067203078e3010b2620802200441340220006931644c22865400a47d8b0c8688a2489050800a0080e05802008000000000080e00409240543100a3e00192cc20120e1080430000008dc01005b3,
   0x187607ffffffffffe789ffff9fffffffe000fffff0feffffffff02000fd8000600000021403e007f80400000401f878000080002c01c0000000010002783aa00000002c7000,
   0x13701008006124fe3b6fe6944822ba1f66b4fe2ef62ea4a2000003002920046411817400c6a160542586809089277a4168329334154e7c542420b5a11d3287d0a8160418623425c014600731040a911004009063c20480200800004615a82e40060201b807643a02080200805dccf45db1ffeffffffbfffff7fffbfffffffed7ff93fb5dbf6c159000141005809008ed7cbedfc896640cd5b6664f8ab7803775b99f11591b52008a03804400040002080010090910004900020821200502000466000028020100041020840810a16518828442300250182a51247a00d624e844238b40e0a60628460384832c442980c995383fffd35af5eb17eb7df2bcf9a5df7fbffd5b2b71ffdb97e3e3347ae75f6f65a27378eca6df6039884516b036508b8e13450489f51c1a7bd430c32f74817fef0a16f71082120d20d8820a04a261d4f5ffad05e64c9c34826ff7a91cfda08fdafc22116db030a28135156dc7d619212441256b5410aaa96a08840056029d1c12fce40470541842020018d10062610069373d2009290409c23001bd2086801000c0a5501340041162d52603c06e84e03242008000d1030790421c058090204030088244be10011067400030220862e210c105048dcf2000a0303c000020916a6014885240695f792dc178f5318e63a5f6fd654dfcc1e01211fb3701070eb06c60047ddd8cffe6826658e7a87f1a56c86091fc5724e5ee601fbe4ade0c131702417ac477259eeee8f0e1c87a75b2bfb150940ba3fef37f0a60eb666003e499c88336fee16f71f54d7d052f90f301efceff5befa9d6c82054a3afef08248a54393f93ad4eec159dc98029001070b5bc14205c3ff9d98e4efb0b6f3f3f7aff9c60063ad725e0000001c75163003ffffcb4547ad7a9cfbadcfd8cace06f7070e54b757b101ed8010733dfee775c1eb8c85dce449094b7d608fd8b3f6a6cb8f03511ffadc2e72de017ab000001b7eedb2c0cffd9195f97bd3452a51056790290b9bdddff5d2d5ced156e5ffc980001fe26c456dfb8bcc7ff80015f463f22d3001fe034201bff7d08602b00049db2779a6419004c80001cbe900e160fc54009038491dd97b8a6b866939ff2401320028a158ece18e010050222077b4443440bf3296e20770017115620408199e,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t0_7 : Ticket 0 80830 11548 :=
  ⟨415,
   0x11c912650f20b2444abeaec95a469286011a021808018ca2340250000001026c8000157ec921503e980e518a0410000000022400377b840000046fe24080800029d00bb04012d850d260952000000225c3100002000128100004a903401080020200000000000000000104000014b6c20000011a038188c0000051b068296b042c898248002204c0108c0848024a0ca1000030106000000000000000008a0000e2e00148c046b13061809a0234921346d1010016840000000000200920022df43c902ae98827028411000000000104de368cc99b08418600000112aea992c1350c00004080b96021620200d004d00000000001000060340002c000002000000000000000000000000200000027ac81110000107501c4d400148fbd694046e04d1941000ac0200000000000802480070350151e489b2401900a100600000000041340403,
   0x3fffffffffffffffffe00003ffffffffffe7f0fffe00000000000ed80d80000001d830040e1e00000000000000000301f8200c1600003e671000779c00db00f000000000000000000110000004e9800,
   0x400ebd411a26cd1b0084c05124c52452796a50796bf2e17804503662750385c6433804004c82280028018d228785da0826050106b07f3f13ff7f3fbfffff7fdf80007c45f8f44e8e3009010804284010358c58651027a05f2f6ef26fbe7973a302664b21018e08d31e261324e8e71cf385646dee27789a33bf62cdd672d18573abc5c8bbb4cd00780050000002081ac01800000060004010010f85020108000010840050000100c000844081802028f00020020a0a06ac048db554180000e720d080812040d689327078228d8206c40b200001a4403a0150011a2421500281a0f4dda713fb525ef400de49999faf4f1f6d7f2904ffcc1f8d7679d90b8447f7baeb1404efcfd4f7e3dfafdc7e5cc00e25f4951ee9e8120250449936ac0a0814e68a00967f24690055000811e40024500a8054c5df84a8f04a8589be94210a48d18b0c08845127354748946501180175ee000bf48203cc8a75e0ab8090346f1b1528e6730c02c1752226818060120102df8980bd82000c8000004a0086224251a01a54cda49b0020640607c0c54e06a243c12420e77960a2d20789c5501056600b004003001100104700d2450400610e40302e52abed8bad96069022b201028a2202be04c5fee0201d0722425f40888ed8c0c80c69480026a84b50805080821045000cac87034f9e77361a80126fb083cb099c3d319c112059400b3517c139c03325482a97be709e94bd180ac055911822eba780480160240ee39efe3577fe9063d9908ee460101df837073e55be4254a898ad875ba1201a77b30958241a0500054010ad2525874c92019d49dcf445bb8fc0d2d088055ff3b64ffffffc6ff84b9d8eb11793330a19812811c4200008000043c14000042c8108810045958089868182228a32200184c1f101d0d4609318248363f776000f75200c36185d3c50ef07033fc0000686fb0fc48aa277b3b6c1e0030000d2c409c08281a1605be70e3ebddf5b8b96e1f15ffdec3e741a4f9dbc1efc0008a0bf3340c8e02f7d3ab2f79edfb84815a2269d29f37df6940af3e57b2cb7a5e1c1e7ef782176c0070ef16bfdb9e81fb1f97ff73dfbe3df7e016f977b6f3b0e8b3fc01ff7ef8b7bf2d4ffe07bfbffd7fb9b7672600879ff0ff000000016f7c92b445dc85f065ef61766eca9ffd3ccb9cf7f187b5e64f39800f0b40e013fff2865f1bf4207bc1056fb19c7407fd8f391bbb007ee2ff8,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a0_0 : RangeCert 0 0 23094 :=
  ⟨(joinPieces t0_0.piece t0_1.piece), 3,
   0x707e3c12c0e0062393ffd7e08000000000000080c6f800063f1e00067fb17ffe03b480000000008000008060500000000003ffffc604425bcc541780160a1f82002000008f2f00c4b8e6394f6dfab357907d15eb8a7616a63e251c871400082043842be0200084600000008010000001200000000420090061000c08ec00500001a0022340aa04000022100d0d2f322174005e4ae27f719bfdcf78b9899c237b549b8efd5e0cf129396f0c031400c78c4d3fb28fbfa5e1ec1ce12a99f022fb044b2b108c72078437c8a9d158886585ca9fa68cae62c39d6f75c5dcd7ec00011fcc18e9bc81317bc0000020d410001044280200041f3104080a124d48c214047beadecf0fedec8bf857e5ff8c0aaaa0c5303810042e2269619f2060d9ae9014440c72121c94d68b04796a4558500404d815cf42195a148948c1647d274129009bbfc6ce4042447920c0898122101435c0054084409000240890090080c0080010000420400a07a811400209e7080612c9a019b8278446800110200140810995812240181510410116012004a70010881234de00c081159d500401481881f00d582d0a510451194c20051a5b28842d8969500a025f822e45c20456c48934c600cc3021c402d501f06921067014c840f4310dc2221c49e009908008c78bf305d697c0fffaffeefd39f548c5bbd8d21c0d45fff7ee5322c502210d83624283f545ecb4d85b080b083ae43679a365e825788821bb77108f701b0b9ba17e86d1c637304b5582e318c20569620366828cfb6221051105027990561541796819e1008ae0185784800d6d408b00a840c29011202a64180202d8d112d69103027cc188488406ebc2ec8546862c205622860ab00412080207dd21804781632a409e49e948109d040a381114063024c2d488c12040041310836b98240c00099ec84703b63639fd23cacc38839883040c566400000802104808440002000000212c022902170c40680020000580007433e06c243091c46043261ff201d068002c8edca584580454400c4802018200a5a710de15829426c488081641c608c80142a922108305e8b7640240103102092201004804c4000748409c0040010104801300003c8000400800c4504a008034002000000c1210c904001421608044005144050002d028382000a181021800000900802004652440a0051000828200340647e25ac269930ba81759a6439f6a056001617808cdff3a6d8ea74cf4fe400985cfe07f049366fbbf8f6ff6aef430ab3c3416662b48d7407981302e09b83a7fad148040a44f92a930000cc263e0d9f4370186828832d32d1f85d7079d66bb9f4cf0b0648272841230677238420210b1346d45dbcdfbefd8860b5c063e8b83c7524c6e43adf791055140b0720bfb1e718f5c4f782af331e28f019f6831e7d3f6d42189693fd8c56d9d38b3ed77df5df524fab000400007f2f00600400b8000000171fdd7b61ae6fee80affc3a8fe800c1fe00080002000040c0160384000101651ef7fbf365d05ee635cb100fffdda96d9db88003cfbff7c4010000800387c007835ff9f5f9b2a0ee79de07f5fd2f6132f03ffdebc780003a5e4d0f5173ff5a733cffe397beff7d3de77bf6f8077bbf3e6e674d9f7f02ef13b621bd99e9ef6fde743f9f4acff1fff767014efac9155fdaf017b55e07ceeefbb2bd73bcfbf15fbbc076d5efbe401b6d750e9ded9a33fec4fb97e057f76e00019c940f830f203fc44ca12215c380638b3488673de57ebc8f6a7945181202001c040751bf5400007800800076f1d04020ac111ff7fccffdce7cf1359dfa57fa7defefb7ceff3bbfffe3dfffca40fc9f5ff4ff6d3f57d5fdf3bff01fdee7ffc2f3efffd0808107ee35c4ecaa80127f1214665b95132c326cd000e8fb98e15268e938c0c770a0981eac621833c6190ee9ad64d37a7ee0000000000000000000082000000400000000000000030100000001000000000000800000000000000240000000008000004000000000000000000002080040010000000000000000c04000000040000000400020000000000000009000000000200000014202041730571012aa00ca785850d96c5448b049b34033b2a620855102846110110882602a918820cf2440222085980168f94000000000000000000000002fff9fbda00005fdff4bf01fe74ec00000000000000000000000000000fbf02fffbfffefdfecfbfe7fe3dffff400000000000000000000000000000000000000000f810000003ff7fffeffe091ffc3000000000000000000000000000000000200000003fffe40001f0000000000000000000000000000000000000000000000000000002000000fa0003000000000000000000000000000000000000000000140080c800080000000000000000000000000000003240011801080000000000000000000001f60011b038000000000000000000000000000000000000000000000000000ffff1fdfc000001ffffc8dfffffc10023cfcf80b760000000000000000000000000000000000000000000000000000000000000000000000000000000000080001c04000000000000000000000000000000000000000000000000002000000000000000000000407c0000000000000000000c0000000000002803e440f80000000000000000003c00000000003800ff378bdbeedff158f567ff1f3feffc0264a2cf5fefffdfe40016150a167953dfabff68782cdaf8755eeff0945fff00000a170ef9fc0dc188305b6bb1d59ebfc28bfcc800042858d9ec05f00c8742411200eaf0a980001c0304ffd9b5d30a03011208bffe9eaf5e986ac20d4019787d325079aa0303f6ba0057ffff5e8f14605f23ff7cfa4944e6a3340fd74033bfffbd7a72617fa1fe4e9427713b35510a8ec6fe4bd7b20c9b591daf57ae6f7c05a8eae4c8eeace354aa918811252a6aa7c7cb2b256a016be4c8f35e2b02400090229469aa4c3e2d64b4e400eb93273eb01340048c409e030b0d58813c576213c54030d0030084082c9bee289e3c018ac814040bc0289840a87102120842000d5bbfae59c42278e024249102c2a5102e160000126a1c010020400000000000294ab4851d556d967324e22272af6690b80110102bb8a411210200000000e00002000000040000162801010040000000000100040151188d388ac544d002010aaee2848022c2121202842001f5ece2840620311000018000800000000d6e929aacec938df5306204e4890a0000180000000003ea02104000000081015600001e000fa425dc4878ab13c500404aee208218b2448482c210011bd9c400c41880080022c004011000001000a001f6afacf92717a8116224200012001000000210fa836000400808004550c3ce2288604450603002c2a60022f3d37f567a7f408c63021189071a2820e344216829566d0556460400080110162158208020018187000b803101186038300101121390384cc9a28e02580503082520902291fbf33ea3fff9dbfdfeee933fbedbfefeff408961fe1e9f618000001000c402800b006773efdfdfdf587643d482048014412c634890624063d72ff5bff5c587841e881820411b21038080082cc00470200a05a4009ec4080006a4cf1006002a8019c20580015001c9dbccc980962775db63c9d28ae95b6979347406626161485039a58a4089140564b0481398a1428054986209a410c06318c264805808a00062806044010a0a6715410000820446bc1002548090a6868d2068108800000091b04022a00a2848c4342510e4c807bf73a56c800807ab401ae7480137d8f5ffcdabb7500400d5bff1449599002d63c7fda8f900408a9de28a0000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000100000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c8c800080183000040000e00000410000060000fc0201000000d0700000304001c000088000060000c00000000001c00409c5380000000ada01430000cba0c0002b000000800000010000040a09210140000001000007cf61efdb9fe807ebff4cdb0000100000806c20384080000039b7debd6dfcf7e7e8200211020021fa73a0000001e4720002005e0160010003880061cc0000180083f00a0200000c84000060000c000010000000014221820000100010000000000000393420d4e00000005b01388a35a60001b0002080000002000a00000101bc9818500000001000000ef7df6ffffebfffff9d9effff7dedfebfe6cbf88410480000a0000031308000410900a00c9a0442082400005000001898400020848050064d03cd6e338855eb4e725e6ce9f6fee2626ad337fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000003ffff7ffbe3f81ffe38e67e40000000000000000280001fee7fdc00000000fc0000000000000000000000000000000000010000000000000000000000000000000005103f5f781001000002f382000a000080080000000000000000000000000000000000140000000000007e400501900000000000000000288000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a0_2 : RangeCert 0 23094 23095 :=
  ⟨(joinPieces t0_2.piece t0_3.piece), 3,
   0x233304106261e7e000007387707b7de1400010078869820738a79a158000020708420effc2b066001980c0215542808400e00301000010201084400200038244030c679e2026421050c3e8060119480286ccc82398e38ef14d2ffdad1293402317ff9fcb1d3ec080e78c71947e7429d0407018985642a0cb0617a028804a592916a8563a1e143c08063fa3acc30075855a77ba7c00782d29671b86e89fb0785c61c4e0000000000480016a040002902400064abc7ffefe44dfb8bc19020579008040ed009817ac1401c4d6408288024292774890a715f660017909e18027a8e003500511082028a214410002408001080813643a5000342a0029802008480010002a0010100208317c000841e0026010080140040d421204ca0254a4c1504500a463b1812831c400041884586be294b30c1d206902dac2490004528c2860a289301805840022a94080a7081090124064509bf5b3eb7383f8b8c4e52ffaaff7f7e751883b43a298d31b2dd307d212d1fed63c4fcf797be350ff770cb9dca4e1e8f81768da01e450f73a2195e5a6802060ba1324219a12e1a90e532494900210220a601002208108cfc1423c5211100200da44d610ccaa080f9066cd800e650510880469410110a03805081da118422421108c0bcaab404003500614dda8718ce800280841420183c65210191c0a25a8a17065580050544e02400564339c5140b86021204c4c15c60021cc48060000491052012c933ef84681001f0183a4108705a3c0004f300788c5050101584126b06051c3108601a6841c004940800274a0104c402185200c0288c041c42840320c0e03026000d10420308400197e3f5c413001a162a88c3050048d8008503000204d4c0a42211432424110108408080500000210243451eb063b9324484cc87377f8650f54ee01e26ffddc6cf34f0401ff776bdffbf2b03f75afaae4a898dcbe166f678373b941c70100942200f068d65f97910ea783041c51a94128d010076d3901e1f08f2e08d41358e1379177a1c0fe5722f161a6cf54689373c3c2a98e192a0043f32cecf766785c5627f9921f824f330798d8825f40d26005bc86a326e99061bdad8cf2dab5bdffd1f3ef86871ffaf45fd6ffdabb4000033fffaac1b00000000000466e1b2cc66eef9ff7f4377960007f0000000000c20800140010007d22a1bcf2b0db05254e6df7f3c9b7c71b7197b2fa31000000000000e56eead9b918679cfbbdc54fc77c453d3080001807e1fffefb637fff1bff623dff79fb03bfe4346e7ff5bbc7e7d8b6a7596e0ffdd7efffd3f863ace3bc17d47cce7b32f7691ff84137ade3d334069debee3f548ddd6c8f651d37bed36de056fdc205effcbd5b51b72be57cf951c69f594e4080df3e04003113c0ad694210506ea87d6ed85e767f1506b0000002b94fe800000112000400000d7d575f1e27a12b6ef9cf44e4bef6f6a3cb07edfee9eceffc7416f84d4fe4b57e7be0c6e90e02440cfe67c24429024710024892c2c18d4413210481ee9a32d40b430390be907d2a8d01098286c78570d0f5000000000000000000000000000200000000003c014002400000900200c0002000000000002400018000800000a000000000000000000000200000000000000003c000000000000900000c000a000400000002400018000800000290e0240047467c2442102071002609042c18446c33504a4c20a12c4204d03103e904d228d03480298410870d0ff000000000000000000000000000000000000001ffff80000001f07ffd6eb9fff00000000000000000000000001fec37fffffffff1e4bfff1fff7ebc00000000000000000000000000000000000100000073fffffffffff80000000000000000000000000004000001fffe3fc0000000000000000000000000000000000000000000000000090000c00b80000000000000000000000000000000000000000000000068008bc0000000000000000000000000000000720001ef8000000000000000000000000000000003f0000f1e7000000000000000000000000000000000000003ffffc8002003ffffc70fffdbffff800000000000000000000000000000000000000000000000000000000000000400003988000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000000000020000028000000000010000000000006c80004a9b9afeffb9c085f7fd7fe7efff37b480964a77f7effbadffbfe1eacfffdf7800012c1240476c7de57fb117ff5f957fa01092704827d9defa240ff9dfd2b6f80000016ac8ca02008ffef41000003c2000f0dcfed36a1010200da400a27c2a6000c20ffffda7db6653270474082dc00540d5003ededb3f6bb04c030bf7e00f4a5a9237ffff9ed469936999e875a818dbbba0771e0e0628a0563a3a77e54efeab085476369ae284214216bec228cf62e1a520369eaa7f820624220a8cf9bd321282708b151f940093e0b2cd01100890c0e94002170007902380438205c0441c00eb6efc001138820f71e3b008111803513c1f30601041664080500010024600000081c7b7db7380289e2293d53ee20083057227df0482301024408000000ebfb8a27bd90408158420480000002001080008000004020004904a82a0809a96e409aade6bf901c4a0240a020100008740b84a06263024a82210028108000001d452aa886794848000057b8a849280000400000404000ca24a4d497a07100201012e8119806040011e0581823e1c88500d40a8208400004ec0abb068a0e4cc80100100043b8844b1408000001841008101030802000c4534df8000000080000000903385490665dbf717bdbee7a0180a42030053492bbe35253b1c5253318a52041a880c000210000210082a880c0021000a60ac3148443c60001334c12c314a43c600947c184adc20d19a650228f8184ad00d19295dd9c873fe197c854c7ffefb3dfcb755fbe4bffccfffffdffcc0005fa5685a8567e00010005202157009c0753d1ce87e8221f10764043ba0cf3b176e4f80c0eb0ea9eb6c8a2048c38072a3356d4880a440f150036bee71c12dec402e5fdf6c7afe6c2b180416cc9efce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015c010000000000000ff002000000004030800800040000000008000040000000000200000100001001802000004e0000000000000000e6000058050001001005a107afa7bff026b1ffbb5c90860000080100000340002c00000080003001000000002a842a12204580002070005200c004000000ff0080006008000c8000d001d40200000000800003000000000000500200002000000000200000004000000000000000600001000140000000000000022900202a0020010feed8fdb13effffff7fa93fffffffbffdcc7e6277fef527ffec0449c093b04000002015b000000010008ce067620042b6000401127024ec10000008056c0000000400233819d88010ad800121f79d8f7f85638d5bcfdb83670163d61ecec6fe2a25fb71017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffff7fffffff8bff300ffffff7afb0ffef7a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3f3fb3cfecfe0f80000004000000000187f3f03c000020079c08010c0000000040000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a0_4 : RangeCert 0 46189 23094 :=
  ⟨(joinPieces t0_4.piece t0_5.piece), 3,
   0x302b0e600016a040703ee004040aef11410cc24010000008019c80abd0060abfb57a208000000056153f729fe0cc7d7c00142141381e8020521550021ebc128440000000020012000008a0020481280040080800093511001c01880028510480804e0722459099074003001abeaffb7ff87fb4efee9d12ff3a35ae3f5f647c4ffbd800026104c6108162a0076c3ac2a8414319c00e13dec073c6a8800aa2232222605926b3a9832462900900f718728d3d18b22b28008b0246f9846043308f207a802284802140006011600a4c0a03326128848008283020080001009814018344358039176161c890013006044689100a5098c0430419021008259259742df659fe9a46fa3ba76fbf51df6fea7f38e395fef712181a71a35ffd227a8a8eda8ab57c7f93a9ec91d43deddc1ca98084a79b4f879af3ff63ba3fa4987fa2a9bfa3ffb37cd395a0bf66abb8adc6667cdbe6fe0bf3ee8108000000241c0400080080000001f5378ffdb0ea192d2e41f50c5dfcfef87f5ee36f7fe11fb0fcfffffffeffd9f402fff6057e0cc69fffefffc6d353ce3dfffc10ef1c12cfd1edfefcfa9cfd0a7bd727cf2dbdffb08bbe8488f0ba3cd08b48a8605d0173ed0a9ee53809c3dc9ae5fbc1f034b7d8fee698434c644ecd65288850014848c74d54280600000000000000000000000000000000000000000000000a1110a0029091821aa8500800000000000000000000000000001ff6fffffe0003fbff7f7e7cfffffc0000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000824000020000040620007d9e4bfe7e14c0085fffff9ef972b7ef80431c91b176f87f57c0446edf67ffe907d6f67e5011601bed00781f71fde800001c40f552053fef38db93a240e00a0feae45ffa6fffbe0bca35fdbba7ba0b6b68ba23b56a05155a1dc0d4ee90510e36c033c7588a9c93b039b70400164e0686659ec04968060442c2fe4cf80811044bb0220820a284c080001cbb77f013b2f74a004404dbca101044810200016e49f851211000000000000008020000000414248a9020b09b8982cac261092ac0b088c04200080038b206800003f390000000010080000241489200b561316411010ad040001107809c266483400001002722aaa8060080008405c801100000418204000e08021000024201c16a84c0000000000224012ffddbfed452de295c18260c2a82614121001040804410000808400410201040008120f3caa108c1c02b54c83cf2a8630700b536890353bdc20d00214da240d4e7083402681e15f4033db2ba2c88e815da1d3bc0c4f894ee40fafa01fb6574722aed1d7f2faf071c7190a14181832c68e5c5884040059d384903006000000c060017ccce73bf3799fff6bce79fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000072010000000000000000000000000000000000000000000000000220140002400018000001a00000000000081b000a0000000200000009020000000000000000002080000431b00000009203800300004006000000000047654245a85ca000000000000000000000000000000000000001004001500000000000124000000000180000000000000600000000000000000001c700282045080280000097ffffe2dffedbf5fefffffffd7fffeffffffffffffff16ffdb7ebfbfffebfffbfffe000007480049028040000000a0000400000000000003a4009205010000500010000000001d2001240a01000000028000100000000000000e90024814040001400040000769cdfdfc86bfbad43797a75ff05cfbbe876d743b46fefe0d7f7590d3aff033f857000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffff7ebe1efc20001fffeffefbf0fe207fed39009a60000000000000000000000000fef80fffeeb0fff77fd3f401000010000800000000001a7fddfb9e62000200010003ce400000010020004000400000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a0_6 : RangeCert 0 69283 23095 :=
  ⟨(joinPieces t0_6.piece t0_7.piece), 2,
   0x14c0037000f03c3cf0f00200241000a02087a89446f4fb50bbddd00d7368200160070c5f2a036bba136aebea166707842268092ed3440080084000000040041422b880d000201038a000000844041002088400000429020040000000001000800000024c0015887834a840a3611b2c7004c4450a268f9764704169829101402247f220000132a8208b4889e142090028022010004e3f3e8fef7eb9fdc1046f7c743feb8c35b8c11175f779ffa57efbfe7a9fef7fe3febee95fef3febec7f0ffb1fc7718820c04b6881a2240600014ece0a1200f0ac01c00ee8e1ea8400d40018a220481104102092400b07d8fa026aa082e198a47cb40b44d8410163004e41449f24840120020219b618032810be20108002b1a7403b5887092db12c7b2803854204048394051abe34da2002a0903aba281e2a087012808bc38cccf900c02435003800f00a802001021030492000002140070007827302151a06088a32319842825c903710250f02700c0c99413da0036e00110470e4a142d05008200015a72805260128008b0c2ac2140404400052201830019295d81934689b0fdd7ce24d6dfe0e4feff38bf2f164bc003d79b130234a827c0331b41b0880081a28381801c44e20c840116060120197fca681c001f5e880f1468018c2800000d700df312b801b42fc801c0001c3cff87c34fc1e670036d85eeef8877b501687fa9cf088c00014124018823fefbd057885a625f08787083ff017bffcb7157caf2ee1a80f320172421f7308b966bfbf917c77d79c0f77efeab0b44cbff9fa5e0ffdfbce73ebbab7af47ffffb92d7fafffd07fcfe88d3f87f9ffffffdf7f3abdff5df310fa4df3f7a273ffbdf975dfbf9efffb230241f5df87bfff7f0affaf5af9ffff767e84c29323dfee6dfff7fedbeef6fdff41edf5fddefe604c729d05c0281ffdaf7f42fff6ffbffbefe96e3f3ffbffffef7fffff3dfbffd5bef237ff6aa3ec712400000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000933620b761b636db1033ecb5042f677c2000e55f8b11078d721976f3af16859939a91089012414358248477a03701f3231540e95d14750bc5021cadd3d9100caa06ea7d75d7950aeb723bfa2bd39b8615eef85d508f05fa2c6058800d4e058042c955448405200010b7100a2d03200b700f82d80ad0aa4880058508824420001040405b040b494442080022100782a5e80008858ed50110400883200403f20400021028a882d7b4028d8834480020008092200082041000000008001024aa8444b440000030543ce1100000b09018140881e0000000103549c04480044800c848880488801beabbfeabbfd001a0021a003503a9083a9082840041404027c000404902808b80010b1e281f7e6439f0403ffdbd3cc81800ffb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202095000000000000010000000ff8036000000041000000002000080c30cbac81b0a6ef823ff51febcb360180180cbaa40000008000a00300e0000003fc0d4003e000808c0200102a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m0 : Margin 0 :=
  ⟨3,
   0x6aa291c2f81263000008090800065f9032a3b17cf63df9aeafec3812045c94e896fd182256d740fa795e6ad20000101e801007118403804200013058816d0a308f582e780a69049450851c8004c12a4360173fd8b9acb686d21191de1479f01340ad4ad0000c34efaf8ee107c0e76fc9ca9fc42077fbe7eff1ff7c1f0fcfefe4f7eff80202fe88704fdec080004000810040a084020200280000082000210290080000484a120000c400213008b4c62444af88940a00d84a205f6f7bf9fffe777fb597ee96763f77b16ec7e8b467effd6901180c01e1c14c23124062b80348bb9a11a013e4e1ebae4351efdb24afa70cf9d7ef41345ea1d2883076007ce24ac1660810100900261a008d040040d00aef060a4400fa48400a29145480c02122b4200f49022091030380a2a003525018500a312120e8942050225314288acdb2016840c104053c00032051404940380028e128080190120060488a2efe0a020118392a0069142ac701c0102f8aa8b7a6f21bdfe8ded9eb63ef9adc5cf3e5feba7b7eff7fe3b2bdfa98d9746f77ab0f616afa3777e3415c9aa3eb48ff09cafeb57699a35c736c371bb431df02ee20f303628874093a083f1f9837e7f106e81c3f907affe740ffbefbf6aedbccf6dbfed3fcf8fafbfc7fe4dfe72dfe1faff9003bc6c4227d071fe4f61c49cbe5a34cfd1a665ff7c05cfe46b639bf580106078380003005825c7248601e0706006004bc03001c089a08e457f1cdffef4de09f35ea7f7f34f3dffb3fedef7fbe7bfb8bdfd6bff7f8debfff13fefe7fcef7a33fadaffdd647d35fe5fed7fbffaf5ffd5f5fea776fc0ffffb1ffaffdffdbff8ffddffffaf4fe9d3fec5d7f6dffe9c3006e2c043b03ff03c216d94085042d0cb80ffcfa7fdfdfe80c21c2bdf0b8078b2818c3c4833833ef02d2b8ee812fc19a076456f07fffffffffffffff3fffffffbfff7ffffdbfffeff7ffffff7dffeffffffd5c000000000000000600000002000400001200008040000004100080000015000000000000000030000000100020000090000402000000208004000000a8fff3bf5937f722e9bed7f5b7a9439fffcdf410a89ac47fe9bd3e34fb0a3bc000000000000000000000000000000000000000000000000000000000007de3e0f8ff3f1fe0ff07006f3fc3f1c1ef01ee0000f3c7cc03ec0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f781f801f87fc0003fc1ff01fe078000000000000007bc7f801f87800000f0f800fb80000000000000f1f07cc00007c607,
   by decide +kernel⟩

lemma done0 : Clear 0 :=
  closeAll m0 (separate_join a0_0.clear (separate_join a0_2.clear (separate_join a0_4.clear a0_6.clear)))

/-! ### Residue 1 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_0 : Ticket 1 0 11547 :=
  ⟨570,
   0x3480002000000061000080000020103099ba0184000000002003b40a100000014235402492804080830000000001000000000010004f406c9b2202800000005f7820280000008f711c100c000000000c2d00000008000000000000004000000000000000200040027adc880a00000021a9101400000031f2c1e4801094000000000000000eab115016a400040001d901000010be1081e020000000005f22028000000676588a972400040001f1774040000ec808000881a1000100000400200000000000000000000f4404001dd0100001928a2004000020000fa9ba2aa000028201458a0013d374891e48401a28890046a33a3001e8808003ba020000377c0400c07c5dd0100003ea6ef94803eaa4800050404174080000f8b422881f101c232834100145000422a0003000003ea6e8d205240010fa05446d001401a4005000030142899a0219a021402ec002000cd0132388040022a02c4c0200070a228a913420002000004448914408ca806001f1454891440889ba05240fca8a0029228a8080000f8a2a6e834106820524002141a083a10306d03000401f1014fc16c8ca05440527225c160e2e0280fa80b46c051a02b414,
   0x3fff003efffcfdff0001ff04000c0800000bfc1000102000187ff42011e5abdfc7e108000000000000000100000000000000000000000000000000000000000016028001000a0000000000000000001b405082400c778800000100000000010000043a411f443,
   0x9ac0b0510c0204481a09118017f6db75da8ece6c953c1b0d62048061b419224205e42c85e4d1528b47d2537ed1ffd8bde4fffffbdfff5feff9f00731d5cf402412422360278779bf22a2ad02d0d96c98a1db4d8d2cab518e016aa0c2000001000021a8d70040c44641040000400304e0203008084242057b6a20b03e24f222337aa803078031882284c2483f87f5ce06e283162f586fae54feb62fd3fab83fa8892c3ec4802f00504b453ee8a4d48cae1720a1779929a08011108a213021f56699cc1d92ffec73caa98eccdafd1bc32a4e8e5612004680441200088005171004fc2800003008012273680312008d4406b22d96cb10fd70cb003120950806c68100060001001a05600481b418057523040984d0c072c04cd4002087e0a8ff043037080f3752a66802d4509d244f0b25458a2bfb7defcd3dcd4532d8206281f7f06bf87fecc8c7d9600841016000c240004002b4c104000084a3b78201c680028000000d81000000045dcd0381688402412080e000404000188411a5e185be094d48600f57e7101a9337041191804b4c0400a00056d8010c3c600064c7f308cfe23746bf600078581ac444020a3000c9058401c2800e090000d91884417c47c0f101843d802cc832001780160024e1f181c9c14830c085191c48040000cb10f0042511cda9137a4c500010129c5a1101c011c0d5661c000028c0203428de260c8342e0320304088c00b4274d9c1800,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_1 : Ticket 1 11547 11547 :=
  ⟨774,
   0x1c0e304000000000060000000000000000080d8a8a002ca6158420004413000002f9f0049697220408c31402e89000000000000010000000000000000020652203e2071e201740a000000000001800000000000000040009dd52a22608c03080011880100000215d72b4021222b008010000610040000000000001a90011d80000705020280000019c880f880e9608005704050000000000000400000000000000000800c2582001f1025a3280806004020040100008356d3388640002432ba0100e01a1c040c60080860000000000000000019681f102165619c432004e87400080f08080618030e8c01600010000000000000fabba02000003aa601843ce8c01600000000000000000003da7c98863000010006435404108602148000040000c0c0000232050800000103f45d41280000060000000006c2582001c96080028782028000000806800000c000000000000008000000000000000400b0960800725820010c09882210801000000000f6400101a9d180617b980100014080000000000000000003056080043e2f08080f640403c26000c101000a100000000000000000007aa6009d93012100080000400031150102117228a90000840010085200020000043a42e8c0759bdd24a22c4c0f5404001e1300c748892000021612648080784c0020a80010045aaa92900227a000802f200010000003093140010000c554ad0406e8d200006101800001118b4003746500003080800000001b24,
   0x5e67eff9ecf432ee3dfffffffffffffffe866040184c2f34470806ffe7ffe3ffffc218810000303cd10c2024001d3ff1e7ff179eb6a27f3f0de5f69c000000030000016000000002800000003ce2028000000180000000000000e10000001af20900038020aa000000f7100007c4400000b02000000000000000000000400011ca1100008008020000000c6a7f887eb141e053f061ab708012480ecc2,
   0xe1a6c480c280c241094693af91bf33ec27580303dcaaf1ed9653ca8ed15713aeffa4ef67b808c4013201210020400105e90082042020088026024bb46040e429084c22992c411c063aa013f8d422b6c115aa4341deee73fed601527b9879f1817628197ef11800909e88dce4ac65843d63f1984c4fc383ddd855001205912411fe98a508683c9549dc02a06200040202200008203089a6e030691223881100424144300709c0c0102e094c6150012102000020111800004915ec1111157c047754239c3e8aad889ad8060c10112d405468a024bffffffffdffffffff4faf7dfe677f7ffffffeefff7f7fffdfff7f9fe7ffdfffffffcfffffffffeff005a49b65afd002000400100a0289440ca904d3c2040b9f766b4e6da3bf3dfc012066cae33277c05bb3f102e9ecb000a6e9cb1e14f0d1d1edf3f6f7643fbd43d7c1982699f8343f75502402022e4010021380440226000480044580801000004022080000000240001110100000080833610000d0c0818020048820009203380011106c0884106408c5c6685064e4870634170c0888290ce4820880c92ccf808d41190b612bccf6ddb628000250014424a90c3c9bf7fbd1afc1f78ea1617659e67e1730f9f17ce9ebbaeccee7b642f1e2e4a0eff3e56fc3ef1fdb1fca24ddaefdffffe57f376d7e0d515ca19202811890822127ab6ce5b5e2ef68798e07145880d88e0dc2920c6336a3f780e4a3c8132c502090000dd0164b41b016006b6f5ae2e4d4049390a0873630583b7622c12c13b8c48c82626fe51b42a8d160824a68bd86b9ad421dbe9e884974dde10634b999c854142ad0104008a40ec3550c29006c00080f7b0208220e0520617884a020c00a03154354e0407b20473505040470a1a00130203a0b02830890b0f6610f40210000560200008016849bac0a04a0098040048410d04b8426072004d00d6a4649010680d806000a24040174cd2182200a8191aa01a2300a090135586a2ac84b20804648b81103868089964040277da3bff421e86778906b5fcb300410848984244040065b9ef78fdcc1c68bd2aebabdf00749600edb8c9882a15b7247bd04ca121c2af9a4ea4ad82fe2e300473011937924b56bed387a94cc27b18d77424e611af5f344fc388f3d84e1500dd291f5ac6013dd1dfc23691b2b5a0e957e79dcbb9f558f09ec38004c8338a718f26dcdfed84a572d7d2641b6003000054fb1fc1e3f6b20920a0b914096e5431cb49185120020000313607ad483842480514000000302096935e3c5007fcde9ab3317467ffe03601e0800fff7f0b80fcebcba9036ceffa1f4400300000800011ea506a0efde66499002f0567d7ed385bead1f294f0c0c043d1000bdebe06dd491a6c4ce83e41e98712a76e4160f8800d037931dbefd7e7c21b00007e3cf305e34e13be87c82d860057c2a860000074490004bb248080600000001000040728200052408010000881b1c000f60780388634ed043e008012457c2f002f6cf114a0c901b98207223e2803a151a311001809020010025bcb95a0880322fa067da100481b80517f46201fe42fe104f4123040f4ff658b9ee211abe681186101502460000044c5b04097b13c2a280a992c0c80200167ff5057c3ac79e350f83937ec0396cc538f2c69f7c1b6d6fc81783110800000283eb82e3c002203fa100d44669f2de064fd538284be0281909038538c00,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_2 : Ticket 1 23094 11547 :=
  ⟨593,
   0x38d808c02181260643a808510000009c02000000000001b15140078582003457d51100bac1000000000400000000000006066207d5a504804010c0e3686e3ba2af05830800030c4000000000000305a3ea948f34300826d48926117801144072042000000000007d2fa922248a08100000000000000000184a80000802008c8880122000000800401000008003520023b000009489838a040500000034103e203a5820015c10140000000000001000000000000000080cd40f8812d1d584018802001f6beac40c3a30040b00800000000000064a20412f8fdafa923a3005800800000000000007d2faa42040000100194800a4554042042100c04010001000060befa7d9301f54e4000081f4e32a001188a808008092a802218450180007aa6cd41a0c1411b500003495240000042aa0000000a48000175400000000042a80000100000000218592180212865209a62514600100008040000000200011753082000a04cebc41544204014860024800400000328000080000000002401372a89bb614400200000118000000000000000060800036a2a8bb01100280802100022080a00000810d55304208c24c0902157c0,
   0xf086bdf3ff9db49fc5efdbfffffc0007c3de5083001892d80e84090000007ffff0378420c000243603a102400000200003c9ee44385876ade12842d0601819ffee6d800006000000008000f8280141e0a0032c0030bc7f00031c0000000000001000c4100480100060067aa206008cf7c8068fe87fc3fc100200000040000000000200000003a60280f00,
   0x1b386800009092045389efd94ed4091bc347a0248dfae55d0eec15c6c284fa3000100b8440004809700008e01220481008200000000844460088c0890498a3428601401a0b1b3c61130d81017001701777e4d9b7d9370b7fbde1bc387d98efe1caf7bff2bf9444944312c05c8210a20e45e94085c0963182906d2a237401524f80222c93397efa815bb9aba966e22c012030c18d0080f0a4506a04300b27b6803162802e00089000ca31888032d19301093e40081980310540010800919a181403c032315f8b2005002303800db8fc26000020182368a1d6f05e07fb16c02d085b88127880e0c203778023c280008a8925fffe4bdff17efdfffefffffb7f7ffafffeef9f7f7ffefffbbfbffdffffff37ebff7ebfeccfe53ffdfffefff4ffb7fffffffcffbffbe15500000041a782a709fdf56398193bf8febc64d80f066c41fc952eba5dd91e80274008001500000200000200401880000000c044000008000c00a021400000b00412a0000000402528e4ca240b050a28ce2862044000a8694a902a62b826aa8248528048804c2f804e58102c0ac667f927d3cf7bffeedc735d7fdffe6bdd35fb1f3f5f84dfd77fd3f8574a3fb9bd07d7fc2f792f5f9845d440f601001305eaabd208832781e349d10a88082444e21fe50c025792d431952cb86726813a22e24bd48f6fee60a094c09245401016320301bef00fc9905ebfddbe681290c7fe8537a80a8223c083480891221a63082a214004b518230055797021402e1e0481d88200050405106b9a0102900a0c0168571280b61130ae227c0242288470203009a80d00b144052a44013140a01850056851102600406144a040082b1e258041da180885500480114805c3096460540202200238208408802804444291842b8c05a01a0356e1fe121fd7ed27f97fe26bf5a3658ab771abbf61a3ebd246bbfe7c8fbde25dbce2f90ce305dc9230539603e8c2ae7de003d62b8dcbdff47cc3a6e3447c6507a77fdf1a5f84ff7b1de0fbc2c476f6931fbffc5a8de2047df15918c353e98b6e7dcb7ff78b1e040c444ccd5f5b66ccf86e1c4842383c2a8f0c0b420080013e0c9790609122197ff602c0b88004ebb806dfe2151a34f49e5a023800c000038e920c80a25a492a6464023606c88757b7fc6e000243fbd2ab8287c2a0f22000ac15f13d7ea860289a6ddcb00800166d3cff931805dbe4be1924dc2cd7000289555de5044283dfe1908cc900028a46f940a01c05dfe152301fe0890c720f04029c1ba20472c640e4e480a000000010bf6d201430188010210008651081c7b3100033c930d249b043e00006fe8f709e04aeb70a0b10086384be0f421f3630b60802303106001f0517e0c88359c04419ffe82223e8c9c22208556bf5002f7b3c8e7ffcc2d4386fed54403728810b0000060eb0022402267ec0066001bd00933f0068d0f5409b93401dd6dc18fdcae04bfe4700c000188580c51447936f5c028a402bff2f0089f00300000120200002018440a08b601440100021c50bbba5ea2020000013400502402c308080d0080,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_3 : Ticket 1 34641 11548 :=
  ⟨613,
   0xa738600000f00917c200000001abd44003b2420922c8840a0806110c000086518001000221802218821000220000001402679000bf441784b101b480401e1010080106200400108000000500adf04585ef1071101c000000572a28000000114594941001000d2201084000803010000000000020180020000000007a74010002f752428ca0c180000000068048b060c00000000244aa74611307abe20176502008002000000005009a64c009e662e952f1152808000000a000000000a01b3c000004040000000000238da1000031c7e9620908ac111061190a00000000044008000000000180b822f00065721402000481000000000466bcea10020000671a661816616861944c11902010c80200000046018c0000000000038783e996444202c013400078000000000006cb008a00000000016c892000000000123c4c400004060400180040000201e5030860000000012301c940451137442804d30000a0004000000000091004773000033000200000000090051e8aa6158440089600065725821044982883080400080610000000005602bee8c225800014ec4d3148500000009000000000000466afaa2a428000000004000000000000c0,
   0x1f1fffffffffffffffffffffffffffe0f3ffffdfffffc3ffffdffffffff8000c00002000003fef87d07ffffffbff60010199ff8792300002f840d101f40050dc000000000000000000e400000e4248030c038c3900000100000641cef9f030007d00000060d840000001000000000003511e400008040000100000,
   0x13beef02c7d5ed6c07d698e8b576ff6acb83bff67ec640004103c00c01002461041000b2202300068102c401140a08802024efd6a5d37f05a2409decf93e0feeedbe44df783440931a40d05c096270470400c95071396da3c4d8f4280829eede00b0aa58610000c812601016041880112200200002a00083a01073d000200000004080a004008010451003cb001007027ffffffffffffffffafffffefffffed7fffffffffffecfffccf378d84180010000030004111940629ff93fdcd7feec16f4b6df604e65986f3673f2374c533d339f0f1778cffdacae3d2a060a1e4cc00014015008000230a0000aa988481144824010409a10100b00000008104900808108c04000010440240000001400000070804220045f5951d013888620b0204000465032d860222c958fc95c89a121c038804040e408b82c811113c283096834820d1447d002e30008c0100398babb83e55b7dbc2eff45e6fe9e17b74e45f907ef41d907adbfbbf76e7deffd932d1fbbffe5fbdfd76fffd3efebfe1477bbfcffc1b3f50119308c28b5181407a87d61711b100a1488fb29c5decc3a75c3d133386a6fc2e80f35417ad4991e655ddc6842b83e6a1553d215b4c1d3d42c512d248ae2c4b83ee8773f7ae16e409af12a634a920c2244721f46463971d75adf50ef960f6c48533ef561be4af834240012c21230411ccda6800050cacb00ab02c628d0eaa2080aa060e010108003c0052c850808557174080030004010400091ec4c10018488023aa82423eb2246069008280920ad000900041200393224250441788424d2024000809c003440071436a180f800122300086820001ea26d2d628d84830787000a006272dac08c0843531832492eff53a6a10155c010247fbe1bcd72589012a1e31eb654052034121fd0208046d12e050101028000040053a8784a1b37aeb6010079fc5773558fbeffa93625bfdd19a3b8c401245a00136ba7fcc4e9fcaadfc5bd41f0816f6042076880670656cee8d6d05ebf4182b460009445f4afced19bd7df08517efdb083bafabceb94ce34b9b701902e39c22310136001f35c4e5dd76c18a63c7e03b2630000e14b6e5df749988f8a0d8b3a36cbaffdbb8f6f02e39b3c1e01b60e0ead53f3c761e1e01faab2e35e4ffb5b43cdf7feff7f89f13ffff0d88400000123014cffbf827f3dc011e7973360048666c705142c08100da3fca8765bd4e287ffc0233f98301b14078025e30ffe2513e0dfedc03802f0d5a187fc8ddfb113e0ded86000001f7fe6e6eae7f3edb6f6ee5221887200162a0ffd30a0e2e1c207291280189f77e5b2148edbe2cde982e702a0078828080cf04cc80158fcf098842200944e86c83ff223e803edc7fc9c03fbef900ff0001a610800037fc5c251400000f1d800c00301280b80010055a5c03001f02fe5ebb31602162ff20fb20c7601800209872b3cc0201da00002,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_4 : Ticket 1 46189 11547 :=
  ⟨413,
   0x40030400000000119af5b403bc9ab40012400000503000200000cb7b1a53d18249110920003c01000000805df38400114020000005b22880040080600850e0a2288006020c0000400000400100000806c40a4adb85020c10008cc5f5455401a4020000a1000000000303357d52d2c4c6000bde6a880000828066afaa520265d122488183000400000fa6d510ca07d53501800208c91440a130003010050006029a6e9fa0825f1fb40f89ba21941f4bea8ed8196a9b63010a60100fa4069b1282219540068a07440000049e80000086d000000000001041600000000000006cb8a3290824c5a216581524d1130801440220084210510008000b51881dd51499d1184114c4210045134400840003db0d0bd1d4060001e5c58500000d2ba248805ca202100860000011a0200040000802000021806010000100000151288002780433,
   0xa7ddc1ff0ff447ff9fffffffc0000ac111f007805dc00300000001ffffd6088f803c00ee0018000000000002b78a7d01ff97f0efd81300f78fffe00020e04c3700c70c1ffff8ef02000000000000048c803c67c0982026e47ce1ff82f81c018000007880c8300c78000000000000,
   0x15ec000404684ff3771183445dd1ae3d8970ddd6e482880808000015600240100000800124c008409091007c26f536522dc213ecad7d53a5b55da1bcc7ee94b355f4864325899694407c8c340e8cc01292ac929b008925270788adec0100882f2170404120464405060090d0109b7080b4e0065008280e0843045001a0d0100417ae862994240a53c18b8d2b5c18201b442b0fee9a0047b02a557cf3881c40fff7fffff5fffeffdde7febdfffdf7ef5fbfff5b79efbfeffcbbfffbeffffdfdfbffefadf1550212a090061a2a9bf3cdbc5968fcc44af414b062c34ec93e996965e64dec8600084002300000011000400c0500804000090883000930000800110200204425c0400244b01a28026b3c0203c29802d3066006048a32200844c493035302e3cff3bff768fabffbabfc4397a7edf1e43f3b3b266f6a2bffd3ab7d97f486a156a0525589c1060004694028df50d42bc4dec019424480ca4d525397304c213102a62482120443dfb17a018173768029601ce392352b36bbc4cd8ff5519bc384005042280101b105024815d1206090f0403ad08d88c02094b8545a1201e5aca05049110c4d800d240c224a49209109ab884021c8070109040428089464e4d054208011b00100002c0c80300681520946c05c58bd4a0895d45b0a81006c40a09140509ffa7fc2a01ff1a82be25b8f386e7e3c5f45aef15d3f9ffd5cffba1ef3772d49ebc46fa97d0a01fa3dc0fdf2b03e81352a7cc47fd44fe62f6fe5e724d77b17f845b083f807fb6b3d7424c16fae29aab56fd1f57e4bf8598fa1336cd80c040a1a2020423e80011d7be0831dbc07c7f930508001080e4f55a2b8127000d57c6ec5c7c5c13b23090eb1cf4081026cc9839fc0120043b5b9d5f2008b3ba3b5a344d87ff383c06006b23ee806a883dab3008bb1203ff3641ffb002003d9ffe7308da0b27700080cb208c10614520082441482a00009491050d7d088240e44008a4360b38806013c67044604504ee35004858000c100549415384e086782325fef103d37280c5e6a016f235e860c0fc64c1f811a001a45600d007ee1020010402608aa5e7b0652eea000080103082981809ed0461be00d20000006300c98710042058200800610a400000c529b8224dc1103cc11c2391c4b4183021119129f1a6304455637760364809221810060000880200b7d13f9,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_5 : Ticket 1 57736 11547 :=
  ⟨369,
   0x200125008021431000341f86d053bd029d58000218494100c04000000000000000100800091488002780433a7049000000132c490000006af524828e88a0b50800009ee031fc84954b141000001bde8000000578b07f4056a140000000000201900010000131c49019bc832901200800028070f87930474b1a0ea85190a0000000004400c000800000e3e801b3c000005a30000000ce6288000104c001848ac4024a000700cee0a22880002000e40000000000000400000010995374010002a205d090a328306000000001a0122c183000000000912a9538c2262864a8304585ef0104940809004000004b3d130037190120000000140367901200000001002037d25200221a6ef0490089c00000000002400020000c05a1609200195c51,
   0x43a01000b5e1e1ffc1ff0f7f78bfdffe943c3c007c01e17ef07fbffd287878000003c0021ff90ffb77f9ffedfff87b21c8f870000000000048050830c000018002d7c0199804e09cff3e7f8420000000003cdf40000000003f4c400030,
   0x4cc0312387508d91f40f8170b2bae0989f7513afd4530424000020040120000c0008000300000028a4262116c31e7648506722244c2112a7045184089d9d37c87e7f9bb7bec9eff3a3dfd7d43be22bb7e06200b4fc448898498c492e2c2e001138c0281c5cc30518290a65102226aec54c9357112770242a83200522026048311521b04831440407094502070961a1580556848404093541801095004d808102290017e60d6b010095fcc7d70b480a1404081f01111ccd202cb487610696086683c0d2108ed4ef0c415602247ffffffff7f5fff8fffffd59ffdd9ffff17fbfd7ffffd7fbd8ffff7ffa3ffeeeabbaf8eeeffff6ffff7ed7fede77ffcff3f4f95990012018092841fd35ef0057a4316622ffb80de41175a2fb5fb300009112401002001100040008020401000800100402008000000910082001012d3010068124df0211012590220416d808c04c91b4220881208034201201508373b2fbe5fbfccf978bfbefbc77ff9ccff4fecbb9aa3ff0bb61fd5e5f277ab5fb5da4e426dc8cce3148544102213309d00586c207e00e28c00b940f53a8058a1a083225201f6f71a89eeaf54779941808710706902a27811e034c812a11d93424504238094cab00108326c01022ab280007b001022064c4159860480608d001c2c02fc0818e091a0ec51c1821c02a4010bb12002d2041515807e85631044a846344607200c0605008803807f6c2930214612084005c115020504480d5a402642187161442310020c1432803c84904d8823b84a0eaeeead27fe40fe3fe0dbbb29e00ff9f952b5a9d20c93672c5372ffde28fdfe47fc80d9aff4104b3e327868828f1bbd50aed69dfbbd5f97d6f002fe39480d547235f3f3de41fbd7bec4eb76e808900461d2fa3187a7f6b3ead6959cf68b2fbffbdf81a5e6ba80fce73ef618a040d7b7d95d4ee8c47dca5cb0cc1be0092242206c008964fc9004900a1e8c55fd977a5b20e020e91fc30000156a00107a9c3d019f8120000002780486d90000506695e2ba0701f47ce3895e8c4b5704828a3c40000c33720446c436ffa80a142912fec4a3e001a0c08903f1f67f9e9389744703ff9b55f5800230e238edfddf5946052100a8245900c04b82420007cdc3af3ab0d8a073fd77ad0800328003f0f0f1faa01af3866e810000030c4020602718fdcc0d0d756a419200488c270080502801005b05004e20fef063e4080546cffff04e0e920001226003a2fcf7773a002c0ba24200041c433d5008000c288ac50fc80fbd6fa5ac616bc424179431809f0080852e6a2880007b00804a34783306bdf47b3910028023f8b5d77e90780378c1e6dd8bd6c822729c013c0d1a9d,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_6 : Ticket 1 69283 11547 :=
  ⟨314,
   0x16ee8880090600002a9806c300dbbc8e23680da40d22334000000818702000c00000000000000001000600011e80550137c400146c40cf49ab6442690463000018400281e80623144d200d2001b0c6d00080f6822c21f4851440017b062188402000000000000000080400040130e400196f80110d2c7000339907515715405821048501b20114a8500000000000806500c06939224f000000000251003338ca000002136dd00002ca3024804d00c22000145000000080000004dfb042c898450ca89a40407610552308a16482100a3fa28c2c697a2488c20120e1080430000008dc01249000a6e2000a3600033d105b13f4844088680806110c000086a1880014ec75,
   0x181600001fffffffffff3f4fffff7fff1ffffff8004ffffd0fffaffffffffd800032c20ff008000008038001c07f8620000200007c00002200a002040003006863e00000027fff870,
   0x1003bb998edb4d10004000003817028800042d0494245c00c40acc150841dd25efd1ff9d7459f7799b02bd00d2603270efec0ad53603d99bcbf6a12880f346b6a10c4aa28000c9800040011200009020302b2004411b2a00c32401200030480e19dc21ecf7ff7fffcfffffffbffffffffffffffff8b4eff7be0ac800000033c400796fffe22c0e024ce9fdd5f1009890211a7befa8010800004200080000000020808848400000001202008020403c0840008402800164c02926524a002b2841a1880256c1740040e09832c19f0001196198014da101b4d9fcb24f2fbd7ea6bbf7f3bfed4df7d7fdfffa1630f1ebfff838c10b9ef335e0b130c9daa0a252fbfa8413ab47f316671ef124260c13080644b88ec00d18e4426af5e1100e6ef94c7a7adf6394a6a74ec1008c1030cd2b646c857c4730861f4d42d52472a100d519b9001120e206c350410ae23c5c308324e5fd000054249f750d0211c038a21806d52eb302443e809801481009c08b32a2c940018008b301f0604102d94c1412402c0289120002005300400fa40040d00821250400008040d1008018000911743a90949c41f03cbaf8a31fd6fbaf9727d5800e527eb9305de7dd0c7e395649bd9dcc89ed7fe44d9ba637d0e8bdf7d20e400ceab0100d4b0b3b36e7ee71decc5be9c792d3238e76ecf42d59666b3c52c77f01c9874bde55e08b80880027b7035bc33f7b010c6c8bbfbc017182c4d9e31dadebc25a114420201c1def3a3f157e4784935e1aacf9efdfd08065ed380000076886ea897ffd18f832dc9302fde59c0498d21b2a13cde9804fbf826bf3a4d9be1ed35701caf08eb737943e1427ffcf17f04cc12abe3d1bdc5d5fbc8770400005bdd7df9e8798012a7e5c3c8b8918853f18150849b766694515e070a7e54000a8ea2d8ee217c790014da11c5c603e3161f7fdf2409000afebcda32087903bfb00a3414d0e86150879fe08079079bbe8194ce4ddf26c139800113488dac7420c00c46a6080ffd42045c0248fd80ea1380128087428dc,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t1_7 : Ticket 1 80830 11548 :=
  ⟨325,
   0x2551a47901884ad6ac0512e690ed8724030fa8319403485da0104000000008900116e489b862b8000000023406871a4c201000010c32ff2017600302dd185493440010f260084a04240125065080001808300000000000000000450000a87000003cb90800141d8023589830c04d011a40404d1b5c011a4000000000000080248007035012afa126d81348d3484d114c4000880508001000000000101c3009f7dcd1913344430a00110803000600000100b6e648aaaa00009e531c00893679297051000000000404380720000008000000000000000000000010000014dea000e2630b08a1940a27274dd803860000000004136490150c05270193cc4242442180000046e180407,
   0x7ffffffffffffffc0007ffffdff87fc3ffc00001003c0100b0000000040442f800000000000065f211800069118200cff06808080000000000003900001ee06,
   0xc2fb09ea8bbf8029084016020047228db86df56374b9a7b001d02a3814876b9ac016488200006d380100400032f4505c2146fbe46540006e1f89fd97fd8bffbcfffffffffdfeff40d27340100020042020cf545bc587fbadffc5f3802220c8bf60ffacd055d6e806fdcd912c3fdc9bf9fbd8831b2c2235080400601012000300100c00044240108047401000000440082008208100180013000a200001018040082c60a050446de61d0e2116c6090472315d96060127d620ac04a0010a1180e000c78001890028e91404cc8de2e579de1cf035ec770f4eb61c667d034ffff6055aeadec4fcf22042f81dfb75fff7be1fba3713fdc60129f1720fce046008147bd2a431add5a54438f9450883004010538030b8286e4fd5fb9006a345121f1b70ba33add8d016370a600d692e349056849c2085c427c6ba25a480323a073d8b01503307c3c7cc4f8c04b010a80982d0b699160500640aa002200160084b14076a01bf068cb04629c846268604c617a44208c2832c8863c4fb14cc02e0bcfa3040c00810006a30105e890c827e007ec3c62f0024390401214a1dc05bfdb80212602540002104071402594065d0085051802495011b20c501c0000e128bb2988def95fa1fe44f5f4e262ec4ba4ab2e82680205e0073f7ba1c50d2ee444e40f2fa52ef93000018b20085cd8eb4642880007a5da7f8d08530ffce40bdf8f6d400ff591c3e63766967b848934bf9c1428002842012d691530507e87f4c2c40ece603e01443b0c261d4f80031fff8d84abfdf7ff5fda2c6d8dc40001c18d8108800664401081c0003ae3c008241100c2001206201783a050aa00f01898173880bc284083d3f008b6b9c6923fcf03158e1d30c7081cf700006a23d03e92d380221c3b7bc3f87d48001a168fe05fc406860a840e63cfb35d58b0070decf81e67effe5fe0000266d07f060081d54777b9f7b3bb6024d30301ae36ff7f7f0f3b7b3f87e7f3f4d21457e9cf042f0c016682313bb60396307559b1eeb96dee0be5f22309739e1bbdf20b2edbfc7dafff7febfd800cfbfe7d800000053fdfe24f20ffffae7ff85b33ffd5df0bf9ff96df7d1aff7f4ffb007ea0049201ff352d9fded01bf817fd015bff4404690ba7dc05d58cdaa,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_0 : RangeCert 1 0 11547 :=
  ⟨t1_0.piece, 4,
   0x40085b5bd6a4dd822a1eca0308340824476c84ef534dbf67d65ac487df7eafee8ea6c360c3c0000000000000000000000000000000000000000ddfdfff35fefc995d7e33a723222ff01f16354d333de7f2ffbfdffb4a6004779acdec00e02081b820100408000089854139058e5f7b27a3eccba68474320006802a6008a09883840201100420595c520ee210c043843005400020164946302da9703b037a025e349536fe0afde070011058c2269c3ef33fee3e8d2c3f5fd5df101941c6d3ef2e4ee93e151a0cc7b5fa446d800008000800000002000000000000000000000000000000000000000000000000000003f1fc000080804000200001600000600000200060080ffffdfdf605740a301a1ffffc4400dc4c0300203ffbc0a773effdf77860042bf1100271100dff807f6122a89fe838321ebe6f5ffffff6ffffcc05ed8000011003d8000005100f40003420007f0000fd9807f00015c00078e0007cc02a4001fe000000f9807fffffffffe6abab6ffaf04c0111a004c5032d5c04288c0431cc9c000401040022840200706002f8001410081a60afc03be872aed8d2465bf463e1c80ef9a59c10e73c03b050df2b910af9c9dc7966f819e6d0100011004008824001010044df5009a8c8050d9060626ee8bb9dddcd769e9befe778f0d944c90c00020925262007ff28bf870540817181328c201457480aa4aa401004235768060402300349959894383ce6787f77072122a2a8a0228850708082a800902020411601806106480110030520920402c044a04801100201a20c953c1049025604109518c38c00ec00e1d70000210208a01cc0279026821d45921471a04ee2802ad4e9ed6007bbc429c9102a9c487c4eb8983ba40e0d5a16040500485d8461c6850c0104df0202563acaf0675e36c2ff5fc45f5b8eda85e2a2b9f22400cfb15cfeea05893efc14f14bd6deb900841e5e1e0d10252bc0ae863200e1e371730c57c0fe0400203e384381d0bda4be7d5a590add05325d1a2c37522335900d223d15010010965c5000340105341a3000158156985d69d7d6e2b10c8780e410040019412a020060aa5010145707950621863414376530b201020ca1444205683ebca222686a612c0040102a0aa51cb8130900c9e1310901d8400062100e094624100c300090005c450044056002350c118984a44620004c088000108d4b0100110120000000c038200000046122aa0000089833140002101100400480100010804941448086500c1322c0648080090080000810600e3009414310080804000008314081004408744800865703c01c04671c197c081ef35e7f830821fe4534ebf39ddb8fa672fa0001074690880144011595c342600e0f0000485b58aa01242a2e44b994d48426ea104204bd206c63c9cffbffbff28670b4eab8082e4c47e0016e64be55253301b04408123f0122941190432219991f57f37cd601c0020107b9000010002ff73c00366c0010464c001000000006795667c00315ae93a00658fe6d20003c22fceab1fe40077b7724b41fc6007bdb4eddc003fc267bb7fff9dddf8bff900969dbb10cb26f700dd331f4eeb9133ffff849e9efeffc37eff201fd37c3b87b6e2ff801faffb459efc3fef6e0fa7f0fb4004ec7181c00c8e232ddfb3bb0d0011596230011d783f77ff380e3e9524fb300067fdf82bdfbcef40001e1800b5a8d2403401fa9417a7f7f3cef86fd56d3d4587beb2b1ffffddfff008cfde7c61dd0058314fbf9e00fe4f7ff7f000044fac3d1388d2c86a801b4888560640b86ea60000000000008000000200000000000000000000008000000000010000000400018000000000000000078000221d61ea9c06960b5002124442b03205c3253a000000001f8fb40f80006ff2c1900000000000000001c0017bf9fbf8fe200000000000000000000174004007fdf860000000000000000000000000000018000003df808000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000040800000000000000000000000000000000000448010000000000000000000001dc00e000000000000000000000000000000000000001f87c7f80000006ef7fc02d0000000000000000000000000000000000000000000000000000000000000000000000601003000000000000000000000000e00006ff0c00000014000000cb804ff8603fc000400018010069f807fe00116200b0b38a1bfe2fffdf803ffc8010400b0bc57fcfff9a14d80140e00802016141f37bcb003c00fff74effa7a63af201e800003fe001bff7dffa7a1f413880807583ff5faffbfeff4f5f16425affe9ff822326779191f969a964229840502700000ff9193c322c4a69414600208800af57232c870b400022000001a1522a08d49d166588a93d9138844c2b3ac522c21141100d9e208a1844101080400000010840031000101000000d291240720501a40002000e0378003e981d4294a93f22714de5c2d88d2bc2209620102058401000000778240401400200c1f80f6001f642e03007b472b7aa4fc89c2f944956b0a20e80800a208020003013f284400009180fc2816969683d400004a0522402900a0800002cb882000208280010082009e200c0b05048259064c4aa28773f6000502a68a65365d2692c2b55a5e1a8d6c5b4da6d562b7aaf77a06c000c20611000838020648008702019a520e914149d520dd91093a501d7b4aad033702da65901db7074cd807f482921a9e812243833a5e81407865663500002021840880042024010800212002224de485400095c200412903b944144800009500214819c52690000ee08120174fec0033f9ce4008200596f733100413f84809002cab882054400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000781e0300601a0b800000000006c5f0068c0020f40c000023000004d0004000000400180b188810120002000800000f9f7f68d74ccdbfffd45bb2f85a00000800030efe4f5e80100000001f27a302835098000000010d87f83984216e98000002300000c02000000000000000c2ee1302c7001100100061fefdfff7fe3f5b9e0102000801c0a40e0102000000c0a07fff7befff7febff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000000000000000200000e00003fff7ef784000000800fc8a80000000000000000000000000000000200000000030000000000000000fa204040088000000000200000007000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_1 : RangeCert 1 11547 11547 :=
  ⟨t1_1.piece, 4,
   0x64c8440001904f7cae6f8325e000b03e0dd000e00bf2021db90308a0ce8aff4f12de693df45efb7f6fd39ef676e9ff7fbff5e78ef0679ed96b29de00000000000000000000000000000000000000b0018208000c0aa8e9cf0cfffe7eec3ff9b6d4fa44f77df8fff5e7f7e22f23e467c787ffffff85f81c2aaaaaa28848800a2902a0008935019b320118068432164000011c1c0047120412ffbffde14d0003788d80b6802400080140144220420014814880814488018dbadfecfbfaeff8fa78138b97850a810eaa1404931e0c3c25c409060080aa2a813830000a0024480800810940603060c479b61534044a08593e33cf499a8aa99dd6360fd3142ce27d6ae21d48e1f93d950bf913ccb500e189cb1bf805101e997ec031106ff77fb33f184fc9baf811977f7cd66e3f69b47f9f41e36fc8b79009c8acae91c11dd23ffbf7d804a010080029000410eefe2dc3bff8f600090000200000604000001000100000400080000010008040000000108000000041400000c000020010002002811000002000000005e7bfc8002302e140034600006000e2000000380d81a38c201bffce7a8f5a8a1cd033c8100effffdfe3f1140e021009ffe737432efe2e7fe703f807623fe001f88a040efe008fc8bb6da97df8cae08c03f0ae6059ffffcaf8705bf82e3c743efa3003da67eff5ebd7ffaffffd7ecfffffffffffffda408dcf1840000000209ffdf45e1388884c918340000010000000043014611821810732002b09c27f117735a0af0cdec483619c0ad021d830864c42153a1e426b918f4494124408c1c1324090fc72643b0d7ae0007c4c60bb37a0010000824c05604d9f901c943d81438a0c8803cd26612c8283ce25000a41201000410080048000100400802b08004042801010080402001200010094840020613f00a848235430e980a2c84eb8343d9b00415e031970644002390c58a01c68330b52821cf9ecef6a339fffdd6da555394299fafd816e18a7dedffe601ea0e7f1a53db07da0571a2839c8c88527c512a5c704ac0866b94e03e54d06a083b0402c9dce8c4e7401cce18b900880003ac6078ae8058004210021401004a055999404412000491761182b4420400c01800a9200007110820122100400b2400600680089644421d016e1d52908aba200500315026078011c810c0a80042c100a870816434383df026a50126262c2a2d28625073228f01471099021000005c1109001100c49050008d200005400dd0f98b2f62731e227f2c95431629abe9ef1ab3cb60f524d6f591b3d7fbfefe9b57fffeb020cdc532ffa8029841431bb015a0e50759bf3fa8a5817d411228b391c0f788a3fea5b65eb7b8a13909a77dd7eebc3bc1efe4ebe667c74c9f2ffdccec6a13ffdda5ef6fee5f6cea7b880b8a7d6c45014007cfffdb7f8fbc1a403431008000000da08000100030f47eafe9dca4d1b7518a62b18761c2a1ee9ddc0022000040005b8ffe7ca586aedf9be6c07b206efff62779020000002fe6f6bf3fbf22f7fffda7f7f5dbee5b77dd3fabf050bd7cb1c0d000443ebc7ddd69afda5b6d85e69baa8dafcdb2e24bdf61a0af467258345b80045612d01cecb0037f14229a944321161540809b4200000b80ff800000000002013ff72f4af6a9bb8d813aaa20ec1c041838912280bee8158960381df9d7c283b720608ffc1ca43fbb4801bd8f6c61ca5f500ec7921ff719986ffbd7400000008001000000000000100000200000000000000006000000000400000000000000000000000080000100000000000000003000000000276a40c03580794845769003671c888a84aa20010b201c05a20013808f000000000000000000000000400000000dbfaff80000000000000000e002bfffffeff823dfdbfbff00000000000000000000000000000000000000001defffdfc7ffc000000000000000000000000000000000002ffefc5b700000000000000000000000000000000000000000000000000001fc2c0000000000000000000000000000000000070000000000000000000001e200000000000000001a800000000000000000000000003000001fffff995faf7c000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000400000000000000004020080000000002000a280004400588000000000c0020000040430a159f8e567d2cf7e094a2cf577dfff00168142cf53ff5ff3f95a95d5fe945fbffe20142e77bf0eb2b2cf145a5ff800a167e782bd4c0e35305a6107ed6ba61500c082ffd2fd7a6158034058454bd47406d741e205b7d7a320c2969a9a63d74bc81dfebd30b0b8da8f642a3bb475d04ad647697abae806a5f26476b7bab5432a90a9a9d4ac92eed0db2644afa8c11534b9ac917b45f9324cca84197122f8b00264f1c489e3a8e244f010900208815aefaeb38889e39119028090816011050811130408010002b5651f692ce649c444e6f210844b202057091121024000080704004002084100003b8817f1c5e38a0200a2f5ece292f030810c2030504001f4d67649c6cb164091890a400064010400063881ee251c542097bd9c68cc11040c40308410075d67c938e405aac4824201001d140000809000004041800449108acdb71baed1dba185520a95337ce770082020429130400845245040580b2080801412270f628d54983470a1282d2843f4fdec1fdcbef595fe7ffff44a7db40034347e6bbaa90d0a9050cbbbee210402030204008000e8019c8861cd0414000beb9bbdd38d6eb46396906be80885d0021822049d003b9a821ad020000884400020080231041e49c001a81005140830929800020dae83f76db9e9b2dc581f3797f1d4f365b9803e570f1e7048b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000007002a000180011002000ec860000070000006000030001000000620b2000000029c00020062000000200001000000a079fc07ecffb2bd90fae813fcd8000000800108020028000400c0783f80003e0001e0212a3b1200001c2200421e10020e40014008100886c000000330011907000000040002800040000100000080008160073dfbcff6f7febf7fffbfb3fbbdef8610218048400a040002026022108230810c024200502000101301108417d1dbf13278feb17861afdc59cd2380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffeffffcf81ffafbff5f00000000000000000000000000000000000000000000000000000000000000000000000000000ec0007e58e9c0802000000039500006904200,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_2 : RangeCert 1 23094 11547 :=
  ⟨t1_2.piece, 4,
   0x2a8018246da01881c00a00ac14932be3ba41e5847f3821ab20525cb92db7890fbf800000000000000000000000000000000007ffb7ffffffddfbe7f9c3c88002008d0affc37ffffff8e03000390302000106087fd6083039f88068f0f1e1f841000002000082c00808101427d64d3793ab74fba530de70446d0deb533a48420590a085014681800082004cd0080082f1808000145434070839dc5f818a39eacd9983f4f304467dc263c77bf0517eae6671430c3c4a2bae6e1a05fdad386e79f3460686f60eeaf82be4506002f4acb8ebf2f0bc14004007df0400000000400000000000084080000000000000000000000000880000180000000400800000000004c8001000044000000000000000100000024fffdffee750bfe7097ba3fffddcfff3fc9daf38e368deb811ec60441e383853001fbde908392ecc81dc3b1f71c38bfd59f6485c1443bfe2f7cb63b858f7fbb3ffef1ffbfffffffff390f80ee55c8210028e20010c18000000000032e90088fb3edd0fcb844f029a1401941a4121c001e0000600520002e0600c8800004300430c20182c11e4b4050020307032906a02ac03c0e4888860040ff9c7efb71001931621102348f4b020845201129242d0916a3075aa5e029100730719b0d6f1d924543037669fc4a41a0061243dbdbf7080f2b28f09ae7615844008800004200803028c28420082400828091234448a0a1020000420e90159a242168025088000a0c2a311151820617997c5532d1001f400cacccfb37f2cf774df5ea7c7febbbfd58fb818ef17ff5fff64a17c479312b067c1082858a0d11bb019719e44299b8170f2a091c8902d81b203e0012201580369205300822e60080650f726920008111085b176422480c12201000a2019aa920003054444c18019033e00854c8824029c6a08802418662303a620f428239f2c58000a8688347940009740015020450400602c84505700a0641428800248911940045290003aa807625432c59b4e29d4b0cf710e9fd31d1d6aee57dfa5d75f9fc674ad1c130c990d3b0430d8a68a38c181550550b82dbcf3602bc28059503ff5f6907f5fbee84defcd328d6bacd8ca52df887bb58ff78e8fb93b7c3e7efeebab43bdf4000c4fe480540080000077bfbf7745af0082888003b002001eea7fded2fc0000000084001f67dc2d7ae72f53e50001011030801805ff9fff7ffec582eebb7bf00480005fdde7f13cce835dfedf306e8eff0dfc1840facefc061a5589f9ee3dbd07263b81037f7ae02517bfb3b38df25268d0210185152016a7baf79b5f0268d9820001000000000000000117818f3610906d53722e5fe5f86fbff4004788ac82e74c01030182023f242c078c6f1d5f0cc649060169321f248826d129ce42444064772290193334416c202488a0000800000000021000000000040a400820000cc0048800020400000000001000000000000000eb000000000000000000000000000108000000019800800000400030000000020000000000000005010035801603c61f46a382632493299021048244111ab0e2202227320381484018082090101247f400000000000000000000000001ffe000003ff5bfbf5dff0000000000003a3fbf9ffe07fef6f00000000000e7ffffffffffe000000000000000000fffdfffe3ffe0020000000000000000000000003e3e00000000000000000000000000000000011bb800000000000000000000000000032e000000000000000000000000000e5f3c0000000000000000000000007ffe3fffffffefffffff0000000000000000000000000000000000000000000000007ce000000000001000000000000080000000000000084000001002004070c01100000001e8000363ab3ffffc094a2cf5fdfee00401240257aafef2517ff410a41401e6ad9f042ffcc20000178a980108bed6ba6140c16bfe7fdb7fb50aa100b5d003fceb7dffcf2a685f7a22f3fdfffd1151dbcee04ad6476bab5690282160c2a754fbd2b256a3a2d081c20543f56e4b2709c10d408417777144f6060810284840b10200040b5df5d671113ce0584902d0a205040002818000000000071825464494652dea8ea2db000c00082bdc52a51290010ebd9c52190c4800c00000003f467913a37a3df20802002607711350925011000236b3882c3490504110042002040006643029b4740002a7001400130e068e6f8bc78845602564ce144e7a012c00420490000448c400080a400224444189656349233d52068b959a919d3e1d20e72988e80de04c0399447432dcf0c838ff4297c990005f3ee20ed606dffe47ff4fa3e7fbb173812b0642e204015201847dc34425c2b02061854404c4c59080a2ac189290001848808020c92e6fe7e3dda31d889a30dcf1000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000008000030000098300000400200580001000000000000310000000009883d800020000000001800000e000f00000040000000000000670c098d7bc4c80000000000000a18000000010000b08000002a0000000800000010000000000000000003808010026201eb0007efef47fff3fd7cfffffff5dbbffffbfbfdda3fceb9febb6fee04042e000300a0c000000289100001010089700c518051240581010b8000c02830000000a24400004040225c031460144901680dfeed1dffdabdc93ffeff9517c1f7b813f767fd5b7ff2506000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffff8ff701ffffdffe5fbfef3c000000000000000000013ee3f9fc8181fc81f8f800004000000000018407e9f7000207600080004000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_3 : RangeCert 1 34641 11548 :=
  ⟨t1_3.piece, 4,
   0xcf000441fb3e0726f3f8000000037fc8d002ff63afe251502031149f7f0ca100081a2f8a820000801c0005a2603006a89c3bde80c0fdecdfdc40fed9173926fd9de281aac3170155fb12300200491000002200000800008000450205010000211023803000223ef65ee3b23ffe6ef7b01102f090701a4d6f47fa7f7c3f7f78ddf3cbe773fffffc0a00c1cd10042123a110168dc01d00907e00a000a4340aadc1e2880480b48ea87238084004180371490c020a40044000088a0040484008ba400100100801902840800080406000100040890801012041a261a170c5a448422147605138c3789e4f8c487ba081256205170a738146a06909fff5e5dd2ff8fb953f7bd54ba4683ef2d87707131eec47d7e8a9df2eefcfcefeb49ba0c87bbb52217ec45005b09070d4a921c50f060c0284643a7161ae38d1ccc64c2004d18304e08143080410001f243c3008806420a0218002108c28444a201c72445e601008e99d204e5a0c0380ec33a46c3824e82821000340101dddc1c8f6bb4205381198420f18003000010c8010336090054001620a2104e4100054c409910084d020200002e0e1404070045a8fb24160224c92388d9896c81e4805038005ac2808a19aa4cc231fd8473bf8343566e7ecf85a2870d1f1f7661ed040486275205c50318012040108a9c80060fc69001a82071207d1870278b7c43300cc1a66961036597cf1ed78f66006c0f3a34dff6d9fa8cec765773fe6eacef3db7f26a9bdcff341dfca897befded7e70fbc166d61fff4d9686fc3f0400006af4cb99faf3fe36eb92e2b3e93e2782403f7f2de9c7cfe5851b583e111c7d83df5dfd7f53bb7fd7f7aeb23cf7dfbe5bdf80beb559ffbff7ffc7dff4ecdda249b818ddd46d5dc23fc0627fdef4dfcbdc6d7b3dba91f733cdbf2a234b10ff0ecc1d45405820a510001d5001fdd880f9e4be0fedeaf95e58fc5fe0777e508ad6fc3df7b9f62a40b00000802a000000a908902c800000000000000000000000000000000000000000001803ffffe000000000000000000000000000000000fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000806010000000000041000858bdffbec8c09625efdfbfdd6ff7f800960926f5bf6f2f6c3ffaff008d662dda3fe98f80edf7a242000133ff69da10204032900a57ff69f6c90a4090d097c055027f5289f225d016737f1256a53266f3ed02288a1c3a77ca9df5a1042842d9da769dc1f9406d3c893299047f52b24c121216dde1141139a0020e10f3dd910891180073dbfdbc0289c20a4f54fb20041807c89f1c012090204400020800812c22756f4d56f010c84f027109fb109ea06088ee0121e292ac833ca1284100054e6a725c5c44900601c177021c61751a832050042342010e6415cb119b8000080408421fbfce9c320810c421bf13003b7d2c148660137755443b810fbf6c02df7fa7d7c202f7baefc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380080000000fc28000000020000400200000100000500000004fc201e4f7f010b5efbf8d5211f89000060000280080fca0108000160004058000813c000000e02140a1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_4 : RangeCert 1 46189 23094 :=
  ⟨(joinPieces t1_4.piece t1_5.piece), 3,
   0x23c5c907c09ba3600080083704d2443b7002a52230936b200a2882001482ea0003405e9dfaf6f6fbffd8df6cd0400002008020200000400a402000023befffbf060911affefcf0141fffffe19c0020049ef694020000211203081170080000001fffd1309532c52203183b28800000160200200046c10060808004000040420000001510000000880000130058704880804090003949821702d412c00000849d2b545098c6458400124c6add081a18a3ba5eb39e9a018024870082ed01cfd9f7aa948ff6fffb93fd9bf3f6bfdcf6fbea7ffdde1eaff71ffdff67f7d8c7be585977fffbf687fc8f7551272c03fb3a6950f40428a01661919d88312628683bc46c95b1b39c1138280055c265ce984180a000c0f40401b999944106c14a81c47986096207c01bbcbe07f08298e47163586505d02c00ba406e204680876b8227430046114784000084062e508340100c0b8049322001502a494a00004428010540686370010158409044022360180c014830014080050011f420d042d9c118c0008840120a52040050611050081000b5111001a0a30815688830900500851042508a11bd0cacfbbb18dd46ce53d9d41993ff555bbe39e5f3c33bdada6b592ce3f855756e9f9da3f39df805c718dac69d0fb47fa8049ea0f3c523001210e6a2d2c4cb24007e921042217f916b001a3b07b6b8e5999dcd177a2bc28c6d6aeb53c27f5657378779155ed7fe578e059b5a7fed77fb9fff6ea3fd12e0040000048f80000000008000003e8ffefedff2d7e87c73ffb9fff9fd85bef10a476ffff7f3f4e5eb77ff7da3f5b7e636ffdfff3effdfbfefdfb450b87cfffddd19f3e295fff9f5e3feecfffde7f8d47f77fdf0dff8cf7d4bccbff3cfffd7a93dd7af970fdebaf3d5e50dbeb06340161ed74946f8f20966b7df6cccbf9faf88be7cfbc7dfcff2386cb8ed6fd7e52200300112d2bde40180c000000000000000000000000000000000000000004006000048460480301000000000000000000000000000000000000000003ee77fff8001bdffe79ffcebfffc00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f010018059803e8c085fff8f7c6a012c4bdfdfbe6b7f7e0fb7ff77c8c45120d8cfe1febf37fe72521941f497448900ffef40007101b5fda768404081690157e09008517e755d9c4e603c028190079b5b0f7c19d3786d5e475a8aab43bc94914450e8e9dd53bd51493b6f7d24aeb0474fc0a80d3f27f12041d950eea01f8006f085104473bef0b85ee08880cb7b84061182200001e3dbfdbc016f1b3d67c408427927cc1440224400016af4c89ec4813a24000470408004140040051620016ac7b5222c044860e51d86880003cada09e58a000de593400500020a00082da812010448800063420000014001005d0686400286080000079084000240040080818104de0473a80010330a32c54107dea1c382140040801028850020804003e68117590800f9a087b020f906fd416d4b7e41bea0d92d40045f0017604120200fd01f76194cc8c864802be00bb042407e83f67dce9434ae022820008027dc55fbdb1ef04813030668060110c550180117dcdcbd8ef434d8262df4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000008000000000180000000008001a200820002000000000000208400000030000000000000000006000680000002000c007d800000100000002028f9c00023800000000008000002000002000021a0600411000000100400000100006c04e80000000408000000000800008e65810003fffd837feb7efffffffebffbeffffffffffffff06ff5befffff5feefffff80004f9002902000000028008200000000000001f2014820000140220000100009f2005204000000050010400000000000003e402904000028044000027e5f3effdefe9dae3ee6ffc3abdede6ae750f2e7dfef7e9b5f37f8ab7c4d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffc71e10007fffffbffc7e404ffbbfd02e0000000000000000037bf9ffee241ff7fb3d800080004000000000000e3fbc3c733c00200040004261cc000409080000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a1_6 : RangeCert 1 69283 23095 :=
  ⟨(joinPieces t1_6.piece t1_7.piece), 5,
   0xfffffcc0000380033c7c0000c01800000fc4cc0c240910010012a008eab0fa24936f00a00400200a0842f77bfbde8137107c3401235814ef6a51c20076e65602056884a0020040000001041024004000440202c88862009007109000000848000410008800080080000eb3dc011c450c01b40370247000ba006917771142c008e7568182e32e0426242111805014300095ffcfff8feacf681c419f6a38970de24b32e1ba7df3fe7fccfdf777d7ef276ffb399d7fbd76ef47c66a04283020c864086d98825f370e8291042dd0005bd870a800c08d0006086e6e741d02dbbef20b818912003204400c780e01000220c3a846f40c241a0d05028817c4c765089190c54b170a8000500c0809a00e0410815208100cbca181ec134c38f59bd701951010e0838011808252ac091110440210248095e1590856860ab08c0855008347348100309812002040511208208304818282508be422f8202300802008001b010041243004d01ec5cebea97def7570ff7ff1eef22890efcb318e5109f1a4e86444a18290c2cc987a7b8b28458000340091e91269427d91b0582045029603eced02f3586c7c34701d6e7000f13b0377fdf37e02fcffd48a000439010c5ccfb18d86679e2feb75c6bffb7cec1f6fce209aa69be880ef63ffffff1df73af64fa7727f039ff3fcfef4adfdf6e6fff7ffcffcffe741f7a9b67a7f9ffffd7befeef7ffd7cf6c97f3dd39eeff3bf7f777fbe23fcffffffe6fafff3fdfec2e8c8affb2bbfec6f9dfdd9dfef7eee0694cecfbdbd77f7bb7cc23dfffef7ff7fdfdbddcb7bfc9788a6ec03650100000000000000000118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000886c215b1b16a331362e44bfe197c084a26c97c01487340628bb83c86cc2789480912990593a376802fd007993926d05d800046b2aa86fa7f8ce446b53ebf95df553ba6da2a892f4cd35b5baf6adf33f8748513d8bb76db2fab0f01802025b8042b02d80581549d6a95040101011080000169c542800011080ff00bcd8412209e179708884083280780000482c18546ff4f6ab7008821e10400000e8001000418a5e02120c46a00000408104881100200070001e2e72040000000008ad182c9816fadcfacceb2280208020106ee82e680d0d08c142c02cf04190c285809c08680f5037f0c150ec02edbfe1824180594bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014004868c0000001000f0000000300000000000be49feac870cffa53c36c09a282ce0248ff5620098026001e014007c000a000b00020300058020200008a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m1 : Margin 1 :=
  ⟨3,
   0x7e4c5a57b0000009c08000026020000040000800108404400000040003000000000008cc1400860890483900100c82080c02d1290088414882100303101988a17ccebe6fe7ddbedbd9ff2fd9f7ff4ff4b33fbfdefaddf6bfd3f3bf99ed7b25d182b29aff040a9391b181225ec1b59321542e8eec69487cbb559803d2332de7ab8613ee74e6343c9ff5b9f98c97697795927e829e07f7310cf8000016f414c090038a2460411445110991018c4002086109008608b40d2121ba290219a04440808c492c044080a113891270e00c51ab80021082c0402006180c81c00108120216a08c1150402800800124f4b22b00e188448ad5019024082043800502c2a00cfe2af90a906221180c20b0402c84b8003d221182280040004c0a40020ad6209601718008116bfb6ffb3ef6e2070ca6ff635a7dc9bbcd67f4370f2cd6c25ac65de9f831530982c7358ee8e5fe7fde5a97f7ff23127a3ba0e8aef5d28b53694085d5e9fe2d8efee6efcfbdbf9f37f9b5d71a73ff657fdb4da8e6f6f6cebf6fa77dd9fdedfbd08f6ddae3effef43fe4d1c1aafb149eef5b9ff3fffde39a7dfd3aabe1f5e77b76ffdabea9ba6d2d96cf9d569b7ef919c7d1b6ea553b7fcfe9aacedbf2f0fe4de35ddd8ee0f14007a168575efa38ff6b5ff74fb7cf0ff0ba188eb6f3dfbfea58d31be6dbb68739754f4d95febfc2d99cecefc63b5f39bfc3ed77fff31a71ba79246bb943f4f575e67e5b0e34ff8dff78664f9d7e2797a3ac4546e9a46b245b39c6f65c34a6361fa7be63b6933ccbcec552619b901441a87a63a7d2acbc5fbc04f4ee6dd3f999a1049270e1ae0252e54ffec69f4a37f69a6b561b26470064f080de8b7dafacc7d8fdbf9b4dff7d658af40a467488c950eb8e93ef6caacb83893b0234ab767d2212d3cea72ebedde574caaff6177dcffffc4ef565ffbf395f5af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000208200202404200880440804240002840a45a0048a12224001a2908000a0a050a00441021c00007ac437c33cf45fda8adbf61fa297fbdbf11d1bf19252fb258dddbffe5d6f73a9585c2f5c8b8efde33ff4abffc91c499fc3c3f91443633bf458023fe0e2473b4d2276ec9281964d203dff4f47a017f8309082c2bf00050500108183535a856444655364419200c0ce282054006000402281b5729491b91180347e488019a89c45400014000a000001c8000114852410141d3551496a920c8880948826b5029aac8892209ad00668455054410008006884010408110408280064e800cee4444a304a3817ce0ea7203a9c84514900ed5c8a350a48c88b22254000001362285500da8000047ff81182800208c100b80291000002200230000c0110c0030101000002000100000c2000100180092c7055050241a24c8071dd000c30c31a027802775041a818e1a212c0ee9131fdb75705d33e6ff9c057fff1efdeffa0fff591feeafd43db9defebc69d028608d8249fd3126c42260502111674121520108a044803d82241984ed46802c93590f3929923128ad050f7229a97adf0019b4136e00db04c926660d8a2424be17df5912387e487298a80188740cf4feec3c1420ec49000220001208081084008000094a0200256e001002408600422308050000080188010000402e240003c49080005300221020400400eda0001e02848024488242002c2548903210a1021c6422000430009b585221061601802a00875a800800039f720b842ed213ec1590c00399e0518b45831b5e04d561c11bd400d917126b4d4a20004973e5a08200aa1603c2080144a88303813f08430a2c313a104d088cc0005e08473a083008cafc31974a078356d83fe03a86e9031a63477dc5d26241eb86a20468106391ac8089cac64083a8682a388e23090203265da4b5d3b2fca7be80d428ce2643e0000252afab1f79e21b018709eec0c36a8700cfffbffaefdfebffff6bfffffd07fffbfffffff7d97f7e7fffdeffa7ff3ffff0ffbfdfbfe83d21121c8fbdff767f6bf21fffafffffbfdfc7fffffeff7ffdfffffdfeefbdfdfc3f1ff7d35ffbe7fffffbfef7ff7f7ff9febf9fef7bbfffdffffffe67eb5af266c007f402eb408000000080000040180100002000008010001000000000800000030000400010400200004080020004030001100c0802846304200187a3de5842d502c0c8ba40094200f13206428c007812288d226086521b84813420bb2c021300177ffdfb98ffdffe795421a7fd8afd3f7744bff6bdff0ec5f9bdfbffc7edf77ecd9f79adf47bfec3ff6552fdecffee833810618d2308a0909da8743302c1809aa3d80950f0f280e24cc33001608f05c4aa118342093620082a10030b1944c76102320ca0e10bc00b075c110b1f102693f0fc03c0062103884231121215345e03101960008470010e0090114002a12a1ecd9c10061450258400010bb0106304992880036168c0234820400d014cd4c2419e90862c16016862041e000057a906000280c105015bd4d280016640ceca034f503004b9008284a470100c61c00693a000b8509e841204a15f2280e231ca05821f0028550e01e0e303041911b30be4001809100490a3845881a21000cc225c80fa840a8ec0928d02c10063ec1703541220020e444d0000448a10aab0021187dc665b7e3809e8d2f6ff1ff8b96d1e3929a2564d3b51b07d5c72ae04ffe87081395dcfb723ea2e27f16ea9acc3b08085fc2c397f2f0e35df7ffb6d65d2f8fb4c9efaf66e5f4064300afbdef7d251f5a8c87e6393800983d3aae832f991697a8ff0e3aacc7ef06c0317f8df37dfc06f2575abf0f9b5f7a649c3b3beac57aed934f099a814bfe58cbb43562f535eac2f06cae532656f0ec1fa54176403349804a067d7059804fefc0dce961f50a1c000002c00ff99c23802f7cbf400007800ffb71c2e05bd98bd00000000000000d800151f75e02ed878000000000064003080e470c2001bfc000000002651c0000000f84e45002078861000003f80000000079fc0000048123ca04210b87d000000a80000000197800002041a60000c1ce04000002000009029900038000000000e2f0040040360000fae83a0000000000412f00002005000104fc1ff0001e0000007ce20018010003ae08000f004000000000000000000000000000e00318040400000186008410f0800000000000002000005000000410018014394000039c1401000000000000080004000040e702844c1231880000683f0280004e805080cac980e8080001b807d05de002e20aeb7051f20001c1be37255105718f4389579156013ea590d7f03c7f3bf8abf92fc9dfde73c3b375fc30dd7f5a5fc9dedc9beb0fdbc40587ec71d4ec94d6cbf35fbbf0efc6fd3f832bcf1fd807f62215276126d8c0d73aa1f93e1071f8def233b9d165b744fbffe311470bf1a77bb3fe10cd4a03dc80745c30e346e481d2ffbbe73496aa91177e65a35e4a2d57fc81ddf81c3033e9c87802f6f472cc32017aba1f03effee750838c2445fe11a60c05eee5f0608a26ff9e1e05b87d5e686dc028ea4cf1bbf7fffeddfffffffffeffff3b7f0bbf5b7fdff9a6faf7776ffff66b7e4dbfff3fffff7d4da73ffbfd1e0ffe6faafb7eefd5f3f9fffffffff27e7b76fdfff5ffcbffbff79fffbf7fffbfffffdfffffe7fffffbfff7fffffbefffffffffffff6ffffffdfffff91020000488000000000400031203d10292008019641422224000265206c900030000020ac96300100b87c0064154120440a83018000000003606122408002800d001002180010200010000008000006000001000200000104000000000000240000008000004408000122000000000100008080f440a4802002590108889000091081924000c0000082b258c004024000000005008100000000000000000c0184090200080020004008000000800040000020000018000004000800000410000000000000100000020000013defff39dfdfdce9dfc9afbbffffff7afddcde3feefffeaeaf947fdfffdc7f1f64cc42a0181feffff687febfcbeb1dfbfbffbf1ffffbefe789b84ad7d7d9df4d7bced6f7adcff7683da7a59fd3bf850f4d9e3bef6e22ff7e78fd880f3bfb8ff79887b5dd99e0000007e3c7e0000ff0ff800000000000f79fe001f830000000000003ef07e0001e0f80000000000000000000003c1f003e18000000001c2fff3efc7f3cfc0000000000000007bcff0000fc1f8c7f8f3c3de7f80000000000000001e0f800005f1f1e787f181e0f8000000000000001e100000000000000000000000001fc00003f31fe000000000000000000000000000000000000000000000f9e3c0000000000000000000000000000000700000000001e7c00002000000000000000000000000fe000043f1900f00000079e001efbc7e00000000000000000000000000678001ef8f1e0007f18d8ff000000000000000000000007c6231ef803739e00000000000ffff80f7fc18007ff41f700000000000007ff07fd0003fc99e00000000000003fe7803f000000006fb002998000708021000000000188006000112000000000090800000000001c1c0ef00000e380880000000328110000181800000000b0080002000000079701cf8001e780300000000003730188000226800000000031800600000003cc007e001fe0f8c0000003df03c0000622800000000046832000000000000001f8f3f0000ff1ff0000000f787f8001f83c000000000000000000001f78fc000783e000000000787c01f0c0000007f1c400c180000000000000000000000000030fc030003bfc000000003fffe00000000c7ff8003ff01ffff800000007fff0000030000000000000000000000000000000001c3ffe000ff007fffe00000007fffe000000fffff0007fffffff8000003ffff00000000000000000000000000060000000001feffc001fffbffff0000007fff0003ffffffe1fffffe0003fff9fffffffffffffffffffffffffff3c0ff3fff100fffffffff00007fffffffce001fff003f80001fffffffe0003fffff3fffffffffffffffffffffffffffffffff8f0007ffc03fe00007ffffffe00007fffffc00003ffe00000001ffffff00003ffffffffffffffffffffffffffe7fffffffff80400fff800100003fffffe0003fff000000078000007fff000181f87fe0ffffffffc7fffffffffc003fcfffc003ffffffffc0001ffffffff00007ffc00fe00007fffffff8000fffffc065ff1fffd1ffffffffff83ffffffffffe00001fff00ff80001fffffff80001ffffff00000fff800000007fffffc0000fff807f03ffffff83ffffffffff87ffffffffe00003ffe00040000ffffff8000fffc0000001e000001fffc0007f81e007c1e006000e018001fffafff00c000100f0001ffe800007fe03fffffffe000ffc000001fe00fffe0003ffffffe68078000b8078003ff01f0007f803ffffffff8003fc0000007c00fffe00007ffffffffffc001fffc0001fffbff00003ffefe03f000f801f003e000fffe6000fffdfffffff0007ffe00003ffc7fe0003ffffffffff87fc0007fff0001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000800267ffb162adce05682d90010a005184011c0640051010a81840401188007344301ffb5f77abfd739ff71fc5ffd76ff6fb6dddfb43ff20e5f67f6c810d895c993b9d4dbfa666d36ee9f62d75fc04b3c6a99068fe58d867e5e16f21262c637f8216ec9c3abff888350f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done1 : Clear 1 :=
  closeAll m1 (separate_join a1_0.clear (separate_join a1_1.clear (separate_join a1_2.clear (separate_join a1_3.clear (separate_join a1_4.clear a1_6.clear)))))

/-! ### Residue 2 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_0 : Ticket 2 0 11547 :=
  ⟨398,
   0x1b400400034800a00006020591106d009ba028000000002842184d901b241f449000000100000000010004f5b91014000000018d93344050000000c3e8d2011880114944089001000be44050000000cecb11522680100000000003e206868400040001dd300c90205100002164ac7d5e101000f4404001a1a10001000000083ad08000000102001000000100303d10100003ea64a288400c003eaa4800a48daa0013d37511201e520119314c0f54040000fa99228a900fb5f5535f9514005240217408000002f1814dd04098a00014500010000000faa9205444de2a2368183681400010050a248f00433406224710080001ba7e804000111016260100003e2044489a10001000002226e81314000f8a2a6e81f102920d040a6804d6422fce820d040a889ba05b2dead2708e2c6000a000e6e0527cda05000fa80b3ee04db02344d,
   0x3ff80001fe7ffffdfffc003fffe018000000000007fffc018000020000117fffe6000149a1befef18100000000000000000000000000000000001c86f25c100000000200004bbb18df8dfcc40000000000000000148d9e36,
   0x4b6b20d326c53b4036e75710100011805150ec06127ea579c5cd2d8b026033783f89b9703758a860c0001900100a00b854813c53156ba4fffffbffedfefeffff7dffff0952ed2dfe1e010000041000a30a10041a33877d5feeb8713a0840b95c5368cd6d98b861478d361cb3fae663b35ee539c4633be072b1a26c003000004444524204100100038880012400082a00080020000210100004006c2864b044c266c02821a0262a02af13d120e0f1e10200000480600144448f6f79f97bc56041e1dd6147ded3c70e25874e39d4c373f5feeced9f4a2e2dfa0b404a105500ac0380021441a70421e90c06eed80da09a20bba201249542655080abbd329f6e134279286ba0c165586c1b031006ab62830090306133a94628880401b000894004822000000001204408003141500201a00002000001318141a442440850070a8c083784b29040041b100208105010202380184206088040a4490136fc10728b0b79abd72400228582414109060852771414010d2242ba2080b06ce817d554b75b988365bd36d2d1be38aaff31dc3fe29b4a495c3fab02f6d077bab72698fdf407320400c343800488e3775000060b6f2f00780c10a302c3823c6af35be108ffe01605124a81b7ec803c0db14442cb2b871209ab4098ffdffdd8be5fcc2b5c40ca609613bc665c203cf9eb99c7057d813c60e9f8020658be31842e018c3030882318383c957645d88b74849e14b10b889a0001947a80e6003d5590c0a249160033015328e690c2c808110df2c35a20c1046e25910f08a38cf62046927233c420059de3004c962009d2740c0,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_1 : Ticket 2 11547 11547 :=
  ⟨461,
   0x3e8800000003080000000000000080dae23e10335011f1038f1028020b040000000000210000000000000010019abe203a5820011e101400000000000300000000000000008000038975804034bc31ba2060420000000000035200662c1001a081c9608004a4790288032802cc417e987d310c0100801000000000e87802353a3018600c2248b402000000000000072337b20201e1300c22b40400284000400000000000003e9001ed387ca000c0ca4084d54368100030300000085fa20280000006c2582001bd101400000042223ea04490080c15820011848f2404802000000000007aa0201dd308dd1640000800399faa02000ee80800113420002000008004000000000000000000bd5302c5451002000010000ca40a00009e800220aa80000aca5f5784c0e6684000400005688aa0400e0e802b410000a28b54000800000039be820028a000845408c67d54d5340218509,
   0x1fc1edffffffffffffffffffffffffffffffc07c2403ffffffffffffffffffffffffffff80f84808000000000003cffffc007fffffff2210b00000000086fe322302ffe6726720100000000000cd58901c000143f7fc2140000000000000007f880000a03fefff18733273a00e4002dd821a87,
   0xc81368b3f7a2ffc008800043a0a0f4380bc33171ef8ee694404bcc3f15b4c281d8c13f430274c4661e6f4c940080ca4003c100600408101028029020c2103008350038453d39de2186082fba804423c0880b0b84c919fb088210090b08fbad587bb1445e07ffe0bc53daf8249fd98fbe27f38502b375421810440a790f06140a0095201aea101c2c9ece0145c2efdd8702000d4465ccc32101e4209a23fc0b370019010000202280000008024418a441ca0000d0ea082000500a86071112b4831c8405008278a2a9c60a49393c000021260000000532001b2f01e20a30c2849c008110287035c11c70d101d35168c14a0250f786387fffffffffffffffffffffffff71ff8ffd9b6fef37ff7afffdbffffeffffdff5f7ffffffffff3fffff9bd77ffffbf80000010e6f1a80d9ba7a7a51decfcfa3b4e80000010000001000204600988313059d4082000414077ff8e8ff505c7fed4fadfcd3d903eadd1c44242763d2b85af11dcc4054e84a615907831ad7114cf2a5289e87e878eafc9d5ce74c64f67ed7a3f163dc108cad476de8350000000008c00148010800410000050400101210030000000a0409001006201200a000904a1100a10000200c00200006201018880202002040058402901200255a2b709a120a0a060e12ea6b42a880402a0723a0cd10011d09c4cc413800043091240c2f2216c84fc3000078a2b200834021d01c40100e091e79d86f3867ab12400b0be8213bffd7f3ff83bf60bf71c7fb788deddbec7ee706fbfd7b8dd28068e9abf3fb7cc5efa37de78bb7f1ffffb3a95c7df5ed2079a84480a281024a002a38187c9f02cdb4a63541fe6d0f817451e17f7f82190150ecc21e40d0116d81e0c737e4160611760d4529471836008a7116841a21801c6a85ddc4d49046a08414801690d74b1622813f06efc8a2ca955efeb210206121834521427fb83821199f228aa3ca211c4968c002670135f6d80006b024418040a2217500d84804100c0227851c1e888000968a04811a3b6519000a90c0081120a0c1b4e54482d601d004905b1803019821010d0a1d2001c801302c0be84d10425e98808902183020aba11a00c942048a01402201da4600358000c144008224220034300000203956080e0c026fecb43220a30084a11000001180018011f201000581c8b0400901230a00402400041610181642a2d5441112057681cd93ee3d2147e645ce000e0beff338a383db251454e109000df8fc47e941ddbdbed9130134bf78bed7fbfc3a706906970671e1ac712161078e58139fde7f319d85822ac9965ff926e54261176d3f56f58e3000463f427a35b86965ac46f87c107789183deb7bf9b48039c23eed0774d00e29dc5a47f23cd42b2dcb2d1479b4df1eb26f714fc2798a60575d868afa018c51c83dbfbfa65c149b96667680a00064247f47c1ff9eda77d28f3b2f4bef6e68c593706557f1ac460284f413f644692807082e679338808c25ea73917b511b086ff2871ea2007de1f423cdfeb51f0c344219efbf16900c0a8edee6b3b067e3e7861bf73f6dcddbb77117731fbb7fffef19fcc7424e7103e1b98012fb68b6e616ff749d7d14d4bfc6fb5a3b260cc59cbcbf09baf99043a917c9b807da3f7c3f701f901992c2ea0067924402809a080e64000240bad96b3e0611c200022d01004ffc401b62db2226ff135091ce38ceb4003c577b5ffe018860befe53d13043199920021c217600a0f2d6ffc610402038fcdc2276804dfe349bf7f90722d0a57e455ea2021d0d808e491868b9b7f4c1808c42758a1930000640339fc287ba19cac61d92855004001bf28026ffb98c702c1207ddba1042fffcede5507fa4f0511d38349c08418001ee4e6427002399c70e07c0c3c373823e46f20c30c1f79e8,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_2 : Ticket 2 23094 11547 :=
  ⟨347,
   0x1e4f27110920003c0000000000d8eb20d15f103c20d579da18802001ecc12728045000000000001c7c04037d491d008016004000000000000007035000001b29000c000925038860214a000c0035200530560800d040e4b040020a640f2c20080d541d4d0800080007dad4e8c74c2c00000202c3cc0784c001820200142000200000000000001f48b114000010017ea180824aa210420214a0180000da4eb5a0239fb2606620018071f06827a8da010c280000038f8095e34810000004970008501b23680044800018400018000000626543290f11144042ca610400a24a601ea3682c0108420500001b014182005a9000000000000004030800000000000000000500000026d608418398000008784f1,
   0x3800007f40100040fdf7fff00000000011ffffe02ffbffefc0820003fffffffffc7ffff80bfefffbf02080000000000000e07fff7f003ffefd0ef09842ffffffffdc000001e80027bf058079e480000003d880186ede0ee364af600006814f99f820014c0007ddd7ea2de5ec8,
   0x1bb8a0405442357a858ac74bae2c4e30246c54ef7dc93de3523e2f9477b199efc2f960040004a2209a030000024a0020004890b80008000813109c3230400e5dac14513b86212320b44402311ba01a978fa6f8e5cac13fe69b5b520f8379a29ffee5ec7f004efda04c0542c04c0101740a0e05ee2c1050950bac4c4c0cac96cbbf4bab6580842840dc07182bae10694244625c2a200152000510d8c41410210185110240420c18383008851d20800b88a10000102c20b308082884821a1b46fe600014c0a01e04c0dddcfc4c384c020099032700f2b013a224f00691244008340602ba5cda077c8afffd59fd8dbfbffffbfffbfffffdfff9fffbfff7f7fcdbbfbbfbeffdf7ffffeffecd7ef3bfbf97df7f7fef9fffbfbe7ff6fff7f60633f2f5e403004021042484410827b4fe7eef629a602160fba396787c218c5f520b7dc9d56c4725af63582100010000001100a8001090400080008000002000070118000830180240101000008040401ac300006202007221050b58008808b44960393010082a006c022000c1418b822c0800042c9c820782241e2542586c4da92801a37fefdcb374cbf54afaff1a3f9fd7f06fc9fd4f7fdbfd15fa9fdf7eeedf2df7e1c33b8e7af79e4641db1ff3c0344d83008dc3120d983118524a85401982ec0174170e2c42a07e1b0091e42e4902e5182a36a7cd5216d791bf2ee086154f82a5007c0d4c8c035a80af984005247860ce8110068c0f022743fc9a11e6140f234066cbfe6280f0221a0ca6e900098088000890c70a14058e040c00411502f02041340410e0224013c203900e06d0b01801b808302809842003012500301350068a010514108080c19000be3e1002c981001a106085000209ce22508440b040a40560c60e849000002a04e340800b1480b0057073182112f4082e01100811004820f18100292680bbb2e01b94ff581f83b56450e4f27dd7bc7b37ee1ddd2354a5ee7ea98ebddf6de7f15fddf775be49bea48570c37792f411a6da12e809ae57387eb4c4d02cf61f4b0461a2467c30b4ec0f393be21ff37e4421e907bbfc3c0881788a0d28097541f92d0f48b07cb9dbf9f7ffbe48045e6e6ed7eb742e4cf9c3c0f2ce41428f4b5fb931a2108c602c0403afa000e30077207823e7a7dfc1200d7f005211530bb3fff9e4835d163070bd7b924a73ddee1246a83188116e3ffffbf1053cc41828300c3a78014c875d9833da0a0249f9afa7ca001d2d5751764ebeb739e03e77f6680a1903bfe00cebffe42ab0f610914ba145e007f0a86dcc263cc0f604a09e850304e33000c21269e5f6278057b38405fa8c14f7b01518a8c77d4f8120289501a6a6403f13404ff4a62013f07040e2020e641ac0304caa882ec01e3450e783987226ae06f2beae602cc024efff255faf7f0a829153e4202dfa3a33f93f84207d955c0acb0001a80038990054d16f60419a201d0080f80c08d1ca003a29149ff58cf4e0cdd70226a19c200e4bc9e58014bb70f802fc100008100100f008583749840000345cfd3207d8012501063231f288971dfe5704301,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_3 : Ticket 2 34641 11548 :=
  ⟨406,
   0x4c7060c00000000244be494a80da4481e100401119e001800000a6e7211169d20eadc8928b410860952f11528008000104000000294d64781194847080003fad0a280009c52201000eb4321400000000086000c000000000077300096660000660004000000001200b3dba4bd101c0000005010b7cc900270000000080191c850080000102000000000607920b382329420000028200000000000a26029fa2a44a1460000201c7c4021800785a5a19cd108bc1108062856500006194000000001256878d2c406eb103060000000000000d97a60000009dd520a850000028200194640008028003000447c749817da408004000002300000000000000000c10000cf41cc804012840000000200517014fd15214020000a1000000000300052f44402eb0400000000100000000000001000,
   0x1fffffffffffffffffffffffffffffffffffffffff001fffffff800007ffffffffff8000001fffffffffff00000003ffffc00000c33ffdffffff0000000007f3ef9b4001e7e429003400600000007ff6fc007b0ffbc7940000009cdbfe100000008200000087efbadfb0000ffe3bfcf99f,
   0x6b4812020002134313844011bf1dc777f78b07505cdfbed979f4682834b0f67e791961e93a31fed254da8dcb010000442064005810448008000001b982a5812488c00080b592c24c408680309304e98440022e27219b5c828fff40322737f26a1ac708e6966a6f41bf758d19060dddc82005a3daa442c002c21dcc970ec1477a600a20009692e590c8a1629c225e412819597d50012c4002008121c9be00001088a4040d022000040050002c80820502400001e010a8400000000099101000b0a80001c0000003804110b400008ff4ba00402f37fffffffffffffffffffffffdffdffeffffffbfbfeffffffdfffffb7fa7ffffffbc0012bd485e7e179f804009000001802c010c70203d0abdc7c8fdfc0fe68d94b5887d2a380a0de773dc4c556c7b7fc808f9dd87d9175ae948b487ec9c7c002543001001388008423280014024006000001408000001008c0000001200100000024041080008200100200940200000000000005c08000c40643c312723d194da4eb40a450e400ea0d2053220404074c2440144b18cd0031536602006eb8071245b8a062a32409ae04209840ab250ec1d0bb4f21f7e2ec553d829ead12c572dfcca1d6b107ffdedd7ff7b8f77ff7bfdfff55e5ffef1c5b9fff4ddf32feff265fb6b9e49bfffa47179d57c7c9e5547a892de7431df9866e1001f24a83a810f8d6158b6420d387cd726093b6deda2cd809b7fe01816d3c4d407980ec090c8a9192bb77606f92418d65d80e1048eb26179089e155f3e876a021316d9845dd66a9f481f8c962750fae99075b4b8378f69d5de44e1328be3944fc11c5950415416000b9310a401117022002940ac140410f0241283f8020a836b8bb6798201348a320a07580f404057fa0141404002827688a820241208b009400004f088280bf219a4e1c130008665e036f102027688940e17a39004f20213880030755b0a29284c7c808ec0098d00b0a8e8905587e824e54510341a4c062a825a2d10c4808eb441c00121f090402a62110da60a03105440247a168c76120243220cbd221404fd129af79cf048ba4fc01ca021000e10ffde6f5dfbdb57459059f5138e02fe044f21f3891332a18005302000003403ff5c57b21eefed880f7d01069c44490bb8ffd27d4fcea3b8ee2a100a8476e9bbafbf8ba0c80d8521075ec8819a3ffb75b425e444bfab18edcfafb03f7f69b37ce90dab4c0a9220221c708fd701de777b00fc67e01cbad6dd76adfc2900dfdd552a01ff8272b3fbc64ee81ef8add0ca02adade8f11e76f5ea0d0d85ef367a8f27bb1aea0ef4719e0ab65180f95fd3deb29f9f35efcd3e8683af16fb75abfad1866ebc188ef75dc3b81261b2f4411fabc0c3032c8186dc36fefde7c5fc9fff77f4000001942af3e7ff8ff1fe6e24fee1de3af8ddcfc77fbf6e33ff1c02d2a7fdb877ef7ff98f37bfff820993dc85bfe6d73fc04c7af3bff43c39af2bfd5feff8ce405107c79c5ee1983379f80801f6ffe678ffbe7fffa07fffefa00349bbdec28de950b5ffff88513ef707ecfe5760007a07f29fffddddbbc37f916328e40eb803644292dc00d21dc412cc0774000066c19fec1e50392bd4e0fef43d4003900aa4dee3f261d68033cd418095461bc27b951dffe184c391a008106dc503cbfec1c18e7c81e880373e6ebc09029c8b50a71b005901d32cee663,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_4 : Ticket 2 46189 11547 :=
  ⟨250,
   0x16a6018c0019ec4248000104040000b13ba440c180020000000d9632832d029082c4550228010800301400180d88355023317d52d21692cc7fd017ace10092c02c8df53745a30004000000178d1db00194810010125608860214c020116a2afa80bc607c4053fd14000141d4002a2d45110555001a4bb20028a000003e80000004368000000000000010000002c470511e46a74973831054574a1155422f008000d6017de844e07521000f2a236b1a4a9224e180000000c55a61040293826d0da368000114020010603808100023000002806b7,
   0x1000f3ff80037ff7fffffe0007fdffe1800fff90010000003fffffbffc3001fff20020000000000073ffcfd9dffe417c0261ff0fffbe0cc6f3fffe180090cfe7da7c6a967f6fe1e0f000b4000c40b62800000000,
   0x19d8d900206846804de5f0c4395f41286317d87d27979523d01512810008040240483000d80824000cd61c8f88a180846823a82b30a03c004c2659e81d693dc65f3d7bd6623ba8f270b064485a9dd003520ea18e0aa0418327571883b4f2d55e223b13ca0991802cba96000400188808ae82028422060208c4cd0101101407e013e384b000000865c3817c83062061168a08760040ef4e200ea080ea0200f63096e3957c6a9977fbffffebf9fd7fffffefbffffffbfffdcdfbfffff5ff7fe47f77bfffffefffffffff1590400809070cac24521f727b75ba90b08248a5c304b6edf3bf2c226139031feaa80a1e604002000000020100022006001086808180020008000000804000001000204894902ab22810184021000aa801c184c9491108cb00808c52008a015344d88c02629ea397d437cfcfbc3fdbfff557fef9e0dbe7ffdbd19dfd62d0f5f3f2fe6d482e94712141a1b925b62ab0939fdfdbdd0d7e4c422d3288b4d02207400705d24c4d8cfa6f73af307f8ab0847880178053a90682c113a422319b9878ef100030aa2803e290e035fea836863009044551618a00184048113c81e040100204783806811c8b8364011aa9e50a4a4411b02c844440419408bc01c798eac1c0b048484a01089a0838b210042c08c7222148818004404009214b531000a4a28068488f0803d84400002181814024a0201880619049a9001b57dd86c16ddcf4b50bde335bff077d4f57addee049eec7fef045cb8243b405b9f0f479d8eff747b3a9c0d7c26e6a021ec421f62eae1f73fcede0f488cea52b8154eb4d42c82d55db47840a99ef736fed392da155143a7a223f167b4d644404031a8cbddf2affdfe0a4e4dffc20e60258ffa5e0d0080a8d69f6e7e5300cd7e4fcb1e304a0531c1e8f4f17bfdc2a632f1031f1f55f043036ffbbf78411f761e3d4ccff7df3e0819f940316d56c042788fc5380dc138f8efbc870199fc020a6a176ab2540955575ddf538210207ff8421cc2c14e6d482c3b178bc849ce8804247103082f811bbe7a7440fa0803de029f6003e169676e613fcd01c435023109007fa04a22547892af68011bdc4a110200182839a08f0d2000000003a0a5008145588d90440800ef38008868034ad25a3a21c2426d8802483da390c198e3010f9011a2212bc8a997f0b646302e01062513270ffe7081,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_5 : Ticket 2 57736 11547 :=
  ⟨225,
   0x48495486120006f7a11c02f5808d2210a0000000000100ca0180c47060c0000000024401acc6d0018264a1000500d9e40480200008017bc912780000000010ca018000216ffd01c8cc0f2613ab00482800000504000200000667a620003c03000201b1c0328040b244d6311900110400000080001800000c03b98040255980001980010000000004802bc449ea6801000a0216f992024010000400c8e428040001420000000006000bde6e800000b480000513014fd69,
   0x30000000f804265f8ff000000000007f9ffffffe0ff7b340e01fffffffffff7f0003fffc17ef6681c0000001fffffe01fff80001b17fcf2b9d7ffffc00000349e60000fef8fdffb006b7fe07ec013dfbf8087ff6fe03eefff3f000,
   0x451000062fefae9192e0645c5ee31d6c64f15718e424008010100402210219700002380011a61a2455850129910426c0015da02381563beebf6aa39d33f7643edea67b7008600ffc18d90a814f1204533b0e60fc5c07979a972819726414118918522c766064a82400218850c90a1d18018158840b2081f2800c05c16b1221010810001ca386da028670364083deca383d5e71400181102b17beaa728300a48df800110208d4c6014a120267dffffeffffb8fefeffc5ebff5fffffecfdfdff77ff3fd3efff77fdfbffb6f97df7e7fbe9f9effbdd7ff7f7b5a01c5d53bb3100000210a010ccf5fe9390f9b0c08a8082d74f51bd9b9b8e84f7a00104021000100018000205880000000004000408000090000028080008000085010c0046080a16850003984c1462420844223a0880a12c2c012200100c0244225a41850709fedd7f5697afffe87bb8f0fbff2b9cde59f7fecdbda4e5f7fdf7d7dbc5ee3fff398f6f50091215f081e915eb3c52c4005dc0e24471602f12015f385430a40c1efb81100f090020a260b0fb8ef985403651958a02635808640b81c480d58029182502200314492dd20e9503014180205923a600a058001322a26769100a080a229805d58944166802046040401378c4248362202005635818212613817000aa05b0004023068012ebc294428153888a020c0bc0020147dc0013209190071cc0068151140402016398719e0a0441831a9c3c2ab000651842010a01000c201a4881159f97b84259a6de996e4e3036a2bfef2b57d55de41b1017dd2779fb793bfef51f03b7f7b8be9f401f7857daab085c2c6fdd58fc7fefa44a3f69ffa7ffe9f664b986ae94262a06b9fb21e33b6df15d300a154bfbee6382b73966715c8c3fc5ec6a8fe7bddd2e005153d25ae092ae86fe19a142ee7f16e5ff3761a0cbfa62793e42801f425a7d086625a4844a40400545ee980642bbf1000128c077240fd64600057bf1c242301d37be77fef101063b0f0520f83e3db93ff4b2707cc2008128c95d53fedfe0236117fc414022033e554bf3ffd2800d0dbeb2d1002f03f6986c0001c7f0e5f9876df7ff7f1c280abf8abf6ff87f283fc21c0801364e089ec5880b99f5dbdd198582351b7f1fbd250159c218008101ba800468770ba867228e046182043040401c8800831f470000022d7f831520001c8a38fbe13fc7b80262f2e0711bb1e1e6ffd42a4e03ad906f5ffebcc3dfc9e52fe88806a837b028bee02f8253990c09880863adcfe7318f049d784608040235b76e8505d619068fe5a597c60e5fe0dc1c1274,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_6 : Ticket 2 69283 11547 :=
  ⟨176,
   0x619006d0156d651b7f1114ed2f5800087161884020000000000000000803000001f2c048b124000001a01abc036816be30c86d000def42000afa6cc1082429ba01b4942194000000000020194002e5c83a8aa0385c8050f2c683ab080e0000000002500e1b000001690001b3c00067203d4511b4026800030000c840473d5500373982029188002c5aba0000510180c5f124000001ac071d13442028c01b405b3,
   0x200001ffffffffffffbfffffffc03fffffff0003f8efff801ff9fffff80c1f0f00000bfc6bffcf00021af0040c000027c03fff8,
   0x4e40014f3c42b7103e7cda0220004800000015461824204101a47000801a40868051191a01bc40feffc3ff8fe3cafd68f71ffa4dc6a83297321d3dbc5833a03d10164af624f62501181cbaa3e087ea4938830021806b10a35a0051000a80a005688a2221402a310480808c730009ce566c04298406421006b6435d62e111198ffffffffffffdbfffffffefffffbffffffff7df9bbe36e75ffffb64e680002653805ff3edd103087f61fda05e92884b6fb0010000a00014004041080020780000100220001000008000000000000091000c402032490005c00c00d101b9dc8053e4d433f01a540210f819104a60600dfbbf5fdff77ffabffa7f2e5c84377ffebf8bcf8bdb6d7bf603a6fff7ab91fa2d322be49b3f5d1ecd065104794138074066d452c1204b92a809225d8ae0455644446b0c40e7e366219650a5acc7f9f6c977601a15f062cb92dc32e10058860139701204845b78a004b6d56480404e50180e8880220c528d6f6fee34d12650de31b1377d10746e249c80ab874f907da7cd80140fd42200b6149004caadad7148400ab9f042486518180800127034480000004e80052571800201940000128001260123c5038004d10c84990d2ef86adffabfb7677fb1b47fd40b744a68f5633bc08e3eb95bb7f3e968be489662e7246acb71ff6dabfcaa601e4d3a7f6a753efbfc4a6a7ab9b414e4b69ca3b7efa7b293f3f99679561dff672e9edc951aff989bdd932e4f9efb296000a8f2394f1309c469e4200d4dbf3bf7f413bfde4619cda0b77ff1df3439801f054d3b85e9109167a7ff7f34049ec00000fd8fbf7cf643eaddffe27facbbffff5cd7fdfa8ee28f2af3e75703eeff6f70293da6f39297e27aa0174283faeca1ee9fff4aaf8c3e7fda7eeffefe564583b9ecbac1efc000dbdaf7fdf92840b97f55a6d032ef6394954ddff5fb78e4f9c005bdc391838001ca06e865a7ffe25000029881419769ef7200638c302ff884a94870ff801c1d60214ffffe1e415011d18200919b1c30000b09f81818467f5e005646691bb1b4cf2741c801c40ea9d,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t2_7 : Ticket 2 80830 11548 :=
  ⟨197,
   0x23a8269aa04faf494a66808d84b830ca000000023408bb28782c902000800000e260176080204d012fc0567010a02504d23402e00000000000040124005458007b70255f43ce04d2340201944a9882702841004000000000824800cb7ee68ce98200304836846000001181a02dbc5822802700000170d6500dbbc91afa8000001030f000300000000000000000400180002a2c0d530161d1113400000406858800327a9d6438000300453,
   0x3fffffffffffff000fff7fffe1fc7fc00200007a50a80001c1e60000001e07ce001dfb03e30100000000201fe1,
   0x90168dee96ad095e8471e4040702100050900004145777a708b4e0e412c790649baa3f7c3bd4f95517b8622003a6020c51334ea90b43a389006c680681888418009000003602308c478007818c270d04901042ee062cffffbeefafff7fffffffffffffce7ffd337009080046530180b4f67dff84125186cfcad708303b5459cb401ddf797923194a400000000808080001c400000042000400020002231004288040050010910000001000150000200055000000018a20803124a58d00d20a020244d8040a01c060123c06207cfc4704342a20316918011b1425001d486630380e7f9921ced34a748119f5cf7dbdfddff5fc3f9fede3fad7cb43b8fbcb5bdfe002cffefe6bdffff6b59ddfc7f23aa9812b8d84f180ce8088780bc1d20617fc50094fe84cf39842a4c82120310b165d8641d2b581152eeff02c80b0a193602fac01140ac022c00dd0977a110cd2f61e29240fa502b548578060cda4793836eaffc8f132341328000202108cb46221910100904c05e07c240491006000104300006e2d02c1e08984404d201c880922142a020db03022486e24aaf26ccf9a883088440ae2e6502062000040aa810782802c83d7815c477b0e82050046076281fa5a0053215266002adc4001413e400cc091545687002884724855b85500009a5e008a821100b461eb95e776ddf2daf163e5dd60add6e4b3185c0003180112edf6d803ab3c0dda3ad88236757c48ff5555a81126470120fbcc392e084450813a7bbf60d718cd6e7ee836fd14500862e71a976c11c00c0062a0bf604350219007ad2d4c2c60233e947e02fff3c831f6f22c8e9ac6180402a5efbf39c5f7fefbf31b6a518efcf980141e8024106240020660f0ba06f001405487dec092234b9d31c000a0b40257981751988c13a383943ed8e68144f6953a30bce9c09f30c504c96ffe0000225b72dee4617000356d05889d1cf2f780d038801063a80dc1c1efc2ab062b69754037ceefbf7d49015f5cef9849fe73fe004b3821127e1a11c9d6087d8ff73dfbb9d1016d6f07e21cf84dfeffe87fb1ea2fe7fdb30307e7aa3c6a5fc0b486947dee00df4e69eac7d7fb5eff0822208fbf23e941ef7f5aeffedfea06fffbf8000002cb73c017d573277f7fefff0273e486f77ff41f8277fffff7b3f2a3dbff03f0c01b8f6e3e9106bb77c300a3b05c7ee90ff320e4aed6ee8367ed92ff2,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a2_0 : RangeCert 2 0 23094 :=
  ⟨(joinPieces t2_0.piece t2_1.piece), 4,
   0x21f894d2167082015000a00031008f5a128bbdd7c8949dfc4173408a501388c4c646b53e054822407008045574020b92a4300212181064000633e2628afb4a5691cd6073e37f2928763a5e74cb9fbba7b5f7e2dffde77bdbf7ff31fd7ff75f9ffe6bf9eb0a73c0000000000000000000000000000000000000000000000000000000016028000000420084ffcfa6f57f7e2f6f6ed6c5ec214563bc74e31b3233c317b29a493fdffd72fd37ff3ebf1fe7ff7ffffedffe0976008880022800db386c8f92088e0400022020042078455f5dfebff21269e1410003241d9b7808c354902468b55048285a6850008000090000400a2000101042000000826d94e002280103ee8c8cc831f4b9322b829b6c9ac5ef789fef096dc8dbf9765bd7556d0195568600300401fd10b8c20c43d04425586088265606b408f6502a249e361033c0a85098b101a40a630010908500201420340000308808012450410000029654b06820203182704080080ae0108596441050018002078fa76f798c7e0ef17af84314747bb6657a8980a02db12aaf3fc667d50c324961067344ae1a707dca21b6007995f3b978fe40327e3a1bdebd27c04f4d9e0206fbea56f57f804dff8877781d4d0f60f7a6f70ee98cffee6a2df37c209f6dcfdb11fa6cb025f66c6ffdfff347d50a4e09c11904700307bea11e8a509cbbb7b1384357f7c7ff9f7f943bf53b92118500925c2a01a1b8759f9bfc0000d004000010000000020080cc1000020020000000040000020000003000000000000000010000c000000000000000000000000000400000000000000020000500000400000200000034000000000000008000000000006eb89ffc8000000180000200210042000000088800020000000060000000020000a440d800c7ffbc5f9ff7e2431407ee4e36010d5dff6f7fc1ffff803fe0100a05805110060005fcda6fa6a2bbcfbc6f19cdb67f403711d807f00dffe003f80000806015b3f88003fa76ba0e308f7ff6e7391f926a2f541b8ffe7fe085e7fe1dffff57fffa400003fee80001009037fc8000001d20201ef70000020d2141169ffc0011e9b8a0ce080365b52106f45f7003ee20f6803f44100177283ffffffffffffffffffff8541f9adffff8188c96410410280255c92faad826015093f4db20182e00a40044048002682040c3006c3415c475591e1188ecf01015c416c002821187c43c6e0388db88241887f803fb9e31ff7316fe280404016a182210008000c0022c2094000080d0759cb007dd2996abffd6e27c2474dfd2ca4092a58aed17c00c140323cd1fa1040805300802c284c25044a5976980e8831904e8ec92a1a07859049158407946e830b7a06a43c1103028404081188830060802c008108800148200804208040300004200080142d0180000001095a00006654040b000803840602444104000800004090860013510c09002620001114105a118084086582bcd403810200874706b624ac689da238d343b8200203010062604017838800c27c48b938ba3b098a148a20c025020109238aa00e1c172208406c4893c461dbbddaf5f67dbb2177e3e4ebeefb79761b72d63e10ba8ee1409bef5df3473fda01ec74a17dcaabcfe1e5ff91eda4e75ecbbef692e2da1c52f2bf33e8d8800fe7a38fe028801298c47b007151824ccc80ca0cda0082f024054881c57f830e05dd832a821a2502d0ef0a02945001300a4c5b1c4050569dd1e965c4320808ddf80c3990881c00c2028a60041902a324806205c119910bbcaf78899c3101024201099a1c004580c000141c2b0130540da708195866890a93ac1000a6540759e31308211881118853e100085584200410104034000148210400c83100000080800e8900810c01a24800a80902b599c401100408810016820540e00003f050c0010150000400804045830a003c004911010600009800480888002c010008a914205020003090061412003482640415352c2217600028115802260a00300448ec0c0012209446188020c1004260224454281390a25b2801ac438843e3c0580805c01dd454e0c40c7e0c1a79c7a42277ed906364c13ec23cecbc84072fa2801424ca399aaf8019501d204a6b5a11b1f908007d9a10020c400600404000100aa00573e094c3080d842df5e20241d05c87fdd7a9475dbb411d48caa5210340599f6074a2e10b9314abb048895d2012597a1dbe1101bfefeb7fff38b965f51ba90201c7c432cc1203c88103db6b3e1001164c011c0000a080221010001f1fffddfe22f74a60f807e2206fdc2f00113bef07044001ac1dc201c273abdf8d3fedae9fa00e1024738540f80266cc10fc000033c760ff7fdeb7fffffff1ec7a9ffaece7c07580d77e0d6927d400eb201dd927f7edfe63eff0f9dbffbfea9fff78f9f804720e5f9626334019ddb6ff874ffdd155c6fbffe4fe5e00009d5300052d337eb9f5ffa7940681f4803d275ea6c454387ff7b8e0b06fc2ff6c80880acbf856e5b900066204000000e9a9425fa67ed6ee1d9862e03b010ec417ff7ff80dfae0098c03def3dc570040608196a7f82e01067ec003f99a7c2bca7f80dba3090e88fdc342225861828d0d0970d921a000000080000000000000000c20004000004000000000000000000000000001840008000008004045d1828344666120102c30b0c68584a82990d00000000000000000000007ce800000008f6380688200000000000000001f021bc039efc1ffb8ac0000000000000000000000000000000000b000000184ed78000077b86000000000000000000000000000000000000000000087ea00004c08000000000000000000000000000000000000000000000010000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000000000000000000000030120800000000000000000000000000000000000000000000beec00dfc9f5c00007a814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000038c000000000027c3fc00401670935800000000bc0007fe007007000000000002300c006230000030028ef001fedf37df8a2fff805a1affc7000b01717ff583c02ff3fe00d6ca0ac1db3ff41fff8005784f8b5bf8df9fffc05f3ef9d8088d3cfbd7104fe0120c820f5d04a3fa5e502017ff4fe8e80040c1fd00f969db3c2f53efcd310e05b7fba99b3f4a4ff2078077fa0c1743bf776df85073bb3dfd3b4b1f15f7bd8725ad3dca0764da9c84acd04012b9fa7a2cd4315e24d35a05a2004ae62884b406abe3b08caa170a847332dcbc620428402c413c67a0062444821040ade90038028210272190020ab67d8c4815d08986400203804400804000285572275620c58a00acf221400000110240204060004400038208002004108010001216762a24045815447241ff98ec3090c10007dcf2bfc50505801720a002280420dd1dd64000287720ffe61f6e7e27f1fddce4b320228c97c21bed9bb8a27800402b210280101fbd4628850201facc8c002a048ce40184fa9c4420144685287a828001804c0a00b0fa6fa37f87fc011810cea0ef0000004018000000601695103002d200c13489710586916017e779be5822ff6603ffff07ff022044800ffe223bb888eee223f7810fdc0010100810004241022102e9c5f6c6b6c05002600160201488944494870d390f190c8c4d6c6a6c050034001c000040610000204222b0200400020211560884020461aa006622534a0622881f32129a40c9201d3bff080019fdfd606235c80eceefeb044ae01c06108b0019632020b4144014ca19011683000a0444c2000402d600422040022016b0004880040900004010911007204801bc00248002211500026400020401800220004250014804043f720f319e1b4004f980611270e5e6653e400002259f0004300e0cf9994c8000146f400000000000000000000000000000000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000018000000000000000000000c3e042840e1de0000010000c4a0608060300000000003c000d83709c0010f011000e00040022800000180081f01080000063c5ebbfc7ec0f38f000000000000000f8a6e9b9f757db5f37a0030186f1f7c004063c001c0000f12385e010000000066011862040000000000000000000000000000007c501a1b837008178410870401080400564000000004000615303e04c000000037ff9fefff85bff83fcdfa2bfc8006010007a4007c03205d43c8006010007a4003c03205d46a966e35cbffb6fff46b3bfd78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000080001ffffff8fefea0000000000000000059003fb8800000003c80000800000000000000000000400000000000000ce00000f032c200006900b81000000000000000000000000000604000000000003280020000000000000000050000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a2_2 : RangeCert 2 23094 23095 :=
  ⟨(joinPieces t2_2.piece t2_3.piece), 4,
   0x1a402194810381b0181005c6c6005e492db93b7f5ffbde0000000000020081d9c009044025ff7fb1c02caabdfe01fe000002004c420a4c020009142127ffe01f90d5e02800cd80840b03047a62bd2bf685ef00e20b415298ce2459eb0964050ba80710c8c30300632041c04c0730a387e5e4e0c8315cf60cc9bff71280bb5521891c71d4c8a67ef1c3fdffdd947b73c3e5e611f406249ea7d7e220382815dc7ffea0000080000000201010000080000200000180080000003010000000000d2ad0306010292020000085aa5a9e0005893f9ffe386b54aa067fb45a430c7c405def957f97bfcb7cef3f7f4df06c1105efe3df8e5dcd326ffffffe2f89d180800004002204d231b447c80595e6a4de1b5ca60235090266222120412882023d7e0b1ae82ac50012204372835575fff7da8024438366c5a2aa89c4a3bb7600b950004d20003004040040110300440b594c115508408451a0980020141080890800080080781b32200d43230191008c08141909815d2d7844e8835f141a102802191235e112f6b0704b03de2d71ff75fdbef7ae1664808f1ca90d832e99799fefdeabb9ddc38667fafbff5903841ca809fa84ece076081c16c31e9c44aa01f1114c80129010de21860487256075639102106200808c06e54ca421000021818020042b702029402261c0980d3602cfd806040100206c8c8280f000568228c0814410e3024050320184030a000010c0898dc08bc7129c40200bb81ea110f0f06301010065016111018a00c10d04801007c4ba28550006814105030aa004168c8800942e64d90322589d03306f53bf8ba962d8e671b829200c01472f7a810b0ad24de0c02623b40043c48199270431f1245c1844700231ebb430051de35f5e59e337e50d3eea6c3a37eaffc2efd84003fc7ed390000002f4d83f3000ef000005010002de67e5273e605b9720006103f64fe7f3cdffffbc1e02e3ed40049cfc0fdeeffffafffd6ff10efbdfa859fb8c90f7ff7f7df79c69ffbfe233c1ef407ddf3b7cd0bcf873bc1fefd9ed6e1261cb3c13d318056f6006000800000003c98fff3be63e73dc4848b33fffe7fc9f6005e95a4ee548fa09835300e83fc844164ad1e544a83d4a054c00000009000000002000000000000008000000000000800000001000000000000004000040304a624d07a9088ac94828a095022a00a98000000000001de0000000545ff6f0000000001c00ffffd1fc7fa000000000000000019b8f1cf80000000000000000000000000ba2c00000000000000000000000000000000022c0000000000000000000000020000e00000000000000080180000000001838000000000000000000ff00fffffff8000000000000000000000000000000000000000000040000000000000040000000000a0000001cb01c0000000004000000000100f0000053ffbbffdffddffe6f8a2fa117ffff1a191f8e74fbeed23bfb7ffe77f81de195000030010131001c87ae80f74040015f3703fc5860996e20e449bc477f10f34bc6de1b70f60edf26c575eb8a0431d19881e82c496cb43169a9e2648418388b6a41c030e0fc401040221c3b410058740004420400000120249f9c1040be6220400000055e920330010010101000000001c6616000c80642088304800014a4a0069480000010ed88487fe079030836ffe5a4048003abdfffcd18b7a000353897900000440087efd75cc0266cc0077600004431100802248805326b02bba993615fb68ca3d9b1b464ecd098d05fc2d697fcc6129b42fe3bff5b020bfa457537e61c8e01c002000004880260014380b87bd75da36d3a998c0c0e962081012214050c2c6841808c1d801041038044998010000103017a7e7b7ab4574f0fceb7e38b0eb30df28ddd6316300000a0001020000080000000000000000000800001c00000000000000000000000800000000000000000000000800000400000000000000841001c300020000000000c000261003000000000e8087b116d11f5ee2e26de07c000000000340080000000003c05824dbe45b01120085201e04b80008060020781000011010010800008000000020048440000100080000204000001e008400126c2e7fe9fc4fff3fdf7fffffa7e27ef7dff00580ec00300820000016076042080001603b000c020800000581d8108200275bcfdd1597e399f6a76e7ed2f8c6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffe0fffff59fdf0000000000000000000000000000000000000000000000000000000006b9fd040f9ee001000058001e74c8001e0308000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a2_4 : RangeCert 2 46189 46189 :=
  ⟨(joinPieces t2_4.piece (joinPieces t2_5.piece (joinPieces t2_6.piece t2_7.piece))), 5,
   0x191400008266bffc000000402b116807cdbc44d10dd73e463bbee20fc00000000000e80032027d5918485c25fb2e3f9c04073e9b7f782d000000c06000003e1c1f05c17080001213820402028bb3b3fc04119da6364cb088514fb2c8020188d0e3591400800002204000001060000c00018021141520002000020c0000082000030000001e21a288f6a84cc50b00a978e0f11c8c6d50740800108c14a66a0c85316080bd49011d3fd77611b86bb34c556ac3e7df2b99e78d1f4ffe757fbddd5f1d84f8fc7e6d6ff51871603287004034c164a06a69beab8628009441f1982161926dc50f8ff1a390052299a90540140f1050040009200c20b442010f422f4000c210119c00e8c513294e60040c40c629fb0078b3242100820c890204014054040130412280801820ae0e282000400804025807c604002940f1f2051800064631024f00483021044466109004200a808a000984318318de0e2c3192f0bbcded7c5e7fb71b6ec8c5099135a44cde185b161068a32de220908003401282608c1050501e08a16428c5f8924292d102d3f997c7c42de48280134056c6895ac4b1d7ddff8f3a57fc820000751de0010100001ab3ef298539ffb0391f7ef6df8bc71a7e2aaa6ed7ff1ed97e34c71fef7bf6f7f77bfe47ffaaa737effffbfffffbffff97cfccfdeff52fdffdadefdde7fca3055ef9faf2bbf3be1fcfb6b16a1aa07c30730eed78107edffff73efb7b1a5ddfdee8e7d01e5b11fc5204006fc10300000000000000000000081001b9040c000000000039bef8000015f8fccfbe0000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110317c00000000001300000017c000c5cb05ca6e6207e3b7ff73edace06b323a082d6bdb69ffa13effffa06384885228c646618039b40370294c200137dc134a1291f87efb0c1a6dc07bf182afd4eaeed9fb49217057250dfd98c32ff1a7a669240c04969552fcf76357951805b01912d02a2c000110800a22801100140442b080481000268e02209810614220003272845008002f0438000000000c99e04005ce424043000100600400000cd080549153041ddc0b96b04bca0b780227fd1918009dfff55802040e0029030020f6300012b49d920800008001d4a23d4a201699816998e038a220b8c8a04380e2a2b9d848201adf09cfa601925c0e01410c40416412401504042849f26b4ad89aac098523c1413452268081810a00090100449c71c1e400014439d87820001a5fd9f04b1da1c3c368126b1b04506aa12700000000000000000008000000000000000000000000000000000000030200000000000000000000000000000000000000000000440018300020011660020000002000081b000000015010880039a7d61dfbfc624800000000009000101b000000000eb932bc946d18025c023202108c00010010408000040000000020000240000000000006c0000000020000032b218a2078debbfffebfffffe37aeffebff8e42880002800000390a20028001c8510000500000072144005001fbebef677fcff5e7efafb67f9d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffff7101fff9a00ffc0000000000000000000000000000000000000000000113fe41faf3b000008000004f6c3000080043001000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m2 : Margin 2 :=
  ⟨3,
   0x3e0f17e0004000008000040018001010000012000000084590a1082a09e08a408008f489a90199a25f52935de3defcbeefeeb78bfee9dfceffe1cbbe752e8864d2e0a4e51b0d01634be90083244b4a8289767751a6eee514de37cb3fd81efa9326562611520c0901f8255000c4e9098a0131ec0dc0052000f49030c142a2028151c01a11301c4e200296080184102bc10a119c0d102285902002e4fbb86042486100441080160036e2000103808000b20803d8242018040d1007d0011af09010c0083a180269cdb1443085cba432491001031e3bbfe22f6aadd36093b7ab5ee435f58ddbdf9c5bfe79ddeaf6d7d177ec2752793b3ebbe647bb71dfc0efe3fb2a256772dd9f56ffe8d6b3d8bcb59cf7c75f79ff699edbffff97b7fffffaed8f89bfdaff6fdf275923fa7db97ffff8fff63a7f4dd7f0c1ff33cde2c2608093e5a8f425e8a04314b35a9a7f7beef46ff79af295080b27dddfb2dbaafc3de9ab4b83c5fcfafcdbb9f9cb23ff07f74e697e77ffe0f7fd6bdaf073e85dacbedf762653a6832d7fc5fbffdf6f5f5ed79f86989ed5b4007640aa670451e8bf5a86cf377e3eeff77edadd13060503dea7d5a15c32cdfeb7f3dbc232ca4eb45430e2392dd9187ff3e9d6273d372041092df68ebec7b79b3ffd65f81eac4370112a376fb2dcc3591a5d73cbefb7b40bf24f23258f318ad4dd9abdbfdcf77d92ac7ff4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080010400008829000082200120024000402450900208140a000a4a10000a02208a0601042672000001d9119e2ffb11f5b86fdf45f487ff6ff06df64b1baf318afd7ffd6d7ba9a171745d7e43b6f66377f743bbfb89348b774d0be4419da7ed45024fe2913b7654977e24c26748407fff47c1f0121f0a1110c62fff401080800120e1b5954d9104be47200e0066131502820004000380a486b51b911e488019ae480309c418aa80400a00140000114802920c880041a9aa4815911244135a00cd08aa17644180334019c515105400800d008204040a00108140020033b90004e422851c0be043a9c86ae451ab91452432224d350a4855322291029102a880000005542a283820da6628871e1c38ea008040001010017100208157fdbdfdfefa14d27a2050e1f7e93dd4e7c03c032ece5f14f91347018aa40d75109c431684156a36d8020020001010001021800404100209000202124000800080400000000000a22220002099020000080d182420405700f5de1c308054405e3091264910b82b72259138b100150a5c35a442512579cc5b8bd811f8ffff0fe8fd987e6e7e3f7facadb7ef11fb77cbdfeb9b9fe31fbff1af3deef79f63abc99e10700ba01c7c5e8323e0a89020816a33200f4c5220fab46784706c807a02cfdcb32fe00008176798860412840815803360010c6754e0dd023441824e801c2c514df66060c42ca01c3200518b46e2806065084222d8041a0be811020d065c60092c08000412b886922141f0408fc81e04410201c06100058c0008004002a0862025080000022004a043f040d81100468104104000000142018000984a028240000010401130222a700018042015f130b00808120821000131040f1086884d586cc41010112852009a98210800440024400435a1284000460054650b35020a41e00241018098100220023a02ecf40fe4e066688e38e8a182822854aac04010b28968334160c4904000080c0ca24010324709c68e80a810094380f0850406004000810408020d06a2e000e000000f9d32406402c121e8c5005280110060000b86144b5e71d00dc90a5d20200c98bbba10114d01371da4b100a0501841a08c0601e1812000ea0b00057400b51680272c8017ffffec7ffc5fbfeffdfffffff7ffffffffdfffdf7dfffffe7fdfff7ffffbfffbfffffbc3b667c7d7f6ee3f8f7ed1ece8f3ef5fffefeffff67ff7ffffdd7bff7ffffffffef7fdfffff7ffffeffdbddff7fff7eff7fff9ffffe77fff6fbdf98f80000067cc806dcb6d9b66986edc00084000100002a0000028048000000002303000100000000002080100000299c2cb792005e58c59800101ac61a8e7624808a8128410ba2e9c6c460bfba8b3eb4de7ff3fff7c5ffdfca778fef1fb2ffebfdaf7de8bb3e72373d20b110c293741e9c9b02642444cd0b504fe2800538b73d054e85c9be41a07c84c8fe7b90261828e0e1b5247c2c7e493f3f0fc2c9c5a8acd1adb16b216ed40a27080383cd8b172c45acc7c196d501c1e07c60148e267ca48d08eae62095c345e56bd7697e392b2643eb7fddeaafd07e7adcd588dda2617297e77747f7ffc5f87ffdd30fadcf75f3f6c3f9aa7f3f7fecd666c7ffeddf90218080a020042003610280080c101018850604008620106202109a9c120010046a17600842080004029408400089024002010000000000100100402a0000408442020083a088808a0880008400700081103023c00000e228840a610240e10008380402640020dd049104803011100a029c84030021090000a41348a0903648a88120281005ec800004c07841cc60441a1c0041002946955304d50ba4043424a8a11862401c311200e9029190610002228064880410384b038306120d0200b2051c404eb118fe0e00025a8463dd4a64810002810a2700c339d463cc124405560410b664811590002dd83ba27186117b3e00ec908416651004964a330602c480d7c9082c44152025b05f3200940a020635401097020c258df01fe0cd2a63f500d1f6035a81538f08800a101fb36794e331bb634c33c1e49e534687efe47cdf7c1e5a3ca3a34d917fb8e19b60355dfd877e26a34f7ffd65c1cb88ad24bff06a2711c007d4e016909ff1b3fe8f047ec0c1590503b0104780f9fdfe77cf0fc4d1ac9bd2c7e7cd05be2649bc0f3b4431fedbc1546e173520a203dfb79a4e09d05ec0610ec1dc2091162e4702b00044c4a41452a032bc0a0081533f1c8b5d8a557b11920824b2047e90800588e86893600048e2960012c006a681652b9884100600bde034a21e431291221f10b17c1540010175ec508a25eea2082149c35b0978d20463c86edcbeac0e2106789368a184584f43859d2624395e634140a50045ef894196e001408440039d5dd102c300e200209e00ab46a8e60236218ce824cd8bc0885ae041646ac59e8c72012f41a21024e65043ab0526bd954fb66eb8a000a85f0a3427740454d8198238441e172e00484402af813f009f00347401d45b0227bfa98335af0924bce38260a4e87ca194381bf8b416f722c1e848187b730071f726ae8f42c4b598fac0ba7826832de5640bff750287000852ac0c1c46d98500902706008108e8807820000044a2222001100001800804000001088c0c40838c491924004c200044c048c40c200820400001000a00c048000016834132200b20008211806c0284dac2f88081f10e123e1800091cb72b2208ae08002c141422c1210014280d48000038020a88308403248008a00410324525d4850000048a49301814000c610200000000907694008000008818840028a48494c280100c002ca00f8280c00c10064034003551cb7e5c900a000000008e0128260005838008800109ad80010045b200007a90805900000a04a90b2c082f81222414680d35c52c00869980805804d189000080020560a08048022203841064a250af04d2082002804124608088220000010ba86000085a25003c08020000091008407000546a8085e002548803008460a841601c16c004002102ae4830600030445a12837800fb18200c4faba9ad4380811f8e63041a3000070204100582f3029800686002fa5a21b1e70c20705ad73f94bb5c49ef162c7881f61fc5f43c5c068bf0ed0e9954241f050404e3b402a56c2054702304bfe8384431a5ff70c24902c8671fe4e143aec387496ed4711a400001cc8000009adff3daa5f1008000a212b022746cfec1801e03004ab3ec42674d908003a00801109f752001ac00004021a059ccbffa0183c030207d6da9f2d28e5829694001935edc66930402bb2fc3c7d3bd8a3d0e0737d83684f2d200cf32040d8ecff3f8840021a0b08bd1ce80d08820efadd6fbd010fe62d8201c1229093ba1001e0001974bd29ef5bdee0ea680208c0000c103405710fefd4122a87c30f87fdfb3bbff783ff987f0018003ec03f7fddbfe075ffd7e01e0005e83ffc1e7ff803ffafc800000000018001f80073ffcf07dff878000000001f7077f2707e9fbffd4300bffffe000000001f9c3fe000000dc27bebfe223ce3f287fc000013778000000007ff7f800002bf07a8efff01c1cffeff200000afe00000007f1e0000feef87c50f9f8003bf143bec000088000077cbfee40fc000000003f3f2ffa057f00e383bc0003cac1f40000000801f4ff1800070020003370dfdf81ef8001ef0006003ffad600680200027b3f00000f1fc1e001e000000d00000018000005800006008658021c000803482007083870db00f0001c00000007c002006800200700000c00e7120001c1ce030c370340080028200001e0004180000f0a708918c02198e4000805e03f283885062183c07f401f01b0021e06e602f60fe800c0ee5c3db380107703ec16e43dc47a18486e0fb5e7fefffec7ed37d9fd7efe62bbfe7fe07ff3f7dad6fbfce6ff9e0ff7ffc9dffdffbe5efffdffedcffeffe6ffff7fb0ffd7fb05fb77fe7e0d57f9bf47ffe7e7fcadfa79ffe3fc7f895ff9bf7f57fbd7ee0cc7ffbfec97fff4b9de9bff74b6d9ef3fbc279fbff8be760f737facfdf7bb0ff1fbbbfcecfff7fdefe163fcc67bfeff7ffcfcfdbec61fe718378df80fe3ebbf79fc9dff257e1fce77ff6f29b5f77b670d3f9f993e6bff7befb77eff57eeee27ef7d81eff09ffcd7f803df7b1f2c3fe07bffc3e0eff6dfeff5fb45f7ae74f2b8ce9f174df61bff87c0a9b5fff1f83a5f0fa5fbe9c070e2f377dbf27edfffffdffffdfffffdffffdf7ffbfffffffbfff6ff9ffff9fd3eb7ffff9fffffbf7fa7fdbfdfbff7bfffdeffffefffffdffffffe3ffbf7ffffe7ffbffcfffffbffbffef7ffffbffdff7ffff6fbfff7ffffff7fffffffdfffff9fffffffcffc09000001000010000010000104002000000020004803000030160a4000030000020402c0120102004200010800008000010000000e0020400000c00200180000200200084000020010040000482000400000040000000100000300000001802048000008000080000080000820010000000100024018000180b0520000180000102016008008100210000840000400000800000010000200000000000000000000100042000010008020000241000200000020000000080000180000000c01abfbb776fbfef45f32efb8fffffdfbffff95fdffbbdadfd67f7df2bff853dd1d3bc140bf7bbfad7fafeffa3ddf0fc7c7ffefe12ffb8d784f92a775e3dfbfbffe459ef1e27fb3e5fa9f59422f775fef780f73ef8ffdb5b1fdc039c82f7ff9fcf8000000007e3007f8007bc07f8000000000007de00fc0001e08000000000001f1e003c0003c1f0000000000000000000000787c0003c200000000004fcfe787f1f8f001e80000000000000000007de00fc000000fc79e01ef019e0fbc01f8000000000000000000783e0000007c3f8c00781f1800f07c000000000000000070c00000000000000000000000000000007bc000079e01ef0000000000000000000000000000000000000000000000004001fc603c000000000000000000000000000000000000004000000000006e07800000000000000000000000000000000001f8000803cf000f000000019e0007be3c7800000000000000000000000000000005f0001bf8c6c00001f188c7be0000000000000000000000000000078c03b73800f338e000000000008003ffdeffe10007ff07f34000000000000000fff8f9c81ef2630000000000000001fc0f303c81800000000000000031f0141c0800000c00800060000000000000002f800011000090020000000000000008000000000000000020000e470e0e00003204008800000000000000e010030002300400000000000000c20080000000000000000000740e0f1e000370300c4000000000000007906022001818000000000000980c00080000000000001f00873e001e3e01e0000000000000dc0f01880004068000000000000303200c00000000000000000008000003f1807f803de03fc0000007de00fc0001e0f80000000000000000000000000007c7800f0003c1f0000000783e0007c30000000078e06001202800000000000000000000000000163c00f00018ff000000003ffff00000000e1fff0007f803ffff00000003ffff0000078000000000000000000000000000000001c1fff000f801fffc00000001ffff0000007fbff0007ffeffffc000001fffc00000000000000000000000000200000000007f3ffe000fff1ffffc000007fff0001ffffff81ffffff0000fffe3fffffffffffffffffffffffffff4e1ff87fff3807fffffffe00007fffffff8f0007ffc03fe00007ffffffe00007ffffc3fffffffffffffffffffffffffffffffff1f0007ff83ff0001ffffffff00007fffffc02007ffc00080001ffffff0001ffffffffffffffffffffffffffeffffffffffc06000fff800700001fffffc0007fff0000003f0000007fff8000e00f87fe07ffffffe5ffffffffffa00bfc3fff8003ffffffff00003fffffffc00003ffe01ff00003fffffff00003ffffe0123fc3ffe03ffffffffff81ffffffffff800003ffc1ff8000ffffffff80003fffffe00003ffe00040000ffffff8000fffc03f07ffefff87bfffffffff07ffffffffe000007ffc00380000fffffe0003fff8000001f8000003fffc0007ff83c00fc700c000d00f0001ffe8ffa01e0000e01e000ffc000001fe00ffffffffe000ff0000001f003fff80001fffffff6e01e0007e01f0007f803f000f801ffffffffe001f0000007c001fffc0001fffbffffffe000fffc00007ff8ffc0007ffffe07c00f8003c2078003fff3c001ffe3fffffffc001ffe000007fe1ff0001ffffffffff03ff8001fffe0003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc099da97700a0400042017320000038a24ffefdffbfeff5befffece7fcc0ae18a63069c23519064c8b342e44076409ba033739a18d360714b390e0a18600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done2 : Clear 2 :=
  closeAll m2 (separate_join a2_0.clear (separate_join a2_2.clear a2_4.clear))

/-! ### Residue 3 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_0 : Ticket 3 0 11547 :=
  ⟨212,
   0x60e205006d03000400e52004d008bc0106136402374046f04002000000088a48910440500000000401b27cb119304040001149f2c7d5e101000f4404001e151ba2a810032b98a607aa0200006768401004324515201f6beaa48341029a36b93d5e485c44c557dafaa9a039be820524009f4053f068204c50010ea0010049b224dd3848d7014050a201479c00c244e8511d48038511022202c50a7c40889ba07c40a481f17e7410682052407c700084e7c80050b7e491603c070b80a1e46b0007c405132c5dd23501,
   0xfe01ffffff807f000000005f80000004bfe0023be373400000000000000000803f000000141deb60000000000de38d,
   0x4835227527189df472c6081044000203a88624c1a8e9a0c839b76c7cecd40190b2632e3b0862801a8a97c040050c1389026802c400001004192e2191a8213a83effffff7bdbfe7fefffffffd2d5af9ddc800942208af61c00c6f94b8f68d8388bff633c2abb89b63fc321145695b6ce494a907e0430008854024880850660001040024044140004000010101000436074149a421a454523822132140c0a0c08884038300401401dbf8e87dbef125c59a06d74985cd7e1b7ee9f3befece1d5bfc63802e822582d3d32064203f043b982cc222e600e4183203321899f3bb90c824a0891319891f54dd24ba26a804512a14a4fa1ce0101500405670050020010800040097003000600002850c31163521392d5080824000226284e6138ba000023948ca00802c100021a000060a04339f73605c757881c832408285a04001da4352f8d60b849809902c8c227ffd7cde5663d0bbcf9dd5e0049297f8d04df8cc992f01ae09d6e54f9e6725ffefac000a100e23b9410ba001c07102b401b000c062008bdca7d963ebe000c0045245e965d373ecb98dce5a488a805c424370687e27273d9a30406cde317fecc78539ccdef2e13a459fa421080114880a9e8e053d8e220c88009aeb0f68b99ad1c018589e2a41426025f755705c9d2a48f1a83c084692d98045c00aea6486cf10370fb429231e835632e998c900033b9742ff80804400,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_1 : Ticket 3 11547 11547 :=
  ⟨267,
   0x3828800e00040010020000517d15f10000ce81440194016620794eda0b22210043284431800100d1404c869740201f524612168040000000000000a1e0d040fcb4226808038f8002003dd33ea669ad400002000e67ec980ee8080010e16104201000008466d9ba303195010faa6a801ba28b06d50000273b0400632c10008f5404000cae44d08020040f54c07d539000c0399faa02000d0d080008000013502006b340248400c005b23480d91a40011055400004000667274c0017ed0d520003638a2cb845d001490086101800037a02838db6c8ca037451408793011537549057a4,
   0x2c6fcfffffffffffffffffe9c81800133feffffffffff4e40c000660087fffc07ffb7bfe020000016603ec89040000010d8501bdfe2000000001fc0053ff1eb55d1403437866e0,
   0xdcf6ac1101030684790a060ef5ae6ff003972e0efa1f2ebc37fde0cc62be8e55fb9cc78985406002004040100020604028125011001801100e1080a1470c00579c353a0930bf7984d601aa83224c399994e301a52953b804617a45363b38862bf96e7378f7b56661bb7dc41ce600400101750a080306e787fb1399b9e0584ba13b9fc4386f4de0539d0f7c35083f262c07340a1913e13890b820042545800000000410000848000830032420240020020106200050d904340900602000a0d005c00402c7000000024ace04a010615801ad208e08f48100100000a808570387c2de41c200c162918aefffffffffffff7ffffffffffffffcf94f97cfbf57ceffffbbfffdffbf3fec77bf3fcffe7dfeffff7fbeffdf80107d43ef03ff480080000026100f100210ac2afee77f5bbfafd2cb08a50408de6c35c0bafccb60989330b63cb5c17f1fae23b889d6f7a4fa319101000a0010010021a00100040008004010a400040002002044020218100041010200008009011800002028018004290200424270530adf4d3c034814440201383b7552720c080407ca1102363b00096fad7146592e002e51e490eb12c40301ea2108020016a91a959230b3ed59800deb145def95daafbdf277f37ff7aedbcfc505eea0dfeabaeff5ff739e3fcd7765fffefe7defe8fdefe8d86301803d18641221b805020470bb4541e70429725b48bf53f4720160143992bef6eb45bf0b7189136002114d87802878c97ff11ad61a42c5f143e9b0481209972e1fadca527e053c3590a0337e0780a4c6dbb0b28d6848d7d4ddbd466ef9abd64fc96125f100007bb2b0a08210271204108802034000730d419108490040002d4805a1031c462058200688325c00065d40ec09c0600402c11410114c83080a4000c110080040025428a3500c2c84094208624901c08ad2106e81c0031484a48050048c843a2806382013eb3a23d1805803354241b6d71306908042004000140801010404bc601320214a961daa24000034f653295ce73b7ff35040c028e6404021f83240127c4011ff7b51fec3fff4abf03f0ad33ad3f4a1b08bc02a90ad2d458b2603a3b5d5aaef3fe6dd328d1da6c98c84bbaacfdbdffd65e54ef0b0bfcd3234cf923e5cabf7f83f8daf8080f02abf005ec71f937946b161d00c33b3f1afa6e68fab924ad697e818c0ffa8009fc9912eac4ef67c836302df8788c1ce0309fee7e07f49fe983fdbd7d72849487931e49f24392c8292c325334bf3bdddb771840386c2681062fda1633300395e9cb70c8bde63c09ddffa383b82278324f7885fbd7ff5b9331c0fee749dbff378bf1e2fe75d93761b8a661d601bffbe09466ff2ad8213d781c47c539d7eef85f0cec222763ccd00c1f8503e887ef4b1fb71164c13047f1c00b5021022e0046fa55683082fedc80138ef720193a1641839fffffa1a126e047a6dbe04027080093c011e169b772dfe3032618cc15898f08280fff8d9be780085413791e00f327229448e101fff9dcd7bd4c20061d280a8202d7012c59c6b13f80530b03c04bf8a7261024681848e6e45f12d0c5b73c0b0f500fe6070c55c24b0c24f9801841d56381418f0bbf3e24882c105f7c,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_2 : Ticket 3 23094 11547 :=
  ⟨196,
   0x7daf09f2011400000000000513d17d901d1cc001b3f8a00000168a03edbc26050f1200400000207d3988008ca408008092c04560100000a1e0d041fe80071b01002fa73100008cb5a0427980ee808001c22a8006e776502006065ab28da80000039980e460400e3fae8006a8da01105540000029fc0a28aa8519e15854d009d10112000d20020000010022098110c41285d40d3471a5e83ea92980349f3e10402ca5adf0818eb04043a2611aa8,
   0x40f4001c3fffdff1ff7e17ffc78000400ffefc2fff8f000080207dfb61ff1f810118f80007407fc308ca807806fc79bc073a3f9dbc200100000402,
   0xc623c090020deda8e43c1a78dddad4000201995818144104101059800500c2000012a21100491dce055dd06c3024010c22863655ffafeb7b675eb3bff78e7f73ef3c9ff1105921374b10f4232c3105d4a300184b50067a4db40e0a730a057b9414f51334e22e00a5c9a894c0e310210084831350161004002371a7925e2c0008ecc40051003021010091248881ff4271c6eadbcf94241e000b22ab869f2cc90a016edfb24f559301da0401511038604fc0932147640023ff56eeeff9fbdffffcf1fffdffff7ffcffffff279b77dff9ffeffffbbffbf7fffefb7fffff7dfffffeef6ffeff7c269e4c00010024105eb77bd9528937ab9450e5456e04aa76d595c8160e0001014000004404010200604011400000000204604100000020018800804b02420e103120e950000022c0083008426080d00e0000c3219005f4278281abfff3f3fd97bf2d7efbc9bf7eeef16fef3ffe5cfe7ff44dbc9f7c8f747a9982308021a04b8254016e0030a5dcea8bd7f931a123d30a15057b0a54d0b9113fc71c5cc51cd8d7303021c817985140220c8262b6c18506f463c01421326ec105081ccf400045008060d5080360ac160e4400201000448060440533abd00311c69086a819222005883c04572a0066328f6ca00000aac4f02c1c25a000b2082de8a50c90c1402a102604e0246aac0704400a8204242250078ae2015c10802180090a049228700a45c023b7d7497ae27ffe3fffbeeaf673ed7ee7678f575f5b7f7c1b5ab087d5ac1fff1ce33acf4e0c90cfc4d5f6202a7a8f3fe272b5f6f4d89d6107eae70caaebbd68adb1ca184e6ecf9f1c3640588f60218e491eabc183ddf73cfe13fc90e5fa1fb77075c8380391237fd192c03c9849c4191a237005e1a77b0756ec632a02e49e34e02c833a79114a1003d18ac00858f5ffab868f3c968717f7fd72802457544ee79400b8c29cdc79e173254a03a5e003021112f501e4a2c7c0546a3ed7ea5e00283043208123ea23ca885a33100c10ffe48ce91d7d080204306c6002f9aa0d56e0edf21004588012fef0385f500f8d900415485f981bf9f5d7505b000b8f40260180581b137c0010034042633ffa3838600927092ea2df16014621bb9f1fe363aa35873e05c23bd58dc07fe700a85220087100a863820c00550516d041c690fd2f8e23ce0068ac4cb2b9e10e97ce0000000028a013d967c00d60200cb4bff84f07d9308c2969f066e7490238,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_3 : Ticket 3 34641 11548 :=
  ⟨183,
   0x28998066783903680c80000050101742b042092232808251000000080199c71a1000ee6804f4b1911a28800000a0800000000003b981536dcc8000018268a000201bac0450002003352c66d1d58000041000000000061b81496878d1d68683f20209980ed0a20e180000000001a366e8b460000000000000e3e0001ed426a002131023ca6010086451010dd010148f45bf4b97000c0295de106abc69980100d0,
   0x5ffffffffffff5fffffffffff68000009f7fff290801eec3e000000018ff280001bf100de0c000004045c,
   0xf9cf840040003c6419e072f4c6b9e276c8cf9d22c6780905153eeb97cf0004500014002108010040801240600600a028301860f80142042b42c18864ab0c034e10f737a31c8185a72ef46d4f3de61fe13fce49c20e59020e30004bc60c290f1fc9598d2cc26033a871c8e04709b98d5fb43891a270944873510040000189149b800013c18128006d504081010800045002810300104845000028102a604003c381b0001041400b0902007a68b50413400f7fffffffffffffffffd7fffefffffffffffffffffffa9df6fdffffcfffca5b3e10040000f618686057e97f3f30e1638da6041fb13dcff004e59c0cdd3c0fe7c0530024400040018580280a1090204000000118400080022014800000000400c200060002003002800104b133994663c13085c0054d0a412c880440118410c80154608241b288059245000a00218c0840020fc5486022ffac46a787bfeff96957dfd71468f007fffffeafffff7bff37fbeeffedb75ff0cffde2ecc7fffe2b5eda67fa910d4f49813c03c2d8c114a4fa0031c1ebbc8f51d013e19889c96ed07014d461d7052839fea1471362ce256911198adcda378558e1caf8d8068402d29c6b45cb8d107fcededfa5e2fc644500052a341ad47ece3c495b00118a0011e76c488010095ba8633c71058975c4d0b300bfac05810292023568c08e0120bc0019201058080080ac998f814080e0cc8149c1a0e8c0cc8a6000044fa01c02ebe01046156e04f99cab0611ca10281110490484004c08298291b00226ca08440491d402491c2020685019000a1d0280100c908741ab2001822518385052002c10e17002b5cffefa256fbe02100a3b824233af7485f7fb7be2cdc03805fc1361eb050dc88d503003000058100fefdfee75b7fe3bcbbfe0f0b003c7e7478f705cf52affb97a1b6cbf9abbfbf2fae3d278b77cf325a16fefc8bdba0b7d9f7e49913c6d26fbf6fc021a9616ecb89da0eeaf6fee005dc58614a77e58b59036b5140be9fcf5ffd5f05ceded45fe056c5d4e0b487ff5e3808a7bda86bb5be3fecd402bee50c178b019857ffbe7f8cf6f5f33ffdf2a81aff3b611b7cd05c2828f39f7f9fe00449a0269ebbfe2c54f7877bc01efaaf73df0200e88e215fbbf5fe6f113dbe79f375fc3fefc0afef80784dbedffed5f6c1e1b777b155efe40af15f137802473d7bbd67cda687eafc3dd86df3f98040879641e4cf9f41006e9dbbefb7cfdfbffff7593aed7fd359ae4d47bbc2f2d06bbd7fbfd22d8ab3fdffe73af2f7c4688cf801b8cca2cd114b11e6300001ed27410cd0ef8fc0356b700886f09bda54a0076e2280842a3cbf1009f2e1486bbce540911cfdf285003c84a6c0b4279621425337714ddff767,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_4 : Ticket 3 46189 11547 :=
  ⟨134,
   0x1b3c024814068d92228e94400040533c0490aa40429804010027fa33102cdc05eb38465068a03edbea029fdba28810eea935526ace298a045a42d0a02f1800a7b0009463e800bd31f49a2bba053404080000007900000000000000221a162f780317f14d6554007807633001b6ab2248802959a20c7a6e805d978006000002806b7,
   0xdfb3bffcffffe0ffc8131000c00007fff204c40030000007fcb6f1d0fc73fffe29ffb9a34dff7abc7fcf0f80004330000,
   0x1b4f363045f80e7cf7e4077888c4f33c4ed4b40009c21050200100202c2040000c740a98026308108682a807fefb79beffefa7f57126ba150df4f018e91104e2dc029d82965d422223f11a109c87cb8410123cc1010801621000c4605948a24942020413001020403d2101a03e46e9e24159c08870a4a8870401014c10758fbbfffffff2ffbf6e7fffddffe7cfbeff7deffffffff6cfdffff8004dd26cf93f1f0000240081613919a7c2f3fb8224a90e3a5d80367039093f71a3c8bc53ea36bf9b800021a0c000000808000000040c000000008401d41000153c04110266a81104c30e443901b288c849280e0608e6134c69a8021ccff772f5fffefbc77fa40967748e1c57c7279fa7016f5b42542ec31620a404a7d00ab100088ccf80e30e0433b08030099a4d7155872b2598ee123f923c00e8a558c3884582bd92f4c51d3d01c25450832461124e00ad003a008047c48001c001a481613a4a448e380011c20282c00061d0002000c690f0a8afa0605c04080c1880e05a28800a453241811040090470914a066020a28a3080c81b62008a00004008a1910ae9ffcdfdb505cbf5de6ddfaebf21fc4e54c56f7e7fc3e17da382bb647456bf4fcf01d501dbf5bc93e984a83fbf067dffd65f3b61d7fa8e17696c32071daabbaf5c7dc67eb06bf2bedd9ebbf835ea400000201cc27f2883376e84f88cfe918e00865f8ff400de8141303fb72760201a8bd8b05c2be08729edb2fe9b0ac40ce6e5e098c48ff3b1f41a699d8a03dc8507b7ce45c4059a204488615f62fa600c204469b108bfd40726df3e45fd43128009ff9c38100ffb10862130008c4fd98341105800e8eff2c421003e8711e5c641cfdd8bfe00c9d1b04b9712e288b1048a612e6c88008185c47020400042c10d9a24a087ccc683008077f7818e9013c130d0700120423849c0826e1460e12e4426e192a4cff0a3f785ef11f80123a50c278c2d84bc5,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_5 : Ticket 3 57736 11547 :=
  ⟨89,
   0x80500e2603079ba0000000009440265678826de001bbc000005a400009b7f8b86b00000820008000381c02280c000006cb1a402011cc08f01004000040d3601b5c0a9b7750a04cce86619dd0132d80000414000bc3,
   0x31981cf1fce67e30ffce67e30e02fe7f761f000303787c7eff0403400,
   0x1738004c17bd921c1d0ccb6b78403000004108004010200002422269104a0204420cb4480c0c888c0ccf67cefedd98f9fafcedf8fb7373b5d1616620296a1440370170405e3c43090aa42a81e09d2bf38c1df3b37d2010200816d00b02bab890a802000a48591afca00300406280b00c40012040ab0466140500bfe3fdafe9e18ee0020f8d451b95aeb16c2290b85a0503449f0c118c0160fbeffdfbdfb93feeeffedfff3bffefbffefb3fdcaefeddecdfffd3f9eeedfdfdd3bedfbf7defffddffff6f750de31f7ac502580481f9f79604a60c52879d1836fe1d809021004a0001004002040a01c00600042280904208020018071510c0906221c4001a820c3818444b4200206501c004ddb7f5fe46dfb9fef7f7e2ef67de0df7ebcbfffb67be1afe469a11aa53100b9a4a302bc0cb4062eaca0a03544f2a10a84868dc5f101fe3594f9d80a46138324041248a43343e48e4508834268303410e0800a212441d1450188a324404030858c0054041068e74844054192741089203268080901f02c201308a00122060da01a00281005010a40394ca3012c4641c3844040400612c1412406880c117c21852040008a09908a3420842012a0ffff6600cdb1ffdec61deafdd91f7c7f7ba66fa05ff555fff1f77df7da0ddfdffc7c774e12abfbc68ff19bff37e9fdd6cf8ffccfb9f1267022ad73902e7eb0133c30005c65ffe52dfb84207ff7b75fdbdebe89b68d9373a8220f3ee60503fffb9f17f3ebad27f83815b004199f09d949090080a5e100d9dc4665fc00484ea05598fc8ae71b9f61508805837c9e7eff800416f3024a5edcfdce3e349f517723243484ac221764c55f6d7fe9480509433a5f6f7b78c012e8a8d841d09e04381c83ffacab3a59dcef410a79d20dc5a98f7e048b0cc0f1c9784258d015bdfdefc400b05affb86211084801b0038560910008350c0f1a02030980135fc02f3003058244a1871847e20f7c908706b0cec8808cf58c7f7fce9e5568dbfd02c8162ebdc03f74e5a192b4a5bffdee245fe480480f74b03ee2cd83c5b70dd8c804188b1a60962,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_6 : Ticket 3 69283 11547 :=
  ⟨74,
   0x10471034ec060a8000000000040328009d18e2063b80e6602098986a9ba44a3c00000000094069ec000005c0371c51000020a00036783416f4510010002880bdd80dde01b413a71c405b3,
   0x7ffffffd4ffe80004f8802041c0020,
   0x369fa424a8114cd2cae83cdd642a980080000029a110200095280e90d007c5a809894820200e2f05ffb70a4efa3b5fdf5fd6831611771030724292441f403f17c05932e6a56c17b25bc52240e8424a280088009a00102981c40c0512008a008fc018c0cced10a0912340022582da8cc092d3defffefffffffbfffffffffffffffffff7cb66ae7afffd9be2c3e7700000a0102fdf7d41462a937de450979e568452c00100080000000000110a00000004010000100000800000800900f61000181024004908020408202c91e5024f5038227fe98213ddffcfdff7ba6de9fbf7cf97d41c35fb635e878f08cf03ffd2680052be9127537610208a1a21d5aa4904e48106680a37d32efe1a02d3e080162b234360ae94f968c84c1d21204d0540008e2e043d5924a02104b04023028a7a05020057e1dea88408014e882ff218012129562253e19594100054b5680f1911048b9ae62400080006d831e4000082042a00047e022401b80005c5102480c040219218a2aac0880508bf94a9e4cfbfb6fefef31d37911795e6def3bf8299f6969cfff17e5db7c9fd6567fd3a7d9fbabea4cab46bdfa22be5f6be01ca17bbb3fefa07e45f6bee0c40f90fcebbce875fca0960bd440e31dffe3f640f030e3fd51d7f10b46d05f1efcb2fe3b2dfd5248d1f700a0c67f7e805c01852d08040946757ef443f8002f4e35aff1effd5df4f7bb6663a39be77ebffbd85501903f198399fdbfb07d3f7bfc21773d4a80627838b6aa47ffbbbfb88eff7dfd5dfbffdded16220fa7bf46ccf0025ffff69fbfdd3bfb20af81b75912b7de6f71d9e0120c02210810fcc8cf5feb8008089b11186d78280057f396890004d70920803c541d16220201b77e7fd8d079c0c2a1500a098b8160041925844c353fb6036025c2484101e101e162ee,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t3_7 : Ticket 3 80830 11548 :=
  ⟨90,
   0x195ea08e2a0000c02b7e0001bce030b04a02a3da100920000000008268151e03cb81686889041000001021872689225019830180001805ffe80039980cee0008b5020000000000000000804001ecf00000a07800477,
   0x7ffff07ffff0000013c000240ffc300000000,
   0x13048000efb6fb951729449af4f5804080800001400000000092b620a1ee57a4c02270fd32263cceafa67f799ac9aa004c83640c26400c59a028edda2124686004290711000060111060069c8454218418c7120800280b10600689a04cbffff3ffeffeffffffffffffff7affff0231595af000080092d020011b569ff99161598798194081af8538ddb8618f9c661dec400400010000004000000a800050002084000400009100000008000020420402038800000006811c0205c16bc080042b22a48410650130a4401820094278041480a306c1c8898c4c006282fffcf74f8ba018400ff513fedbfbcaa7bffebffff7edefadfe6edf4027ffc5ff9c6effe35f436bb4012a8823080327c8985daa907b90c471ee5184e46493a840c8b0d76de0afe653b24108a4a218adb7290600291ebd403cada063e903060dc846728ad483f0804a1603c615ade02b109422212140f48624062200a920180524898b9e082001200b030210825900a722f2040472e6b005081bd46ba11c80001a0e000449d9afe0f1660108146070080500005000884c78249da82814606510280890914165500108800f211aa4c04cd84cc1ca52800d881c241214181614c10600d204956142a00ed3c983fc6df3b7ce589b7e012cccd622a9dadb000103800d7b7a4e20ff6b78c15a37a6fd03b4977f4fffd880426100ce906c142f256bc89a77fdf0ecc73fb95130ffc46050874ed844adaf1338b1c603e0281240f5568f475d54f3bf4cf7ee5fda839f7227a03c5d8be277efaf16fefaae7c2ad6999b7fd0480121448550953cdcc8d01b9604683f8230040b118fb5f0c088c019ee40000400514b235b6e640432080090baddf10e3429780200882e834b730491e7bff801350a082c70620807108b763a94fdcffd7f80121880879d813dd1acd84502c20ee568b7a6c72713ffffc012a1b7c4d9bff81180519a61a452e7ecdfd3f322ea8cfe685c5fe3c2a08bbefffe1140c41fbb7e7ee72a79930dcabffc114205e7f786bf963fc4bff75ffc34377e956edf3fb7d4c5fdffe000038836fb08e9f19dff7ff0045bf14b5617a22dfe7e253ff477f83ffa1fd45db1a3d8d7af53ebe76045df20036c889597ffb68ee221292f568ef1d78,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a3_0 : RangeCert 3 0 34641 :=
  ⟨(joinPieces t3_0.piece (joinPieces t3_1.piece t3_2.piece)), 4,
   0xc0200ff000000e000009c05ff9bfb07fa1b1ffd1ce4a060717048531f8089e4ca00011a440400830531310c1c1e6009940bd3bc0c5e13b182d3359488c6062451e0b91090c421100a2b5003b000204010090001019a064068062558070141f038400385054bb837883bc0f3e07ff8ec5185f84f8e77200361bf7d0136f3ffeff2d5dbfcfb5f5bd5ffff81c076f143c3dadfb05247fd3b00100000800080000400000000000000000000000000000000000020000000000000000032ddc00f404002015000000100013408ffc2b6a037c837833e01900c5020800939ff5ce2060c68060033fd00556cb77e9d7fe7cc5fe7ff19e03420000018000002f00562ea020ec8042c0c14a0af20905ca01a0080100801002003ffffffb7f7f0cf330000003163016cd3ff4e300404948c8120002810e4c0506477901011893b264c8480f6fac41220abca61804285fe03029b56016be08ac2fe0000000001ca284961a8d75eda796be0802c8572e092e63450dd02110ad498804022ee11e41d08f0822600810000400001040c1002984c96403ec0c405800004406201050088002012282013090201001d42d484485163010120a19a2114b01120986a3980c6430005240c28014220d5402c002c282384000e1020fc53f7feb8fbdf9fde41c0a7eeaddd9f8ea53a07d16709ffc7693f77d3eaf5dbf3ffb55a7ce398f7eb7986424c1fc652e250d50808946c0210a201e001b6ca500a8050d1233750baccfe7e3ddbab5e80629f316284e84f53b6002504426113020f98222aaa4e3536104421923483269721230831e61ba67749105c502bb5204142020080000880207420099003c07661243287880a002400c0000900000040802000000b8a5000002001080028a410011880400048001281000894ae007080c809415040811081940224002288008600480108380011d24c134c30dc47a9ea7645c1830cd1111622cfa8ec6d1b3861f0702105b70813ae9224cd9a8c14fc145940620064200f8efc0238fd6206339622770a14b3c7b8fbb6f95e490bdaf2140b6b972380959361d42882c613954cf7182b535abedcdd32dcc3b200c0060003610800cbef2c82000000100000000017b7741e5180180f20020205850003c012b3eaffb9bff590038b9e4bc17884e3039d37c393ddfef3dbf5dd007d4ab97f680042dbfd4e7bfcadfefff3df7f7bda701f867febb004cf7e5ffe7abf9ff9701f8be90f1ef7f22f9ba0029c00462dcbbfbd6cff7eb9edfbb007ff8febc2005390003c7a0139343d59fffd4fbfb2c44ef7f74785f33b001cff967771b48a48dec78cf5f024295580a0208083d4411492474242d01204cc000000010000004000008000080000000000000000000040000010000020000200000000000000902454108002060d5104504891090b40481320000000000000000dc7300dee00f678000000000035e7fc67a77be9e80000000000000000039cc700205fc23c40000000000000000000000003001201f02000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000001040000000000000000aa0400000000000000000000000000000003f1c6fdfc0037fc00bc0000000000000000000000000000000000000000000000000000000000080000000002003c000033fb10000013e000000a0001fc00f8001801820c0000006004f700000fc007feb807b7f7ebfe53e08a3fe602005ff6f0035cdffa17ff00bf835ff05f3ef817f5ffc3fd844b9bf802fc04a37c04041a085603bae0077cded00c8b1e51b404f417ff21e2506bd7ef3f740701ff3ec2da369c3ebffcdef812b6f5fbabfc5951488191e022f9c328c8839bf4c05f0c2bca6c4c18580e7dc35f5d0d191f03630481400080074800100003f647ee803100e0112102e1787008085e41842404000011055538c4989140011000000020404010415b800011ffaf3dc210044182180403083fdeb2fb405003003fff888ad11bf7b8fffa53ff98de0166000008eef48ce4495b0c61d5f9600c806041fface408e020620bfb950a305a05a5a50f0000048049200048000002cb0410002cb00ca0000900ca000553bf04418d3be088848945fec64894bfa627d43d82efa96e66813eaf63febd606666608408204494f0a785b5852c29a9dd0ee92d524a92c9c68e345e5992cc989770bb8060a8000c05880000c4162008518000ca0700010ca23c000f1782ec42fe4286e42ee908349cf00603993040103964c0008c5281098760a03898d982017460102100400001c000000010a00400200010800028001fed40fc0382ba818397e1084760b750c063bb8081dc100000000000004000000000000004000000400020000000002010000000000000000240800600000000000000000000000040000000000000c0000001000480880b800c0920108021000040001e020c01c00008000040c2000000005400000180b92e34fb21fce200000800722170f47c60800c63200008000085420000000000002013205c1003700c550019403140100000029000400001c8002e0c601c40180820000c30610203b377eefe2bffbbbffd9bbbb85fd5c4c881101d400444002644447a02a04c881100d400440002644443a02835d8f99fbc4896ec7faec667f20aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffc2fefc0000000080001400077ff9f910000000100003d600000282f81fdc000439a09010000000000001000000000820000000030384a404025008000000000001000000005400000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a3_3 : RangeCert 3 34641 57737 :=
  ⟨(joinPieces t3_3.piece (joinPieces t3_4.piece (joinPieces t3_5.piece (joinPieces t3_6.piece t3_7.piece)))), 5,
   0x3228000104cd7ff8e002000000100282ad5a11b79700010624357b6d42c008660b0080006312800681cf7ffd1113640000000000001fb0004a04ff18404dca85fe9edb3d0507a668426f322cb22c0040c18a124d982080508147bd7048125b24ca008ac1608548524862089020100088009098012207cac34f190410a71016044b802224046ae31645152ff3bc313ff48ddbab67096443d106e86cf7c66661b54b741031c3209c0018b60e20001180a06e080c01132a7cc4209091e19004052889004082800020010e2085e5020fc1a00c0903d10000b010a4d477a699f7fdf6dfcfddefa3e110d40010930a303040a2b4806a886772039ff765df1c01ab73b703bc97ef5803000001200021be2a00b067e5ec2da5bcef1f7840c1f67e5ffee77bffdfaa6fbfffbfef9dfb79f48f4f4cbeccfaff9ac1c53bb8a5b7a57ff6dd7fb36561c181856fb2103061da00000000000000000206042140000019b780cdbb78000101bc00000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000002003912747f0021a1ff0001156b92038a9f5fbff1fd3f210342e01037958009f78a211b1807a22800008060201f07a80ab5bfc00502beb5bb79fe172a676fdbe5ef988e39ffda9057fe6353918ad11454008801001106840286007c410589012008018000033c01c507077d080076800120100000233b1a04050801003f80800006dd2c4c3df9a0083e014110a05c0987dc071a417080666660000000000006e1b84f13206219c503135680fc0fc0fe003140082100401400dc7af35f97ddb83540c50841a20080e70890058838888004a302c841efee7c31dd3ee3d8627760000000000000000000000000000000000000000041000200000100200000000000000400000180000000004000000010090200000c280820c800ef528c00000581010000000693b3ca5e1b1808500c0400000002b0000024000000016909ac14c4920103c10af7ffff57bffca1000015080054200000a10006fd8be3b7ec7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff907e601008000010000000000000000003f5ee400806a00400000000000100000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m3 : Margin 3 :=
  ⟨3,
   0xc980012df6005e835de807881c3002004600e00000040001800080002801b02000430808c00c007f5fdf54ff4ddffe7ffff1bdd3fc81450004a10a54385d000104d1007e806756723b3a0c231de591800cb2433981e0824190008041244383018002351686c046043000d440080001670160380405221c0a01084a03044104012000690c16a1244000c28618204020130488a041220623021205a0814a4060c42467a70043041a077dc7b96bf852f56bfbfdf78ff1ffcbffec5eeb7c9fdfaff1ff3bfffb7ff4e68dee7dd503ed9ceffdadbfdbdc777f97fc05b7bdfffcddff7fbfff7aff0bffefd9b8e70eef8b73ffedd7fbf46f7c7bf7fec7e843072fa23ce18898027abeddefe97af9c0afaa2b0f7671e7e7d639e622d06e21082c18ee146f3df55763bfd5eefeb42ff95431e3e203d64d746e4095907aed7779f1bfbc14b19aebabadd509b03d21306082f9b66a2b7a7ec295e0e87f572ddce834919cdb63fdefb74821c34047d7f181815133dde6fd3c147882548904d7dd3ef9fff0fe83aaa76880300be903e89e5fb07fef88985c0c043972c67bfbf33f5f74dfbe8fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000002000080041004240010000104102800042018001428a0100882020338104062130000000075915ff1ee64fbf8df7a581bff7fc5f3cc62bbf458ff3fff5ebae848b8ecede62374fcce67fff2c2fd3ff522f25ffcc138327e76b0324bd224bbf122fe75242f3a0405fbfc18585421e149435b218dfbe9214800002d34d517c8e401bb232032089c32a0200000e00103910655392209200c271100330c5422a20801500100002920064409000036ab2226c883006680338a3443e4018338a13150a802804501008140014100114a08008013908a007228a484087503b57228d42921a8524e444a440a9954c98f912205006a8035445400000415424542834321ac55930008017e09991a85c89de139040001008075fc0186a0106a8407b9ed27b643000120324129113700e3a0001ab181fd726dff00108441111188c60fc428980007ad032ffddb77e20982450000082430000022000000a062085c2001050100024a380884001010600243600000e21600028548024020002434c959651b0b3e8481c01306cf9cf128b64508a4811092c04a17150428c6cb03c935b07383a4346aa6c97c03e90116a6c329efbeed69d56bee400cbcb8f015be494897537cf87937f3817df1f7312dd23d9ccf0d7c3fe90dd93c057d56e925392c003800e04a0102a8403e2052e0142448553c9178296814982c14410130d0020eca005630d2546142c0056410603011508888401308703e41800104890cf154ff148000898082d0aa93480448c60203f831612ac346c80a2a017c0b01002296a141d1af08438c594a00369cea10a1fa0949ab252d11100071ac25f5b621f91003c78e792ca93720b18d5854c289302c0400000006080000a08010000806001811400080088400248000000000081000000084c800aa0212d2801a0140480048249022980000000800004802010c0800002508c06224204000404082000400800004000100000028210504244000244073105414010422011000400000002002337d8c8d1be77c660244f05409101880a08bc45600d00009a00002000200810000400082885ad00010d804c04002c1400001e128001d1200067141f068018110c40781880112484c000040008300003c141040a2e54a106a01d86517d9022240a800800000000268048060d028840103f0fe2022168002001440401040d1fffbfff77ffffbfff7f7fffffffffffffffffffdffffffff7fffffbffffffffffff8dff77f9bc072c6fefd1b5c9dbdffdbebddfdd3fffffffbffffffffbddfffdfdffffffffff7ffffddff7efd7ffffffffdf5dffc7f73fdffc0000000000000400000075572e16fe2ab347a420004000005d56eb85bcef8179edfeaeb720113109c8743bbd159faf825f7737fbffafefe7f52094203210880880006b010480808880020400086381000000000188005000a240200212000802009d2001c16099b2a229410483c030d9001441cc780240b1f20082e0809280240800a3412a3c09839708af6273c58549e7e436aea1fec35fff5af8c9c50f87d06fff7ffbff6bffc73fd6bd0bf61fb7ea54640316e5103b0d39a692390c3101732b4c0642ef0a020227e3c689c31e867400f42c2500cca09219434308e012b5048692922780d964262e03a8e044c007ec00c3cb20b5f848508467c005781269af9154581fcb91b8c1986944504104a345046044029f8f081780efc48a77854379a47917850445594c02242dcc74da5c5e0802da3d4806f5f53b849dca182d2e73c00797f02db4e198c070ef43d949e536d2913193c7b01b9f7f23df35b3dd5f3da360e0ad23a7dc7bbffb70728642796bcc47d0f3f68a604850390004200090510803920000090418c0400090a0004008120023010c90510800196a02122c80522800a0b00801244002101c6000800200401204000062000420000400008008802020054008880d080c402584080000880b8001428099412804c1e004028000100080401206011204010008541583a0004024809d0903c0514002c098001111113000210468021080010098006410b0d80c10010a220802108f49451200228203772004d198c0603084805298809040a1a000150440ae90a00804b268804a376156813f31ac005c101147c061b116000c508c911285a81c2000b3a2a202421120402013c1a00b256d584452f0954a80480ae0c81d1280655f4b68d1892aca038920670a208c9d50a0cc8882573481085ca8d1143a402028880691d390221022123420980258aaf7f82fe0a9442ec001b2699900869c2bbc00d8808007f3ae30f5856c6073c0d87f4aedc1e842012a795319fdc6d7a05ab46ffdd9c0e77dc7d0c7e7bd26cf34557efdcb3cc7cedf238f80759d4e403cfc0c412380f618d40251596c02770e01d92e04c2cf82453c0c421e3df59350fa1aa35eefea99e28a02402ff1c288d42d8d6fe1dbb8491d0e34fbc841bf75b9c978900606ac50f3808a9d510d0234020e0012c222d0224340149c037800400100c0001900e6305201dc10a554e3d00140512083c120d17651390e44a2260c1c04230324d8998188a40ddb5e449060c1a26082d8060ee820132306a980000500810100804160111450239a254163cc00165201570e48916069c0200fc74d4f83a5954010e2c5c02d618202e9005028950210098006858a0029040a0083501820c820032e0e438a204b510902838029a2610eb041c284001a429b881af1eb027a709505c68c61d4b009554415016c2650d0937cce4ca401b366e198b313a530be9d216222b29f02d280c5a38816100044446ac06048c43d7c2001e4fdfa38825c3acf541911ec1f92e0500c84e04d5a61285b0874dd54467c21910a1e9c413a584410261371dc268c8809330103b733186200004a06bf0ba02b410881200808885a0020019b1241206240800240a8602021220020060108000248800100304001000402a89100200142004a7d000c6819802080cc080340150001a004a00000840a6112138000c05445b01009dc02580a80001d00684c220482002058122010043010054060410060158821068060800a4418000072288801422240d81c800200014ec08830c0bc84080aa02800002101000220010850da928c84007020a210160042408430107801400e208808a341a82c0000809130ac0040770fa040141020c78000140550b4485dc0000072080204400108080102206818091d40888820098371804708e1781000560d02141b3b00281142000104e0033083042080a0029512000484340608008a02d2b00a8c8d0a04001a004244236a024003029100000c0504028904811482700121e00011f824200064402416501000023283e50c0218143f11601a95b6262021a0014710b4000403b00501b73f8131478010001a2100c101a9b987000022d3026a1328008c628b04042400105185ac842037430004ae723067c389849748510a797c9ec2e01146918361f4d6d9bcc9cc004c81ce0403748418840200385349cc12325104420ad8620916c90e8ec3a790b031b83f9e078a712f6e13896c0876dfb91bc20c000c18004b0064f4e4306b614000f810ba23300217aa09ec65807c02c01166f30c4c2a83f000cfe4144037f0820b36021e00455c0c028955a9f3d540180c0060c02e543e4110c8b8801ac3644d7924be480bb7d73d8aaed0b8d4618b21b99d45c9900675f5d01c0003ea3cefd2000073881e5ddfd16f7b8a60222a3da2fb0acb4b2217803238f451809a7d7811414f00021e435eef4be07b906a300820670002d9580412970103c33c0581b8410afee1fbe9ffbb7fcdfefc3dff004800304835fbff9bc7ff092fffd3c010003a03efffc673ff8de87ffbfc00000000006000630039fb7fccfe1ffff5e000000007701df5d7f03f3b9ff6e1c037fb7fc00000001f8387de20000de1ffb8fce5fe83f070ffe60103ff58000000003ffef9000075d01df0e7ff3cfcf9fff7c80000b7fc0000000ff9e0007ebec7841ff800e7a2f02ae0008680001f63f9481f7800000001bf37bf803ef03e0fff0000f75fe17c0000007003e3cfecc00e0080012f97ffe0f7c003ff801e003fffb7003c0000007d33c000061f3c700f100000170000000f600000f80000c01e2100386c00000740000e0063baf700f000760000000e8000001a000003600007181381c0000e1ce19231fc020600098000007c00086d000020f1c8190cc10086776002300783fc0de00c818a00d82f6fb007b8670204020003e0ab803fd001e543983ef41cd60005340ae06e007340f8c7c2fff3d7ff1fff1a5579f7bcff137ffc1ffbafffb796fbff8fffebdb87fffffd537fefffff8fdfff7f4d5dde6bfff9afbff3ff7bff3ef0af1efebcdf83ff8e7fea3fccf7ee1fdf27ffc7ffffffe92dffefffebbfdffed3e422fffdefc3f9fbf8f75ffd74f85e6e06b91f0ebb6df3d7eee0df3fff1bbd6ffc5e7fe78dfd15cebfffffb54e1f3937b8d3bff6fbff75db7e7319715f7bd1f867f9dd7ffb97ee7c533f90ffecfbfcfddfdfbffd6fa44e3f4fccbb73b7bcbef7ffffdff99e3a5fffc33ff6baff6cbbe95e2ddcf7f474ff617dfffa7c1f7f3fefffebefdaddfd284fa6f84e5db09fcffe1f242d87f8fff1f214fff5f5f7c5b29274f7b44fff717bffffffefdfdf5fffe7fbfdf7e4bffeddfbfbcf7bf7ffc36cfffbff9f7fffffdbfff9feee5bfdeb7e7dbcf83e1ffff36ffdffe9ffffffffefff7fffeeffffcdfffff7ff9fddf7dd7e3fdbffffefbffffff9ffbfa7fff7ffeff08000000204041400030080410368002440808610810007926000800c100000048000c02234804290304860f83c000192004002c00000000200100002200006400001000c04410450380480000208000000c0080b0001000200100000004080828000601008206d0004881010c2102000f24c00100182000000900018044690085206090c1f07800032400800580000000040000000440000c8000020018088208a07009000004100000018010160002000401ffc13f15f9cdfdeb84ddbc75ffdfbf0fb23827efe57dc5ffdd9fffdffc406fb1f01fcf3766da7f5bf38d27c170f77fffdff154fb7ff39c6bffd6efc7efe7ff9e7b73fbffe97d77fc0ffdf5734ffff4f85e37627fef417ff79f000000000001e780ff8007df00fc000000000000007c7800f0000038000000000000003f8c007800000783e000000000000000000000003701e0000e18000000002fe07e3c0fc0fc600ff00000000000000000007c7801e000001e00cf07de017c0f8f001e0000000000000000000f0f8000000fe01f1800f003c600787c000000000000000006100000000000000000000000000000fbc000019e0fbc00000000002000000000000000000000000000000000000070003e3003c0000000000000000000000000000000000000000000000003cc38000100000000000000000000000000000007e00000019e000780000000be0001bf8c78000000000000000000000000000000001f0000c7cc46000001e300edce0000000000000000000000000000000e3006f338007988a000000000000001ff7e07ff000000fff80f9c8000000000000000001ffe403de4000fe0398000000000000000ff0f203d8100000000000001c61c030080000be0000004400000000000000478040012000010000000000000000001800000000001000000000000013e0320400001c01000300000000000003800011800000610020000000000000000820000000000000000000001907806e0c000f20c00110000000000000003a1001800026030000000000000c6004000000000000000018e078f80006e0780062000000000003cc06000100003032000000000000000b030000c0000000000000000000000003cf03de000fbc01f800000000f8f001e00000783e000000000000000000000000007f1800f000001e0f8000000000f0f80000f080000000d830048000086800000000000000000000000000194003c001c3fc000000007fffe0000000707ffc003e007fff000000007fffc00087e000000000000000000000000000000000303ff801f0007fbf00000000ffffc000001fcfff8003ffc7ffff000001fffc40000000000000000000000000000000000007e1fff8003ff0ffffc000001fff8000fffffe01fffffe0001fff1fffffffffffffffffffffffffff9afff0fff8f00ffffffffe00007ffffffe3e000fff07fe0003fffffffe0000fffde07fffffffffffffffffffffffffffffffff3f001ff83ffe0103fffffffc0000ffffff80c001fff000e00003fffff8000effffffffffffffffffffffffffffffffffffe078001fff003c0000ffffff8001fffc000007f8000007fff8003800e3fc1f7ffffff47fffffffffe023fc3ffe0003ffffffff80001fffffff800003ffc1ff8000ffffffff80003fff780400ff07ffc03fffffffffc1ffffffffffc00007fe0fff8000ffffffff00003fffffe000007ffc00380000fffffe0003bff80787bfcfff833fffffffffe07ffffffff8000007ffc00f00003fffffe0007fff000001fe000001fffe000fffc700f9a01e0002e01e000ffc07f700f0000f00f8003fc0000007c00fffffffff000f8000003e000fffe0000ffffffeefc03e0007f01f8007c00f801f0007fffffffe007c0000103c001fff80000fff1fffffffe000fff000003ff0ff8000effffe1e103c000f300f8003ffc7e000ffc3fffffffe000ffc00000ff03ff8001fffdfffff807fe0007fff8003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe60100000a000834fefffff5fffff3874b440c40e60c700ca9ac066634a1cc011824c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done3 : Clear 3 :=
  closeAll m3 (separate_join a3_0.clear a3_3.clear)

/-! ### Residue 4 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_0 : Ticket 4 0 11547 :=
  ⟨168,
   0x38a8038b80a000c412483480020132452004514e507b88d0000018000000001a2d2246d31006ca2a045489d0080002294670d30404000186913a0100003ea9aa00032b98aac34dd7d54d01c6d8fa9ba34814d0172d19374073303e202a1beaa4815101d5c650009364490a46912289ba28b0dd3f671600bd0704d14489224853850120008880d903e207d729400003998009170214d407d405bf00230eee91ac001a1e05dd23795,
   0xfc7e3ffe010180000c0400055faf8fceb028000000000000000000040198034030001ebf3,
   0x7e0fc1008090525110ea09f2fe74e73e117a016617525a04d1040940c048302708016b7042280ead580fffff3efdf0fdfeff3fc0335d1b61b4cb40001004648905cdbb8c9c67413cc5028ddda1a9d2083b06fc20480c04001430c14100885c300e050400012c00020401c442d7828d0c8470aea81a8ba14fc000404202401687d4f2ffa41b0dd88dbf73f5ff3cfc7fefe1887edffffde0798c502687503caa11a176deae99c6c0b5b088bc1e8d94691917204c9542d50fee761a211ac05818982014d800cc000c810080800840d8808b00401202801532171c040880821c35000018e681200404a106488404140744a4113018a038e008aa0b9942153c508034a0d4216089d0093a08044e749bdb0914935e7fb0e7516e621fcdcb087fdc39b01e0bc2991ff6cfaf2bde7ee801010005ec015a0a5000819da8000014049841210592ba69869e64c3a02ca7ea7b22c0014c8862111e20de1375998bcade31049abc8d3f23791803000a23bf378e07200bd8021345c4009bc6001002009a833db28400106055e849870130d443ce227cfc844180026204c14402d428179c8710fd78cef65b232fe242de86e9339449ccc217741220ff8041a0,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_1 : Ticket 4 11547 11547 :=
  ⟨156,
   0x48ca0080028783457e40e5f44d01005337b40403f2ee808003e26e8b20000400139d8200005437c4c039bfda2434b5927200180733f64c0cc4087d5dd01000c554a7d54901ba28b06d5000729ca68b48de080a0000002006e7158c001c8cc007aa606620400e660391a01f6e82021489384dd145803646d00861700ca6040d80e6f6a8d2053471c64d903e2b0e82054489454dd3746902a2449ba4,
   0x37dbe2090c8043e491000000000000400000004000c00058099120b06,
   0x13f736c48000004500297dbfc587752c100144f16e267b7d3f32cac820292040948400000c100200088030501c10834846f000bd50d4a37649b649050005627066e0de453aa363bdac73f1279da87abc7a7a3ee80c02090a268d754b042081a203fab4efe73eeaca399b8a987c2fe72000571acaa170781d840090103481000036029f000000640220c000e402045a64100500450a21680c014000092102008d282c789f72900800d238794d9205b084144401029059829ffffffffffffffff80ab9bf7fefcffff7be3cebfffff4fec179ffdffbddfe6defffffdbfffc13e3afd5000000500166010044af9f7fffa815026b26b6ec3ac5889233d586369d14a7229d67effc81858822800801001858804a008080010100080080110000108000000804a001504002004000810001004401a1ecc11a8804c68ee086a901015182b50c158428abe80ff6ec037af10240a660924cd57aa073aa240808a702a279736dbffed9bcd1fbd087fdbbfe5f9f31effef29dc0fbbfa6897dfcdbbfcbee3954e3feea4fe69fb5e3cb68b28faa0757617c9ca0100495616b2e457a77396681e8491c50267f8d0c4890e38a1596f7fac3364382c0f08e12f2208e201411c066a243cdf4e4c76f3be66f8156d50ea3617cf3b289b29919bafc7f41c49031f05840000200d48d08022e208e2407000041458021245020398842112548021140cc29043001424818c48841290800d20528a8411a38104c20290000001002043204011a8289031002234d535590011000c005903148144c898016c284084294895cccc030186509a02202820850380000601150a59d08540022f56a017ff5832ca08540a000088315d1c00056200043ee2ea43faf2f7ece8e16780ed48bb1e7d09e05846fbd04bc3f8c04b4de00eae6619fdbd343777ad29f9e27d3ffc7764f653db50faba206a37384fb0aa213cef215defd7ba2237ee6346fe5cc7c041dde1fabf73b047df3678faf9238f9ec1e624e67a490d797ef8bf8173fc48925e8390ab19613d036ff34587ea6b65d675ff663282af309193518cf81ffff5d97b1ff4c00ff2f725486b8373ffcfdb9d25ef29849d3f6f3884246281705effbdf0b9daff36260ef5f43bf356080d86ec2566044095d33fced71590400048e8534a8046200804485c272416982501c4803206d202c350108e1e790600d6403462020025e890580be045a79f7d064ca307f0301f018c164f08001bc8d1612702041258208840103bcff8e63f74cffb73863b00f422d0403f006373d48219f6ff84e44a2f8d4303e031f248a3267d2705e061e6bcf120dfeef2102f0c3ec1df3951108330e8076d66801307fe5c6020568,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_2 : Ticket 4 23094 11547 :=
  ⟨134,
   0xfb5e12945114400000402878015a300000597e62001be9795490232d511451a54001e3f8b040000e8e039b83e916520001a2ea4d40801c1d4a011ed836a000000dce03b78152e0524034a80001cdf455348d0149de11a4005000050088e108620942e8a58462d2a40c409da000a34314510280829c245a5bd4c4c504b272a1e1020d9,
   0x2eba7fe7f0882c00c0745160060067cbc437244000109e401198f0ff7f8800000030020,
   0x1ded3df8f5f01000b1a1f33973461f8416b9e45b30511200004000c042000a8021ca200049507697403381cbc33436254007578ff6d1479fdf0a6f987f82c1ba886ce00b01b515e8b54181413fae4a185276a932631cfea88401f2b62b54a01a145380898a0f010680320160a1e8808413002209c114102e95a900eced3be2eb7b210909167225378000b1cd7db4dc667824cb2241182456c70f0105f9fefffbf7d7fdfdffffffeffcbffffff6dc7efb9bfffdfdbfffdffdaff7ffffe7fffffebdf71121000822f00e5747fc4b3f57e53bac6d2df8672061d40fe7ceb022100000510000001402200400000000020040008302000a802c042088020283220606c09064140002289c0020f60a50808288f810028012013c0818a037edffbffffff9bf2f32ddf26ff9d1ff7dffbbd5fcfef87cfdc7e51766551a052c0477052edec501041a6cd7bc8e7da1e8a3c32052062196256144a4d09ffb23fe8d79a2510c0237140173078bc08263b8c599f846b80c3216a4181b002216405668211503219248968e201018068000f590d4868800036245b32210021c00b060e20820684c030872003032010001013405861040a04c10880b92cd80c8710c41019600264008cc0880118051100584b03105c6001c089217c06e38225800141081ff41bf7fee5badceb9ae46295563b65c5397bfffa1c157fae7fbd8f7fb619cf938c73a947ae0d028d59983e31ffc0e77fefac5bbb9ecf2a0b65edd232d8eecf831e2e48faa0eb4285f93aaf4b604e87fff8de7b4597bf6f9e70684e5a50052304703fb8effe818c181a9303b9e6d9bfb47673ca7049663084e0500a605abea3017e2d80041a4ee8b93a041efff942892802c802b38d7ffe4d43dd9324187ef1156984138027e34bf3a9987a7e6279d601d02c470801d908d018d2104109bf31abf7af8adea4cce802b6af10818504b209bd42271041fc110230aa7398480905203f0afffa181b702588367e4443049013b70630006a0ab3ef180ff691c3f602e50f0c0a003fc6d49b7cf2a011d0faaebbc13f9868aa90e9011048f60501400744d23b94603878190ce560ea80554312906075d800000144cab00a7101cff464744476ec53effef3e03c040cbc4cfc56bb081,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_3 : Ticket 4 34641 11548 :=
  ⟨92,
   0x10ffeac800000a5e029fa18d45000100e4e0878ae689a70800010400000000027e600018ae001ccc06f300920000000000513014fde101d1c05afd1f3c500000080e3b308000008038f800f8a1350292a1c540021a05b780d765880053701c8c075b,
   0x3ffebffe0bff0031000000000741e100070,
   0x8681c446e37995cefee1967ad49842ffb4cd44a00c02a08000004008010032048c78dc21c6428914020b3bb32d150bc0facda88ef9ffba0247027780c760cef10320663f6086111a56316400992379e27b098c4984806200882046000082c80be08010c81112900e002191100080821201c00093ca08206811483110d0ff589041b0bfbf7fffffffffffffffffffffd3ff7fffff70fef3ffffbf29cdda00000008004160563fdf1fd9e15018519e3d2b1eb3e373b30a2c613e2bc5e1e5cd02080010400c00240010180004040201400230108040000200010801000042820800824010080e0b8c54a07b2c00243538d102006b800747176425101013109920c248218407246f7220ecbffb7995f3ceb1fff9e9e1880bfb5e7fbe52f44fedf7ff7ffd9ff90fca6c3f7b6eecc6fa140c4e6115013f84292310c4008565dfc7d7ce87da0adf027b98a924b0b52c78dcd22af2e20b01b91d0310052de172a4db1a60c658dc4078cef7fe927ac233336c03001c022c20391e90904751b1c98b20a804108a64017145ca511138950a50405038100401a18405e8c09208780540206e9301d0c865612a00e6b06860482b470842124028f64002248d44a0a815ea016b18840038b3128d10044880808cc10440806926070c0c1010900101800d0552f880b58000088440405408fe3f7980fdfd002e568b252111a3cb70f47ffdb80d71a17e3d91a1017b558044302c00c01fd8fffff945de7b6b2f46bae062f5efe785efbeff4e4e94133ea28d7f3fcd53af7f7d5d8b26fff6a02e4ddbcd802ac2063730223abcf6871a69a80677cd305c2d0fe9b823e0ef6738da0f7ff25e8d2532443f32ded29eee02ff75f7e7bd1c0a456780fd45bdefffff3fdaf7768f7f73ffdaa026cc50104cddffd7f05960383b1bfccea09f6f9612e78b3cca100820dbe02d4f4eb70037fdea7decd7f9ecdc18e5b2bfdff9fcddfd19bfefb349d09440f0490eef96a356600ba0966fef110400bd6d82ed8007ff9fdffded85e6f4ebe6c855d87156d7eea2f56490f9fffe3f9529fffde52e836ca7903ec144920517cb034ab968b178df3f0cc995b6f61b6fdc083f7c110402d5315a270c30e7faf02c421788172b802404030818f4460780600a94fbb3,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_4 : Ticket 4 46189 11547 :=
  ⟨101,
   0xf91a74501f7c0a0f1b74d127201c54040c29ecb2d0028d606398142e28a9f54d540534441c4116831360029fc0a480430b8052302a24280001954000000000000000221200234713377d3c4a5632827632000807ab01a294e422280a7e6e98a08000002806b7,
   0x7ffffffffffc600000000000f8000000000007e190653dfff17fb017cf7fff7c7e00a800000,
   0xcf38b800491b4bc1f201cad4ca05a27d38414101000182140084010040912a40994025410031cbdbfbfe51df7ece8897254ab010038e0af68204c461fa0680ce9461cc80a0a50c404a0080400228b285022104070788000046dc4d3fde2a0420483a0150b814038fc180003f7b7ffffffef6e7ff8fbefdfffddffffffefc6fe7ffe00ceb80068c2e0e8680020081904800097b3fef261388536a1b8902a021d6c984fc5030588502000000000000402040000080300000095000404400040600412019162c0040286271d110b70c811010009020895d403a0008667df6cbdffdff5399c23fff98f7dcbfefb2479bf192df803e0fbf9e4505ff957c3803503cdc1ff029a74429801839010ab63e0024e01b9a126cd64a71b37790a22750a0d19bd739d9cad9941809d2588000522c010268000294022c0066f8978508900b4022900532001468c06ee14192b6563ec028022b8616089c45c805422080000c400a818f52028881045705883040f00c8080809300a2010bff27e3de65e8777e7cf07a5282fbf9f19fc4cb6f5d885ee779cb9209b40b6f8438a07e74a9beebfded0bf4602df0401146457af2ddccb827f4693f9ec7a89bf7fb28b410d8880007363bde50197e1036c9bb096400823c9e210f0047c3f61641418d5c70b6b7edffdf4a50e05268066f8a43d8ac52206057ca5c8e0281aea284d7f19c92e3008084b285f3d015e804bf066115675335f72f3906e0b652007cd00821013b1f4258d401012467e3f405c0b0083f4000240f68cff37ca802826f8a2f822c3d4c000a0484080001450c8261b372443a418a1e0201cfbfe00de91c0067002cc004f1c01c01b46573d201c1c9a5cc62e7115ae2ec74737802042f6011ef475f62f3,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_5 : Ticket 4 57736 11547 :=
  ⟨46,
   0x1440000042685b36728000105002140aff03b7c026a80e031740201cdc0023dabca5000a265e5094bf99146d90092c0144c06ab,
   0x1c3be3c423c437f54021a37f8840,
   0x17394b4d43426df10000088400080000542c05404e012200940a48fafbfe63fb47edefdbbc22231c237108b1cc1a730071e00918fe10da0e331a0040024d00d28682153d2780c8b60882180182d8127e09620809aff7e3ee6c85484eafb8b351121414de509c09ca10b86effdea5d7afff6aeeafdd7fd3fefff5c77ffffdefbb83fff5f9bdefbf27f7fe3ff3af0006119ce2d9f1e1134c0fd9000009000000000cb42003803080000000400c0808242e6a701176a00045a064015a8281077ffffbfaa2ffff85aafb86caf9efddffe2df53109dab913630424708211d4e9d85b67025f60405186db170c2b182021880c4204900453247334dc405ce8a102186a2228a0210a90c0342108284b0507423090013065de04e908c10301900e2e2044120a17502582550004a414043040eeb123601010488100b038102332280448158380142de08021933e7b7467eeef1f6ae9e6f9fbcfd7ffe87fb777bff6fbfaffbef933d7b1011fd5b9fda7ff3ff7fb7c267957a2433beda37ade1c53007f4d738e76f40ff42fff1b2ff9c1dcb9bf640b5eb89065ffda437df7deff3ddc001e8507f0ae44100870123804b640a007803f300c64400456625820676b97c802cb2518177f9f82970857efdf2150860cc058f8d6ff90103a7c1d36bcc706aa81007c2f23a67f7bc758e41b46ccad2a002358fe80bc30603084aece16ce799958af778e8077df4ddd402084cc01114080b19006050100eae03f401a17b8307c3c48e00084bf8c622014e129dc8a5ca27bfe0381040d235d2255f6521d5e8346b3d2e0a07dbd7390144a4c16f3df7f89f33f58b80e056f01044628,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_6 : Ticket 4 69283 11547 :=
  ⟨52,
   0x40601bae6e8000000002501fbb03b4c400000202f5c0039980d8e488920000450386c02e8006cfed5a10280c842bd011cc15d359471050cc059b,
   0x77fc7fe3dfe5003801098039,
   0x19908a0a05d5efb2efc0ca7c310336e0108080020000a80ef44b51080b08c1718b7a4df60e53fd3bc4099fbc2026a5002cf885a001028c1524052848879006197881ca0a24b7b001a300549a001c00c342117bc3a69c723f7fbff9bbffffffffffefe7bb7f7ca7addfddff000288d779080ff904fd91a400000088000000000000002040100000088000181112898aa20120500230410c31a035a884780ba44fdfeedf07fcfff5ffb9efdef9e999fae67a3baf7e04182f4c7d947cc40c257d42ebaaa08e1a827b303d0cfa5540515262667b104730c12446c8780880347082f208bc0452800185bb0228420dbed9821c0daa1cbc93a17842e0c492361a4e0ed926862e0740061471e50d9920469402073441155588a40063809038310868010601ac8041402200a500a2a540084343256c29fa1ddfa562ffb3d8c7b4a00a7ccfd9a335ea2f9d5e6faf5ffe8467991ffef2d78977d0d8a2bf876e3c03ef1b7ffd6ff777aeeed2a3e9ffbc2a2f90cd7968e70a663e87df6918c79b7e0d82bcd257f913755ad62fdec9c3fe433961fffd22d05007503c8f7efc3fc01bc50ff5f3e347de7b7cb0301962775ce7af7fe059fa2abfb83fadd7987f6fdffc9ce30e85936c89fea81ff84bbfb6bfcbeb728c91beff2575c066ccfe3df621773177c29370dbbac7f64fee072404009c28f4fe08a825c2656ef72a2c496daab71c0c404e06e024800004c04ad7e478803d2c3404488c8e11d84c85d512f9a600412c488633f95fb508,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t4_7 : Ticket 4 80830 11548 :=
  ⟨55,
   0x1ea92a6362eca027d800b2704b5d15208200000207a8c417480000281e002f3f80110d201b9c06c70182a0000000000100ca603d6e00505c047b,
   0x3ff000001c08400000,
   0xb28831954b80a6108000400bd050002000080a894c4aef44a10c55bafffd87a17fcdf9da80d0ab696888885f582f29bc08e1a407306c20201001500050038800c40830010b08032c4c004c80e168100b35c073ffffffffffefffd7ffefffcf6ff6ff098e73000040014a6c000fc60bffd2bc2a8a000bd01fdbc05f83a022c571be7eac00001010002100409a0008000b200810001410100100080a000000030840000000040000000022003210488ca46c10800ec4964a08c02182302dc206a54a0164881031b59097040e5b8402089f5fbabfeffe76f1b2100327dfc5f76ef79b73649b7ef6ad7f86ddab8bbf7bdebffe395ef77ffbd54e2aaa7351e966e000c07edd99407c72e212f81933d0e4565ea30d025fce5484728ec5bb45000a2314c944ae605300206ae41101809385544889910803e04900aa8f6006ba03124d0c00ac1d012504c00021090c50002181021725c281cc0860702690409000080241ac384e37128f038054c30644803cf6158c96002190d014148ab7b228eec10213348a204448c32b0e56c640aa4046528e0b605a08121c2a0000040188048923044850b50214a900808a020844284060080157c304c00881fdbffd3923ed25326c6650c2b5bba4407687680e476b3797892003fa3540661027e3bd252123268c492e7afaf784a086001551fc88d8ee3c8c17523ec7dd966b6dd8c9f9b68e04b949fe367348a5e02601c1ce03aa6421b3b779ee52ebca16f89ff5e2fc98396f0ff753a3fdb4bfe07eeeea9dcad285009052338706c890d4fc2e941def826300fec05a81b9209dfcf522a098e1891208080406709d61dadb6f32f00040a000065cbb3ce204966b2800219848a02079cff81804168c6f41c3b14bcc3f7b3ea53dffc080245010b7fbf85f0710cfce42a2f11e1476dff840c192396ab3ffe1fa6d81b55bac8d9d7766f516c39397c7e02d7c80bfff6baa164a9f9eff7dc688ba9b1e56aff00a5de7dfbf0ffbd3e4df3c5bbd069fdb79efd473bdff0001b281f7bec09e7f38ffbfc078edff6125cfc5fc1057a157e07a7fe2433199ff2e2efd4486ae61c9f8aed14866bb8e7fecd005116eb3fe5dd,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a4_0 : RangeCert 4 0 46189 :=
  ⟨(joinPieces t4_0.piece (joinPieces t4_1.piece (joinPieces t4_2.piece t4_3.piece))), 4,
   0xe010000ff0000080000c02ffbfd00ff103ff98820230711841ce4b898c8c5d28c010680403483426da8e067fdd30660008b0a05f476de81ac5c006aac803074000020800000000000000000000000000000019cf38a00411100000010002630c74e7a0c4b8c31c04180620c053b1e0a51451800282ff999298e1ffefbce7fff7d883580000f80002006004c01001a012e03d006410cc040190100920280ffffffbbfffc20518100e01ee701980060039286040000079447f0d7701ef48a0222d8cd684765f7613050e02110000410960501800110000020601c00020000c0202082180322440004a0070800334a516454421cb5c084b04ca2100404329b80d6240c1031849d3d2c98420068814001001673bb7577bd81db7ad9f20bb7dd3e39a48eaf3bfd7f7b6df498d6a6ee6fcd3eafdeef34ef550e1d51b900808976c27c92a447549284fb5f8ee94e63b1f89449457b0740731dc87de89fe0d1ce13ad413ec81c8d02727d4170c9f03272b2c82d9d8818209e60c816602020084c01004800008e200004040001046028c1094e2830011420a0002f081420290629050002ca0404ee9460630518041828b101009010ac680497000b6833c0201281016019300a00a3548012109242d60868526fda798686584187f9423e0b20370921c401d945c1b2cc7b05898398a24954c0269030b9f2e78c1be07ae2f28eacd0129b6c93a25fb62941dca19287913e942711d926e911bf5a3f3edfead7d040007a8381f3de840020000006defb468c03c061083c068266733e8e07d9cc6710700a73bdfefeffdcadffde69bfa2c15a9eb61e331f3bdf137f3f7b7fff1fefba609fe7ffce80efbfbffd7b05f8ff807e3fc0777f39efe4f74f0034810218d0c60e3fec2748be41f6902281dc018340fd9bfdef4b6c37fffc73cc10c6adb90737de03e579f17b77483447041444428018004001000000c002000c00006e8618086885000000000006404c0020000000000fad3bad80000000000000000382a0380000000000000000000000000400000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000080000000000000000082000000000000000000000000720f800500800000000000000000000000000000000000000000000000000000080010000000020060000e0db8000000a3800000001800db800068000030020c6e00000c238000002e007ff79eeb82afefd7f05e005fc7c8013ffff44010e1ffff8bfc803ffe463fff2bf7c0402bff496031c7ff457e00008451b54041a01e87fe80ebc5bb002864dbbc781025d13e5b01f9a7017d51e3b96f50429f9b38e0026a1537f5775bc0477abf72e2b21414f16c055edb12e1698df96b4794e0191de8096051e64d10fd6194e1ad762ca31db00034004000216c0611017c00007dbf5c02c1124376024440856712020000119ac93cc51000008000552413806309fff75c388f023d111effb9ff7b0a302eff0bee6ffffddffffdffe786e0382527eefd35c23a6260c7ff99fba2a82bfdc291c84ec4c8dc806c99b0000d8b004088914080000400016889ad0928e8181c8228e200ce49fa8e20b34be071c71f8f040505130545458d42426e0b8b9c234341b2f57542502020a058584080101001048220021420290100208d2808411a6006b995423d41b6567a83526455028092326c01a464a009220000304310006086003a050a002006124402a210016022300488022c0e2cc4290e21403460ac84f05a02e9c1320e8b400c00000000000004000000000000400010002000200000000000000100000005d0402004300000c0c0800000000000000020000000006902000004812004048001800240003808270010c026c80000000042e40221a3388400a003c7e60838a8c08718634510000040000000000390288052318010040004200003c10660800e092018083180000cff7e3bfdf8cfee8dfbf98040e201039808b9021cc020710081cc045c8106edfb79aac76edf5e4a980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401fff8fe0000000000010077dea000000000020ee000004000003ffe00dc2000000000000000100000d54362000000000000000040281800000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a4_4 : RangeCert 4 46189 46189 :=
  ⟨(joinPieces t4_4.piece (joinPieces t4_5.piece (joinPieces t4_6.piece t4_7.piece))), 4,
   0x10f00134004c59dd900001ff0000768004800201ff6eea880caf3c0b019a4c0011b9704300000000000f8000c4807278a9a0280820179a20000b54570002181111048f33d048c0e3cf697911bbd0631bca83d3a32778059cc00831002a040020a4004b82050087ff2d290c1063d5ffda86ac71e0800080000244a05cc9f8bfeafa1ffec4e001d303e59ba1a81f9677c034042000000008400497004c2e0000000000000000000000000000000000000000000000000000040000362083b7ffc015f9dfff02a02cf5bf602011120003c88108000353c71a9020d3f8bd80030aace600072b4e30a4e9c90cd1bfff5b5494fffe400510380880010088081050a0784f00363ce438b81ff3deb7bc7dfccf871de145bc7eec0008ffe1a90c801c01c71c000211ce646223980000000110020418380028285123a0400604106100002200487041fe05fc00000000000000000000000000002000002001a00008a0015565e8980400088000001949e8220010000021000000003291ffcffe003006003007db3ef00000000000000000000000000000000000000000000000000000001f75202400000000000000f5c08400800000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m4 : Margin 4 :=
  ⟨3,
   0xfc00412f400008000008000040100000000424000090040fdef7ffddb77bf6ff3f8d802e19dc4090c202ce044e1840c020000120901ba206264200d1100800ac09c2104898406a41344121209824030671211836ae2c109a081780042009026a0801104a24e9004024c243100094a28236210200808cd602728e02088803104808a289e188c052afbb57a3e7f7d0affffdf947cfb7ff7fdefbd6fbeadef7ff1afbf3c20bbb3d3dcfdfe77dd7ede6e47fc3fc5bffffff5fe85dfebbecf7bfff7d9d37f76f7bfdfdf9c0b7f167c3f7fffff3b6df6575fced1147b43b0708531a527df62bfdab81f6d7482024aa742306edeee12390b6c2ba932d8b5ecea67db5b5f2f23f86716c548bf5bfdf854721cd3f7ff5e26ee587ac5bf241c5e5c4e013990037e86080daeff947e0de975b7eed61b9e809e1b4cffbfdf62a7493f7311d9430dc411075f7deff760a1513a3cb0a43797f3edffff22b78fa6bdd83580204b63f3abbd81efa40b41d24968812010ebfe5d71ff560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000400008100000900000000040021000200480114200040104221384802221458000000000320cf71f907debfd81e5dfffe2f3e8b1ff233f6ffdd7bf9161db79bd8e65fbb3144fff62787bf67e64bc1fd81a94ddafe71a27a497f3a8bf5c907980849fe7c28442216d4a237ae9403ff3f19504200002a019b5d9190193e02013091889400100001000a324002f912401a006631a022708a89500402a00000019100640080006ab6883c80306714262a150032019132a06a85008c100804028000300000a90000000e4514900429232201dabb4d4292154c88954c88c8815401aa25f2244191803a0668819a22a5400000441400008801c1b1a71b15cd90480804021d0a7789160970a3fa85f7250e3fac321104d000088004000185a135942498b220a12703e0a9b909a9abcbc55a62394104109238b863980048166e7d967490ca7018d85041890102e1173e8292929b848c62c405043826288b2ac32161b6656a62bc92a8263004101021801000e120282101020100020a10000000008200001801e000092840882408c010140808100593159018234b4400d20ea25609322c87c0d210214b53e53248003047a8001174cee004907010940dc218d5f1396fe8116eb8004ecbe5ca92d1a7043c2c0e1fb4a41adcd788ceb6b721e69171bfdf772b2d2d7e83e2f263390938302a04006b49415512b02a8700a400112ca7952690884006f8001a080da4b299e00521410ba027d10436500244a00091c6ad8c99122882c4da1229135166e20d083c4105215164834e4e2c50199c5cc13810020456f023a444000ce2269f83c38f016aaa1e0011a69bb657009eb00f00a7b97e3becc6da30396e01ea2000000040110091e00000a9000108888000000010880201000000000040021408820208000141044010380014445101a2055128020800006500440428610018000a50018404200f0080000100411002005a22080030500b204c08008104d82100940c5e2120400203824440140530a7b8282cacbcac614006004e62a142534204170104180032c081221a15806800456fbac25258028140060155208000003c0140503877847080040002218c00004a02101090410120c102310935818ec72a88118341e0c40c07078854607dad560840001f000024401003100620002f6bc721280403bef340006a0f3deffffffffffffeffffff7fffffffffffbff7fffffbffffffffffffffffffffe23efffef167af7ef3ff7fff7ffffff5bffffffffefbfff7fdfffff7fdffffffffffeffffff5ffffafb9bffffbffffe1fdbfffffcf98000000000408000e8b9242557065fde11588000b9e9a42567be5ada4217474ed850a5a53de7be7fabf8e4a5667fdbdb80001228089402023000002020101800418010800804000220230000a35008820400408c441a00732484154000c10460110c80004198240d802200905101026019046d26d98edd31925f45cfa07ffeadffffbbbbe7fe048fff9fffd4bf8cbbf1fa1741cf0e5d28358f40600681b49008d6b800aaca31f8bc32082767889830c0276f5c1f20e54a1103ab1688182b23f91108301e493cd06018c0260106e11680149042ffc812457b28e0e25b784097157c0951c600e4c100ef610c439bff9d926da7a434e30244b94c0194da85b7919a57d63051282fac58f839167bc304a1e7e1b760b32c287c07154caf4c1d20df50e666068b7b81cbea8e921d9a29d8fc23387affb93af1451f5fae5e2723eb0120007c608282008800000481080012210451852100800000044038084242200c18481ac50040400d40042883800008189c08401309820004608400900040440013800a01a0c0040803000c0000003000050110a20010140000443008000002000a000160001800150802028100c120082000411800049006120000088020008008a000c00100084050c0008c00210a2003450200008100600008080109540d20490a02e6027260bd2a2095284d6b9ab788c8b8029000ca05a40a86026403822540298ccc83334436e21544a892c946b94400e5c27407360756001214c83c08524328d0a0164f851311089407704052528098044dc4b5f008204c130e0ca2ca41508101e0b71cceb219a5140f9a8249cc042a070ec67c0420500c7d2a80160d126980957272a4a805902aa2aeb9ca56f6b740de14340c707800060077058ca70f801fd3a9670008be86d30533d18808c905860d51ffb84e13d83321e281501c3f60c1b2e0452e004a8c07c5db5b2f56633bdd0e478796fe6377a27f72ba7ff4477166ec304d70fb0bfa149e660b036f2e20c0182c0aa89c0b8cf93ffc234a6c0bf7e18e14623c067f5380ec199d7e46cc71693bf7359ad64bb980917de8e1a9f58792f3669439c31799203b86c52112a82fdb883e0101c1ced443e681b4c506515648c0010022c0a30ac56844a0063103340672002603c73444c101e8c4102c7053700110067050b2a3840008fb1568e9615321a902100a40cbf0d1aa80695d0ea984821410019c043107a00400847505c28c4b02002583320111fa0054b52a41ade504088e1414063a04040dc021021c6e16ed9b46b455ce019010737a0131408dc2062769a18a440018821080c40e4b4001064440a0318010a7840c4c418079738a87a98a47a8c445b101b62bd2a3ab204a17f228a6553a080f800f0c5e70aee21e488e21c284bd8bbe4009278122870381804401794222dbe10a57890eb81d082258c81288f90e11b1c0316800810c923512df40200df79f81328a2c0f74016622da701f8e1306d27f688aaf5c827410956c08a6a2e02198afa8003c42fe11c3400000105408288c2a83297ad04d8f68001121cdf820183135440c1050010d8009e22200ae1160082200b8008082a1c00d2015004000ea0082800a0801c023144104000ab40104080041a02f1300004809520414018028005100021040550402849202a0651205854e001100a48a08609425a20038004681780a42130043f05080400010800618c603003322218c04980483e02404a821353a083860a2810c241008a942920061180c8000349409280c15a0002d8312e801900dc5206d10400828200200000801e01c031160401a11cda8410110a04437802000249994145001820025c00c001140c009800402004c02004195d74411000ac2400081142044ca4081a0700e208db80840a806a03856146810449a008d2f0260800864547009006b428c4282c7769901810f884100c0cc08024801f3004086144154322409800190108c48024a0408000a804044444c02110008d515b4c4c000c720820478aa01000014000011100300898000b49900803fcc80c10eadf307062109210040b0932026831740a005b2ef87804e84037109000084401535f4020000084055061900442846022203352e056258212a00502281b010115c0e978060c41c40c625a66b504a2f50201cc0626050f8ece640213a1469239b60410c900400042e8c4600841988584f9bff3a01da22d2620c6e8d8a2cf0104986cae24071a97c001a3d9523862a0007024308181137f982974c5cca0001142cfeb827008fd1de07cb280d0969852a0f4058dd0d20030005bb92489001bef10d14af58008021ffad040303ebf7cfee2e2c1a10aa024390805782bdc50bb541eaa90bb6dd4db16ddc46dcc7ba6a29d7d532d8668e0df9f4644d4c5e0a004d81c2049ed0978001611e39403bdd9dec4814300ebe50420a5851a0333cad000c464424025ade08005b90200dfdb9f608807a8016351642006cd8510443a374a9006d0007eb5e0308ba03a4b8f835d7fe61fbf5fffbefff03e003c0fffdff31dffe1a7efff0e02180783f7fff877ff74f3fffde000000000840005f005bbbdfe67d1fdff3e000000001ff605e573fe07fe69ffcd1f01f9ffe00000207c873ff800000479fe83f2f9ff0fc87b7fd80803fe070000000007fd9fc0003f9e0ffc39ffeff5fffb2f900003dac0000001ff6800ffde0fb07ffc03ff7bfff80fa0075f00001e83f97c0fc00000000e5fb760c81ff0fff80012ffffec1d000003800f4efcdc01600000027abfff81b800f601f800a3fdf81b0000003f8efa0001817dcd006b800001f0000000be00000cf00000019000038f8000006e000072063a77ff00a002e000000010400003c08000068000061418e11f000001e39032198fe16600e000ef000008780000e000103e4806433a800e1dcd000100fc07b003c102b4c800300fe5004b8c320000100f83f032861086c4470c9ed03f180000dc03e02c0049680f081f63bfdffbfec7fbebbba3fbfa7ff4bff774ffc977f666ffbfefffff99fee8e3ffaffed7eeffffffeaf3fffdfdff7d7fffebfdfffb3fe0bffedeec7eff75de3fefffffaff97fb86fb6fff3f8537fafbffbffef6ce7fffcffe7ff7fff7d7fc3ac79ffffffe5fff5ffff7bbfed4ef1fdcca630df17dbf979efeed1bffdf57ef73eefd9ce7794ff7efeffd3cc5febd7f19e3fff77fffdbe63f77ec6d1f82f43bf1fffb57fbffefec33ffff2bcdfe9e75f9b774699be67cdbe3ffff7f5affffff737f307db63d7ef7e63feeb1ff2e9fec25575b7cf94e7fa1fbdffc3e077bff4fbfdff7f7d7335bc3b36df3fa39dfd7dfff4f0abfd5f77bfe47f0efffd79c74791e2c37dffa6bbe9f71dffffffdeff8f7ffffff35bf6fffdfffee9f7273fffffb9f97fffefffe3f7fffb0307ff1dfdf9ffffffef7fffffff3efffeffffffffffffffdbf7fffefffffffeffbfffffff9fffffffdffffff7fefffffffffffffc40000004200e1000000194812000400022c11b18000008c0d0000200038100009f9f001c4040c00000021000000018200020000000000000048100002000000020080000000c000000040000010020000000000001880000008401c200000032902400080004582363000001181a0000400070200013f3e0038808180000004200000003040004000000000000009020000400000004010000000180000000800000200400000000000031081ffedca93c7f4039ffff16a017df0ffffe7ef77e9d3fffda3ffdd1effd5f45af14ff4fbebc7b9cfdf1fcbf580bfff82bc1dc8fb7810dffdf24fe3ff10fbf7fdd33a30bfaf4b27047fffdfe840d80fb7e017f3ef200000000019e1ff800fc7800f0000000000100fe3001c000000800000000000000f8c00f000001e1f000000000000000000000007980e0000c2000000000039f81f8c01f8079e01ed000000000000002003f8c00780001006017c3f1e02f83f8c007800000000000000000006e03c000001f003c600f00e300dc078000000000000000098000000000000000000000000000007e3c000017c1f8f0000000007000000000000000000000000000000000003c000f1801e0000000000000000000000000000000000000000000000f3018000000000000000000000000000000000000f0000002f80006000000001f0000cf8c580000000000000000000000000000000007f000101e300e00000001c600de67000000000000000000000000000000000b001bcc40001e2338000000000400000fd7e07ffc00007ffa07bc80000000000000001ff7e03f800003fc1e4000000000001000007f0f6001c0a00000000040001dce017c00000008f002000090000000000000000071c08000100000600000000000000000380000000000400000000000000008641c01000007000004600000000000000004010061000000041000000000000000000000060000000000008000000010000331b8f20c0000e820018000000000000c000260000630080000000000014200000000000000000000001786e07803cc0c00040000000003cc0000c00001618000000000001983000000000000000000000000020000000019e0fbc001f1e003c000000007f1801e000003c1f0000000000000000000000000000007c6003c0000f0f80000000001b80f0000386000000001c82004000060c8000000000000000000000000012a38007c001c1fc00000001fffc0000000181ffc00f8003fdf80000000ffffe001c7f0000000000000000000000000000002001c1fe003c001fcff000000007ffff000001f87ffe000ffc3ffff0000007ffe000000000000000000000000000000000000200f03fff000ff03fffc000803fff0000fffffe00ffffffc000fff03ffffffffffffffffffffffffff6ae3ffc1fff1f01ffffffff0001ffffffff3f001ff83ffe0103fffffff80000fff1c07fffffffffffffffffffffffffffffefff1f00ffe1fff01807fffffffc00007fffff03c000fff801e00007fffffc000ffffffffffffffffffffffffffffffffffffeff87e0007ff807e0001fffbfe0007fff800000ff8000001fff8007e0032ff0b1ffffff01fffffffffb4001fe0fff8000ffffffff8000ffffffff80000ffc1fff0001fffffffc00007ff8e000003f81ffe01fffffffffc3dffffff7ff80007bf0fff80003fffffffe00003fffff8000007ffc00f00003fffffe0007fff80f033fe1fff043fffffffffe07ffffff7fc000003ffc03f0000fffdff0003fffc000007fc000000fffc003fffe6807b700f0003f00f8003fc01fff00f80007c07e001f0000007c001ffffffff801f0000040f0007fff00003ffffff7efe03f001ff03e007c001e103c001bffbfffc20780000601f0007ff800001ff87fffffffc001ff800001fe07ff8043fffff85e601f0001de01f8007ff0fc003fc0bfffffffe001fe000007e00ff8001fffffffffc01ffc0007fff009fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc3e8100040f7fffbb2c8026e0902832283124080c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done4 : Clear 4 :=
  closeAll m4 (separate_join a4_0.clear a4_4.clear)

/-! ### Residue 5 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_0 : Ticket 5 0 11547 :=
  ⟨162,
   0x245800185520ca000082693c4518001086d334dd10003c8920000002000000000201413748829000c3485a1042101410145c85a100010000061a44f90faa920014ed193770db6545000e6607d549053a46be2f29008c9b2001ccc0039b809364c80baea482d514586e9fad08a26e8daeed1a00284d124000680248aa428101201e10080003ba6000071b400005af8145f96be3dec0a2045fddd2340b53,
   0x3807fe183d800606e001835fffdfec1000000000000000021181301fe0a1800a00098,
   0x2fde3a9220a2204094bab014d6f75d93f8fbbe80f312668844804841b00500200c403638f88fe045eefff6dd93e6f87bffbefbf00246fea2b9cff88fe4fe0000000100480c02d3601aaedffbe7fa2482774406260f3202b5a8104bbc23fd986405b281105b3f729bd4318020000c00220200a0f90800180120008050000c00c0a04ac000c8000280015143482010756049291256a78501a09a401e21040cc0543d348123f9e7dfd7e83ee8335ee7320e4eefcefeed5fff5d6df044457ff489beffe114c812172415020e5d5aa44997769540e9172aa80400f920006585d73e828fda3000a0887ac29318002979d8db3534d04cf10e0170ad04a032240680004400002898420440141000220003046880e4180820011780c03901041020c682805d063100200b8e1020230910108020004a0500140118008081ef1b082a260428da164a25f38800208001034b8c120c0eb44809e9a3eb27425c30f29ee47006d1be99f2e4cbbb06e81c80301b260062423f06e7ffb7a0c007410c300098143980c27cf02006900ce1ada03741d33fcb2804df8b6b777efc59da68000119fcc0c7de070d61ef65f7f4c6f13f499d05c0309e47bf39018085bfe5be5e1bba0c00fe0d00e000c0bdbc1c004007d69a500cae9a608d40003920004805dc30500060a171e38d0881bc26fe5ba1ec1697ffffd42c2315d7f7110094fd602c38c2ef20420f4680b04,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_1 : Ticket 5 11547 11547 :=
  ⟨113,
   0x4d010051300089e78818ca8b06014ce01fb40f8a720019dd8b4d560800400a5ef69800391980febdb8ca80801ccc072340006c71b74101ba28b06d700dd000e1245a03244050000000da2faa6100e3e020000391a80e6f0179cdd1b6d514586c806d00945d0087efc80e6e02e9ac3a08005bbba46d0109c6d2340613,
   0x7c7c017e0c1c7e00e000000100005000000229f200,
   0x40e1dee5c00208684984ceb8f88e63b89b499b8d87830af3bee39002045980a02000000200026000024010346072c9c9c02d81269250c9b9598276f453cf0f3cee3579c8fea04c12633fa87d4dcceb912cf7323211c4dfeeea1bb332f86780e04524032134406a021b10500114a410fa060026410012e60c0075042a500001809020806848ba90246dde8c3ec016d1611f11ad06be2a28150e00fffff7fff4ffeff817f9fefeffe7befbffc35afbfffff3777ff8efb7fffffffe7dec00f8138f5ed4200210000001518e018c3757e8ff358f23824313802200a421e4fffda67281803cabdf293ceb2af8074c8084001000000100a4641400021300b04008001800110000040c01108108008000102200080080c040101b01001960d0ea081fe08c68a80c7484059c12900fa634de81852623bd0ad60261fa8c88740475ab32009458fbb275feb727ffd9c5fde407f778ff56faf75bfe1e7e8a77beff1bfeffe0aa6c5b7ad6e2b6e89d7bdfd2cd863e9c7f4c4ba9624efde44880404d865a2ce84dbf4e6d7cfabb308b6cbd4884064a20158565066d0449b68223223772630765660c0db48266dbd5d9e1418ff6781a113fa2712d4944528d8358be017100de29cdc51c02180847c4600402a026020288401c6404c880820c20934000180000300910040a8ecc10404236150881da8784013b6b1009410810342840702d14000089448884004110840102ad08cc0902a88120044c30000a5c0c480838815f2501f4a2d00e0a288288881a140180c8200042a1720000dc0ab980a041409019f6210808002566eec80026608000743c2056a5f837ad545bf23027f99cbc138d93348d2fcb7a08503e504676c2b7324b87ee5bff209a706f3ff3f797625ffe9eedd20e277af18620254abbbc5fd4566b8bfff697147a0e3169c75ffedfde6e7bdebd97042a6c01a233c5cbbdd9b2f9f7b70e1bc871fb2c7d196887077ffef4fedb66e81921fd3ebc32f448f27d5de4b13eefee87efffbaa18f6bfa514324bf9f39fffb7ab76321c440f92be00a1b8f6dfebf6700b487124c0b3c95f88039c1a024c06875f48f1eda87f4fa60060860a020440b0083317571640000b1c282640109b113879ab2d21f85323574f0804008d9983c03e67c40fea88807ba0002f63a2804e01ea00acc125a805c610a040014ef6fcffe9f8ec183e38a07e1301965007c3083403610109b029cacff12ffd6818b00be838ce1e9eb246438be1e387dceb6b3eb118711e3da94382100c4163d3a1210ce9ae88ae,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_2 : Ticket 5 23094 11547 :=
  ⟨119,
   0x146c003a380e6ffae52000166798810038feba0534695000eec5a6ab040020071f300ddfa3000038f800e6b500d8e368084e7e8aa54819f636814fe448a2368040671809368aa6246818003004301ca03084f68ce160c3e8926604028801422465608001008a19551801c1554b553412699b0020e13b501,
   0x3bfff0110003fc4000015c034380441e00101f00d720000021440141,
   0x1de678000dd1c44805809400000010000801250840325046280aa009190002686d7ddf7bbeffff15afeb041ef641bb7ffde22b6f4a3ff0bf1066ecd130418081b8ae00c0208242020440652007e80784050c588f02212546e22cf801aa2cfd2af9edd306a9f1c0969b53cbe6c8ef3867a19101b87d803c405f7f7e56da6bffbefffffffffaf7fefff99bfdcfffff7bcfcfedfefdf8ffdf76ffef0150591d5000810c6190ef41bb8f08416836a0526ce5cc42a916640140800000100000000030800000804004080010610041000002018e10124445817300e00c909350ac3012812c13684001000402352044055660b1865147049ffeaeff3ff37f3fefd3dfed7e5c7df7bffaf7fff7ba9e9afecfa1cd274ea13d830d70e250af87a8dd5d6000621c2c0d4f3f1de6d478a81b281740c9010134418ed2fab8a6dcd83b0720923af510326e2ffb8a39210912dfe7d501802349a01952055091009884304440400105500a0344cb026b0002a20000328376d5200a83108502a000018b2a1094809028b081001004d8081b88002020a0da0433a38ae8078af6025010242140004853088022b84694a1430d011208af04580202ed004058008115d40359efc0cd257b7dc664adefc5a63c398a1c015eb57f8fdd6b017f09d3ecef7fdc7a75835b9771f9406ee00bd4977fdca8deac5f7ff6f5f8cb7596d6e024ff905ec2c623ce396b38e9a97f77b5cd9defc72652cab1808306008dc08d204cbf69bd0f13818990fa9fc75412e86d8f0a606dd88036b00c10314bdbc3eed50042386300d92950085abd4100c035be47ffffcf75a7fa54545213ec01d51c68a41db0d9314ff64de64fddc0473261b8d0644052017515bff6b1371a9f38e5024fd06278c911250e38790840588c0261cf000800848f1001259b1bbcfb8c8ef24248f4518c060eaf20a205870b02016e45f65abfe0cded20772416701f943082a7c7d1fc0a1839500d02ebe9bf6183e20a222797cec014051c6c274f84445f1c850100ac867860010008aaa4b402ed4a8ff6c0ce807387f5e0fde6bd5c8f8c81a7392430e465,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_3 : Ticket 5 34641 11548 :=
  ⟨70,
   0x6dbfe800062b81496878d2c6002f59c20124000000000013ef0018b607158a20000020144c15a300003c93ad6814b69c800601c7c0faa92b2912003b894d72788a208440527d17b1900a7607198841,
   0x7fe38063e00000001008000b53,
   0x41a033eeeaf09dcb85330ae1302008001001041100811484300755416d058ce090802621a7f3457fa6f667eeeb95f4ef4ddb15e201de220e95092469842e8375f8a4eaa3a202a11c004886021102002804045301880c0a308526204085604004228c4042453498848469101127fdfffffffffffffbfbfffbfffff9ddbfdfdffff00e894f8f2000200410061d0070ffbcdf51dda9aa42e841d7111263c04ca5878b6f307d5acce884050092014048800022a002085a800010200211020048050400000402000040d25211400004040210c8864a644e6445746c9241a1a6d0024483a4cc8d3727e9b0890590883100a08d96d8690e61048bede77dee6e25242af4d37c908279a5f8fba7ebdab3f607bbffffdfdf7f8ff6f7931d351c6fbefc87fb061c066f44137e89262b5a0a493ab033a4dc519effd3b6a35848c21067d4a1a3c795684984c2425cd4727b1217991d4fc518b4425397b8791abfec3fdf5bb5a9f6f4688632507112d589e2ab28126160098e1cd908990e28981174b01099644520941806084846b31ba66e804214021024330008d940432bc1440a829a28212502901f213542e2973041a8109400205002a42c4d12088000207c203c24690501318630209186807b82414060d000809541004002bbc268b92003f3bbe4f3784520c05b8c88192bf6751c4cffc54714c4189bd80420617019c8bbdca28c5883bdb3d363bbb21c0d631971b3605bcf75c7bfc526bf74da0bf3c15d4020b4466feb0230e2d89dfd915d08cdad6a346e884f624db88bd430a665929201f4ef0eaf09b48104ff9ff32a9fe82e8ff9d592b9f4ebf0ff5d04a4dffcffbfaf23ddfe7ae7e96bcf494d99fc02056f7c88640e3154effb5b7474bdd37c002106a4980ffd4137d7ef3bffde61bccf0194803a783436449f3deff685fee0bbc708bb0086c4eaf396f80a1518dbfb58012de10f800fdbffa3dff7ef857ee818f442ee4fef23f6ddd0289f1c6fd903bfa243dac0409042c5153388aefc834770509eb658adf919bf3ff70334f1ef88c010a962130ef558a127334c4043d1380ff0851b039765b3c4b3000503b5,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_4 : Ticket 5 46189 11547 :=
  ⟨90,
   0x53d8092e0224081853d965a0400e66039b837269ac1aa681d902c9f4501cdc05230018b600148c0dea80000ca040000000000000000048800081d52d400853162d365450a904608aa699ad000f3e426ca6665a9647811f64000006d3,
   0x3ffffffffc00000000003f00000000081b0efffffe1fa007bffffe7f0200b03100,
   0xc771c11e84085081fe36a90b2e140aa0d2970711b40000a08000044408810004096702cb975403502630bfdac9fdb4d63ffc10a88bdef11a6af95859d6606105771d5129a4a656880b00a01e01464d865000021401020240204820000493e55d70d05702015f0a1a2ca1a2813a000041ff7f9fffffdf5bfbdeefefff7ffbfebebfeffffffc016a65a42fb432010000401486597f48df29ae180c071c560cca27f805bef603640103ae19130f0c00000001002086010120a02380004040c000002020200400140894004003cc5e4244b1cc922606600102100183980539a2102c1b0f7ff77ffff43f927bfe6fff9157f6c9d5ffaf379f864d7205afc2aa6a2a34fddc230ac47426092a0c6508b3328a5224170c4032e43c94483b08b62c4a50c8e994023d5e2615daddda5607d54011558432c0410b26073578c4990243c2409611000ec4bd161042d23000a048b0005b2202358484228c0361490a49db4e8012500a1060421110011251088f8a44581200200d3040501a00044058502c8eb0fc99b27d601eeebdd36457e4103faea7d9ff0ee0fdff8fd8f95efb5d68875e7b5d56a99705ddbd9ba7de388f3bfb60584ed8ad64def46039a1be64534a8b1e0f04a0efd8c16e54a0084b3e478b860197b0fa339fdc0460001d390faabaa288a1cf4c84e04563bbe1fffe1e970347401251b0dd01fcae7a111d0c4ec180dcec33b0f7c3f5013d470341ae723804be0667bd76efe411626404051869200e0a40d001e928733bb0d8e4142de33c80c0b41094152483abd0dbc6c7dfc104a973006902864880010181000014c4224076ea33cf18cb5b5114ccdafa7ef2117b00180eb6a123ec221d60051e2900b5e2219f685c4c3ee0b0432841cde00023f4e00077ddc9ee627e,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_5 : Ticket 5 57736 11547 :=
  ⟨23,
   0x590b66ce500ca0d318d20ac5b0002498da060005a7067cc0edf015fc06ab,
   0x1fb81601f8825f4c,
   0x48b76f905a875083c401000010009000cf102c0a2091809401fabbe7df7cfe458ffa48c90210579935337705a763f972604801081c2801e5d1d2bc2084648c902004cb080394c16041803be2aa4da700102fcf2f3a885908db16ea011197d5be8ffcfbbbdf3dff5c7fbe3d5fadabef23effcfeffb6ef7eb5fff40e5e36000c0d1e7fc1f184308bc6c33a4000408820020200000a0c008942090620003c003205c5030300400187c8190815b550018eff73ff875dded7e73f6f2ec7dff56b77ff5feb6a8ef525284cf0610600103b4990fd8364929050280300b22db05d3f020021e1604281ad240c00114940a31acc0a205091a841b12162828804064208030b8f4420ea94e00f8bc88d24840019c659280021314028802120021cb00088a08d1070907520018c8d4d690c0054c4c2a08138008004f9fff6f92ddfd7c11ccff8bcffc3acb5cebfffddfed5afeeeff1817fff1a7a4bfe7e9fdafbfddf76cfb607ec97abaf4c0a001b6e017606ff21d8a4874af5e7eeeec7fbe59d47f8811d5f7d2f5ed797f33f9980aa601e05f6700833e8ae7c001730083a4305600e804853e330249d4ae92c8a250c358fbf5f82449cfb398043a044eb01be650fb4080402034504a31a11fb7dfd8f32cf731202a1d88fb4816c011038ef6721c86202011fe1bd4ae1882987a1f8771807e59680a9352d1a088be289241ad0ff866a154357c9fc0b859c57f1b90204e318f7009dbb0bcfe8791c4080a5848e1010e62c202d7032810eb54af471c14d5a83ff57e32657f86ec52418eb23a904e40,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_6 : Ticket 5 69283 11547 :=
  ⟨27,
   0xa20000020bb4c000017c6076f804d0386c4d40185ec73a0023541041fc265f,
   0x3fefc001601,
   0x13c2fd3e27009800104cf27a511f25050c44c143a100e00021403020410d8a14284d1690055f1c780120597f53c9990020196e1a2d58d42288080284080dc5dca10340086920d701004a03141c81c03150200408ebf3a400459bbfffbeffbffffdffdff9effddbdffffff80080320000ffffffc01042ae5d2129ae22c2ba2880006862202800400000080000040004002000400024088db3122a820020a08a6c02d80856e86940090043fd551b7bddff7ff7dff7efffe1a8ad940776c3fffca41d2188c592ab62c4f51268c5fa0143050d017003227027f500ba452906cb2a65c30c2189c08404302f06405897e92010fc89271341b318a002e873dc40da508018198c1050841c90c8831d307899c1181412c9c7511838328b1107c2014200401900192828c406000860005340b6440cdc01108c021f3fe7c7cfefcaf37fe3c3600e09e18cc3c9b7095c59f5edf49879bd1d5f7b1f7efb5f6f5052ff62d68b0b866758ee3fe5fce7a0573df497865bfe3c3f39f0d3cf1f4fc6db40ecfccc45c91e654f7d2ffefec32b5897cde834100fae45e37fe077f50272df63d0de3611f5c6b81ffc911cf7ac70ff30cff3ff776bc1a06eeb7b43a5174589dbaffca4fcb5ff64aae0d3e1b7fff5742e9ae1aa10a01ebf7f8f512ce20a153a4cef188e1074dd5fddff63337e3278a17e2c23814470a22c29840004d7c837882af6211878427101f0974c07802fa46e48961a4889ed5fff1c04,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t5_7 : Ticket 5 80830 11548 :=
  ⟨38,
   0x2c3eaeaa326308a8a03b58c204458146605a1aca00008107adc00a0b8181e4037ccdd000000000411610079bc1897,
   0x3e36462000000,
   0x1cf1980408a667ce4009ac78a306c8800040d020302133a47b9a950c5361c6e02d5d463e3a22b0baa080843ec258604284502814c8049fb0804f2514063080b6524813aa50bab2013e247992800760c16ffffceffffffffffefff7feffff3effe06e71a20600000050f063175585fefc040002d0307f14d368009531314ac366c40680ad80000200351088000180a40d001800088190300020400c20080404c000800000862a0800000000810082000041c407003e184467f1714079052007a02b820008050000e5a0a0a852a464710ca5c298259a43e271456641ffdf73ffe9f7b773f4f025e66f9804f979e9bfb6765fef678febecf58bf371dceb6dffbfceafa8f1c14f3fc7ede16e98a817a2461e179e4098009b62992f64729f0e1b34c0016b2aa59380422000e50aa97b4460785c73998182398808cb88a352346c20f000100481069300f44b4c437782ba0100018e71e3e05caa80d2e902b435a40184008807040341040043600201000010589070e675e81c040813ec81600000800080e9080862c2404aa04a155e3bb40060585e400e4a0e8000c800c40080120401bd040209040c7ba7d0103f643f860f66880e40089802010002884a07088856800143f880ec04502c808112c22110461e109400484e13e57776051048043468a20384221fe5b474d820760c522c7ca91292f214038ca6678e6700800e842a9bc754cc07c7bff23f47430000246e40614220d4666f0917fca5c9fb1d351620af5dc3c83780f1d1320e4370371c17c2030c29af19dee3facf5ffa4703fc4d8e9086fe7b5ba13f85b5f5c7df8981a0c2004709635396180a5dbff4ba86c69fb7717078327d03167f4403ff7fe0121c730d01f8e483200042439c45e87d81c4308008490402051da6eed3e21a623cc405d6c0219a7ffc18e29052176fdee81e7ae1089ffeeb4affe8420204834960f9add789cb84173f21cb7c098b877b0143c222c54bfe7f270019906d383f93b5ef8c8049c6ffc90effe22b187ff3e73e6efffde03c9e25fe3901ad5bdfdfe7379f2acf3c69f88011e1e3dce2ffe000360805b6f0174fdcfd96ff104737dff5b78505f120f3c81fad60d6dfcc1e2e1437cfe7ff97afe69817472fd3fdc49a16eea4f2a16c2bf2bdf9f2,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a5_0 : RangeCert 5 0 46189 :=
  ⟨(joinPieces t5_0.piece (joinPieces t5_1.piece (joinPieces t5_2.piece t5_3.piece))), 4,
   0xe6d8a007ec000007fbf8000000405d0008040228167fc0527eb03fd7f3877fff0dc2020009010aaa8ca0f577793fe926240a26407406000ad859141a000008c60691d02b7feea6c1cd3d8a75b705e3743724061084210938000269acc69e8b1e7eebc79ef27c2d433a682e18b4892606ce052000000000000000000000000000000000000000000000000000000000000000000bbd0400420301080000020001d108a86a27a1714703c0020009440dbe53404a0204000000005ffafd3ff2cdf9f9afdfffffffe50a802000b000002400080008080840c05000bcf8008000710022002cc40c00127880b000dffebffe6feff120de0dfe01ec0100824020820380000044080007000000080122810f5047f7236721010088008400000188a00c4082e003cae3fe75ef23ff8186f7b8cfe43901f4400661f02016336130229581b122aa4d982932f883104c74dc825993308218744000614280260b0004004012100800840280210082009d001c280084000840800140012082e8066010008901111fe010a317225003032450a50eec0383030051e9b20055e2100d019012c1922071ad633084a49402a62989bce208800bb88278393a36eaa2381b6dd8bc56fe4e3f70f225d25ff2e2cb94a29eb04ed4baeb3127d76ef541f3f0ff0e4c4b7a46ea022078d04c081aaa989826640f062fb2e3c81c087582e0a8b18518ad0d3e80200258c391d7391008d00ec20316ba25aec62e07418b5e814a2e0b2c8387c51bf6a3f80a079bec1c2bae317029914f0c05811ef0d0f3ecd649b4cb1480d437080d91020004040c142900614118000003006008c200802500004411c050a20240298820104100a00280210100007460000110d1440a21f028201010c00121128200080240281909081080047e0000504e103889986a29030a0072900286b30180a2a19040d7eb08e2cfe4102a1c0d965904280008088f32bd81066ba3b02c1f2b94001541190a212029c04213e8b3f059c8003044c87be8f9ff948072a318c551c042409c432760001b8230c9a075c953c85c7d77d7e3d3eff3ffebeffde08c0ff8603eff01b1820c000077a83cc00c0c065c3c0fac3f2c1c05a81de21e0ae7dfeffbffff5eff0d77e4de3c21edf835547c6153f7feb3ffeffb8e3f3ff8ffffbdc2e09c5f17ff83f151bf9effbffbbbcbff81bffe3c437709e8e18b97cb725f0fc002c60287cc2f6a87ffeb0fc02ea1f83c1cc5afbe9ed77f7ba7c011efd7f3c8ff84c45abbf873bbb0fc67c7e3fddf3e889881408003e084001f8531202280000000000000080100200000000001390ca34000000000000000410100000000000000000004041a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000008060800000000000000000000000000000000000000000000000000000080008004000001000fc000003e39f38004000001d01f0000000012c0073ef000000e2c0000130003d3f0000003805f00000006ac001fb7758056f5e17f0382dffc04408000bffffde0ce01def8fffed0590810017fff1407bffe83a782800037ff40c80077e3ff910e9a0088a5ea90a0e803c7d28317b805bff400312f23076210740122da6f0037e80308958417c545820537fc800b732b7881e0cc6d165fe0babdaf7aec85405922769c7f4477018cf387310a21cb0d2fd2a70fecbabf8f6fa85e03a859dd4c8dc38ecf334b898c933931661b00080800e87800b8200fd7a8ee05c4840967ec4301b9cc89dac148401a8db80801ebce57fffefea77e573f7a5bff7fe5ee32ca7bbff081fffdbfffffbfef7fffeffffafe19b5ffeff8de1bfb4ceffff65b2faab6bffb40f98224401ba00000016a5a8a22889221f0104923e200e38e3f1204020062311f1d4ebc381c0832190b375bb74d66a468340000012500020b4a0021cb854420a26c01a44140282ff9227f0266109e16401009100461f40000c740007026908827909010391410220a1459800040221140090008141489400008796a193ff90700fc361f800df0101fc68f8038104100000020100000180000020210000020008008800000a8041806000020020000020009000003280000010094016002000000204000062800e801000041000260211904000000022d500d94504098420000ffc3be8c20e030005f4231020000000000445500b082808010408080000df800e8900400c018000470216ddd6fffb6dade9222900049252092229000492521bf6691bfdfe5220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff1700000000000000001f8ec000000000000044c00000e00003fe082c000000000000000000003d8280000000000000000040400000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a5_4 : RangeCert 5 46189 46189 :=
  ⟨(joinPieces t5_4.piece (joinPieces t5_5.piece (joinPieces t5_6.piece t5_7.piece))), 4,
   0xff8000018020ffa9310091a8a369a0e02041740001cf7047200000000003e00a078c01140f56be80a022604cbb1210108fe42525b404012092034190501349403252f1fe0f9809689d462e063341ac0c0008000413cb8402490335400aa205f6846dbf00000004020ebffe3fe4ec1e5802e246abfd85ad05000028010c06180000000000000000000000000000000000000000cba00001d5ffffc00023dbfffff001057bc000000e0014000000f02012000000073a421ccd8ff8cbe680000f873763000001f8e2af6f99b83cba49fffff9ddecc8efffff1ec10c1004100493e287ef7fc7ffdff7ecfff9fbfffdffec7ffe7f7f6199998505500500000000000063000000ff006d24db00ff24ff4000014646a08481151528a0a1106060000009010203cc01900c120c901240900cb012c010483080c40188210088aa00220000240000c5a0111ac6123598420000000000010000200d00030010efe57c028002800000013d3f8be0050002800000004f0ffe70318007180000000000000000000000000000000000000380020000000000180000070000000000000006,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m5 : Margin 5 :=
  ⟨3,
   0x27e002c1404000000008000c200000000006210005010004008128200043cef7ef57ff73dcf3f6befffdf01840431038011c4004805004142160d01204c4c95bc0e2b9807a0104405a1001c17719208c005420084680e608cc000d470282060e6a90202022890880e8d99170418105115870520a8000d00820621232002b3c70400023c2194066408400200644c032220521200aa118410b305bc31f13ffec39b53ffb7175dbfce6f6be1fdcf6dd365cc7efcfebe5ffe7cad9bf7c3ef58e9ffc8eaf967fe90ba3bc199f8f7fbf9ebdc77d571b27fe4ff53edfff30f71a9a7efdebff77f2ce7d7d76eb5a7dd4b6beeff3bd8c5dd99901728ff9fceac27ff73d97c97b9c400e416447bfcfe91f5bc60c7b192d9b1eddbfddedd7dfe359746b70dfc66bfc4aeb7e94a7d25fcf7b93fdb7c6b2eb5cc3045c42e2a21dde2e29de42bf46a5c9b5ad44ed3001fdbd94f9ecdffc199daf217f6df6ef7f3e90002ebe7edfb9df41f8a67723fc400f3fa76f95fc26f60e3fc26439400068fd3c974d04fc579e929fd6d54335cf8800e04dfc8975c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8000000002001080020080000804008000c0020200004202022458080a10200000000000019b2f7e741befcf632f07f9fc7f3919fb0ef9ffefefe18de7e7ecd137b62972ffff48cf9bff90ce8c1dffb22991dfcf741a5c2d7eb92fcc0b884825f3844a4a36e948dd7af5201ff99b262b08000014a8a6a5e7c0402780c118192a5044000280322480076460066044e22a024629500a8210188000000640064000006de401e40644c540ca85008c02632a04a01040080510a040000000052200002808524644014c884801a6a1954c88f912203c8910401aa206688abc8c01a0019a2138a84e2a545000008510080000140836869563922aec939018007000385f28835d4bec124f36901a5000100000ef56f8550cb08158eb6b8b79dfaed0c66080308017119015086991d0172c6555735bd81f1eeed0265932ee3600800410024060ad5e05f53e1130c700200588004028000000800a00201020000408141600084101020c0204221000000404100024929fa848217201054d207dae105e04d25085e35c0b77510522380a80610883c920932112081d21eebbaa7fc0ffe9802bb87bb7b175de5079975ae46db98abcac26b6e37ad39bc5b3ef7ffaefffd0ba711071bc0c634880498b5395021873c2e8d2e458132068a5511c203f9e00c288ff2ab11a73c58d122511402021640608100c4f40300b8219841ca0393725440040650020421412dd084800078f0601c003689082f4420014322588226da0540b3e09c0130a0f505c4e45c8042702893a9d12d34bb60370000100001000581000884000002040000008294000a0000202140008820480088008002000805004408cc480c8021a0000104029022004c0be10502806cc15d40a900082902037200000003041001a184800f4000020502121201dd00060060e080580d27fd8126a71f688040c80511010194640c801ec00010222a840300ce0997288084c4ea59681d1029a54206930400102b84100b8344798b40000221029282825201860050e021400be8e0882d2514b5c2108000d8800cbb68098400c2001022011401008012030440c6b5c2496225012c4402076b3fffffffef7ffefeffffbbffffff7fffffffffff7effb6dfffffffffbfff4fffeffb1ffdfcdef7fbfffffbffffffffffdfffbfff7fb7fefffffffffffffffdff7df6fdff7fff7fbfdff6bb6efeff2f70000000023affff0104c2033fa9e7f707766233e269bb0210104002000010000202402201001000000000000000900830bf30542798346a33809a2c194c4f6713104881810c31afa3d67ccf977af3b57fbffbf5dd9c9e3e3bfbfddfd73ef57742b442328cd43ca88a807224887303c706860859858e08060052aa05008841e08805304088b5f80c1ef250f53307d1800aaf17501632a826655690ddbd5916468c97994063940d35bfa9177ccfbffafd367fa9fefff6d01f7fdcffffee6306ec73e1ff8f36e8ff12e33fff8cbf37f6e29ec3cffb675d9f7816008402010001a10b00800d0480848000010029004042005018020200022a020022206145844c40cd00a3060400080494402200000301002000000623000800802401000000000004828014040000040600278419000000010040000005400040000588003801202502100012000340004110800020400000080c0800600000000080400090000a02d882308c210100209080000000010000000046006200800224824308180f1802f0406a69929a9a13040c8b23282ad0253804b280017a2cc12f015e91235d03170a8f11e7d0d268c328030f49143070e108d1a8c4c202cc001a81398028c3044056558a8c150a804ae09338da29034f19f604677a8f52dc889e50e501c045f49094ee125017d68a104101c033848a606804642be68b9b2e014a229e94809b04092f85ef5e164989920ae4464ad470ed612d446830842106afdabf5d15deb702eafde15cb3cc40af877bd076c68b694151007b7bff103f7f23400fde8c62a7c4d54066828fb88643e2f475cdb71ebdf0f7bb323119fd899ff6b33b33ec43dffe460bfbbc87872e7e3a6093b905f7c38230687ff6600fec2581de7af0b2fd1d10bbd90e037f4303afa937d9fff7effcf8af96ddafc0f3261fb582bbbb4bd9953d46ee018ab7907bb342ddddce593c01f4f285f2408b7cff4afc4dd4e0a8e6b803439802f5452f05643b9c538c58dec0a3980663201401f1f81400a85b430fe9baa145583d601409195be72b2a5b8d20d84528c656d210e60060931de56a380233001e98a83423889d404b940c2c3e55d7028002de0876a78809ebc54583eae1cfbb202430ac19329989a142592afbf6c374238202439a50e1610d75215aa21d079415040efa83432d3792d1c2904e1fc0022b000495a6b8121fe9205547a330ba1fb8907be56c1cc7c27f82b776c9c50790113fffe2fb85c2ee03f7815e61c75a4f05c320c505c9528c0b3ce7661ecb2a79a1e97bec61cbfb11d2d9f31077f048ac55dd404b0900b2c1561bb50fb40020e20f21055d0fb4714021c60f279ccb22059c04274fe4bb2ccb62f2467eefe211ecf0e42f2bf1582cbca02071776204164e2b3c60f0812fbdb3ab42052811a0946af0504744500dc2a4041000c5a1001080060454a15840800010c80804a71634802080d1d283024420a0880012c0021a8080a8000205e54000908400022950450020000030400200105020202c0086800f542008165c804a5a02091008029c646414300241688a0e28382990801178e00430012a900e8290012054a040101002003607140101510020000429809d016f29404a410421010204312a836581972170000420482008000d259841b11199292c1a00a3d0081a0004b0000800402a042290e09005482e34a00004207910012142011196c8029702a40193e019000a400001b750820001001222a400dcdceed3000000a031000044001511b0000082c6e1ca3f6882c5305250373b012500042310128ce20a2003e8a301080c59104dd410d860c000488284190c44204744018021824c02210830c02d638ac05d30082040001402b64250010000516000101824800424ba51589000202cb20001a12d24030107210409800020220881b5a78002874bc415000132b3e10f8460002105010691505f80140050065060b7cb031200006000f1a01813104040f074000e018001a1c760b0c2380005fd016001d605441952a1e005968087b5727783fa7cdbe03b1c45717b21b7ffba6a1d718798b2dce1c9b71324687b4d4993ab410c4425efb5c59400b4247e8eb3a009ea5dcf8303e9e8d9d01387fa0627db1637b668f70f8408ca9d9b403cad4fbd23003988f008640205d3adfe0e705300005c0f69280000e7e8cc7baef36000b119da948479b2c00d80cc50403fbe97000428507fd983d6d00049e002dbfe282188303dffa9d8f047ed04104130040f0020bbfc04fe7b3f8897989c38f7ee7f35850eae0bd568849dfdfc4231d874054ff5cf3a70bf00f488020e11de73e04013a0be001a3bfb7e09f8e06e02457b3eaacfdfc343c414195401090de08280bbfc8d8840018130003ffafd43c67becb988c100041de841008d4e60904001dc218faff01701c1007e3dc0cbde7fbbdfbd778ffe77ff80d00fb0ffffefbff3cffe19fdf7fe1000841f107ffdffffc7bfeee7db7fd9f80000000070002681ee7fffd67acfef7fec00000001ff781df36ffd3ff3efff8f811ffbf00000403ff1cffe00000277ff1ee73fb23ff5cffea0700d63f800000001fe67f00007b787fe3fff9dfdbfccfe00000ffa00000003fff800ffdc3d0703f783c65bfce06c01f9c0001bf47d8e03fe0000063febf00f06c0ffc000ba4fe401d40000b0006f5fc3601e0000007ff3fee049802d81f8003fbb0350000007cbae004101feb800fe00000f80000003ff00000cc000001f000038e080000e00001cf0af45fea07c00b80100001c80000012000004e000070f0103180000ea401311d73ce01f00078000000e80000600001f000742b9e007e3b250002007f806ff00050029f2c40e03df98230f93aad40004000bf81f8800a001117e85c027f3e47f18018003402703c003fda01e355d9f2bdf7fefb9ebfef3dbdff7d7edffbd1fffe78fffeffe2fdffff7dd77fe7a719fd2ffff422d6fd7ff5fd1bf99b7ffffff454ffc7ff5fdfffffeff73f7f7393e5ffd7b67cff2fcfbfefbffbffef7713f79fad4e778fbff7dfff7cdffffbffdfefffffbf2ffdfff0231feffffffafffdf51ffb7dbf4e8ffc6fbe39bf7cbf1fb77ff9ff27d8606fd7aaaff79f19e72c7eeff1bbfff4f879413dcfff7ffebffcbfbdfadbbadec8f33f97fe967f5fffc57ef7dd2fa7f7ffd10ba3ff4ff3ffb5fdbf9d5f7ed73fffe0fffb9eff375bfeeff9a9fff9e1cf3c3fd27eae8777ca73ff83c99d7bbbffd5cfd61dfdeffe1c1e7ffe53eada7ffddd7ca0c49fa6e3ffc39fb83ad7fe0ff5fd3f3f77ff1cfe3bfffdf3fe4444de2fb7ce3ff1e6fffffffff7fabfffffffeffffffffff5cf7fffffdddfffffff7fbfffbffff9f9bf77e776ffbffffffefffffffffffffffffffefffffffffffffdfffffefffffffffbffd7ffffffffe3dffdffffffffc00000000201500000000400000000028c200000088800000020100010000181902206224010000000400000000000000000004000000000000080000040000000010002000000000708008000000010000000008054000000010000000000a30800000222000000080400040000606408818890040000001000000000000000000000000000000000200000100000000040008000000001c200200000000460b1f7eef597f866bfffffb52a750fffefbeab11fbffff8fdbd7a07bff77e9effa5fe55b7ee7bcbfae8515f3831da85fe57d6effff4a7f8f7f8bc7feb4a97f7ecfdfdeeffdfe880cf087db2037ffbc0000000000005f1fff00003f8c0070000000000000003e3001000000000000000000000000003c600f0000006e03c0000000000000000000007980300000130000000021e7e03cf003c00cf0ffc000000000000000003e3001e00000080be3f8c01fc03e3001e0000000000000000007980e0000007801c606e002c0f301c00000000000000001180000000000000000000000000000fe3000002f87f1800000000780000000000000000000000000000000dc0000e301b80000000000000000000000000000000000000000003c4100000000000000000000000000000000000030000002f8000600000001fc00030f1838000000000000000000000000000000001f000000e600c0000005800de620000000000000000000000000000000f000bc4600001c45b0000000000000000001d6fc7ff9000003fef6007f000000000000000000007eef81fe0000007f00f60000000000000000007fc1c00000f0a00000000000000c8be0011e004000001c7020000100000000000000000e70000300000000380000000000000000000000138000040000000000000000000031c000700000000004010003080000000000000004030002080000000060000000000000000000000000010000000000008000000000000019e40074080000006000026000000000000602018c000002840000000000000300000000000400000000001b73cc060007980000030000000007800002c000001b00c0000000000000028c00000000000000000000000000000000000002f81f1e0003f8c007800000000003e3001e0000001e3e00000000000000000000000000000003c6007800001b80f0000000000f301c000030800000001d00030000e180000000000000000000000000003038007e00181f800000003fdf80000000f07f800f0007f3fc0000000fffffc00f7f800000000000000000000000000000000387be001f0007e1fe00000000ffffc000001e07ffe001fe07fff8000007ffe00000000000000000000000000000000000000781fff003f00ffffc000001fffc000ffeffc00ffffff8000ffe03fffffffffffffffffffffffffff9f8fff03ffcfc0ffffffff8040fffffffe1f00ffe1fff01807ffffffe000007fe100fffffffffffffffffffffffffffffffff8f083ffc1fff03c03fffffffe00007fffffc3f0003ffc03f0000ffffff0003ffffffffffffffffffffffffffffffffffffff0fc001ff81fe00007fffffc0007ffe002007fe000000fffe003f80247f91c3ffffff00ffffffffff0000fe07ff8001ffffffff0001fffffffc0001efc3ffe0000fffffffc00000ffc20000007e0ffc03ffdfffffc19ffffffffff000067f83ffe00007fffffffc0000ffffff8000007ff807e0001fffffe0007fff80c043fc0fff801fffffffffe07fffffffe000003ff03fc0000ffffff8000fffc00000ffc000001fffc007fffb700dff807c000fe03f000f801fffe03f0003f03e007c0000103c001fffffffc20780000601f0007fff00003fffffd7fff03e007f87840f0003cc03e000fff5ffff300f80000f00fc001ff800001fe07ffffffff000ff000003f00ffc000ffffde677807e0003fc03f000ff03f003f00ffffffff801f8000001f007ff0001ffffffffe007fe0003fef800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe080fdfc851c30062028800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done5 : Clear 5 :=
  closeAll m5 (separate_join a5_0.clear a5_4.clear)

/-! ### Residue 6 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_0 : Ticket 6 0 11547 :=
  ⟨181,
   0x224056800816202a900000044134653000020d26898a800000019a4311c9e9b20264750000038505222a0314084f4ed4148faa2a02168400000000007c515016a830329408bd011ed1501930280a7e001c6d00000a56a26400e25a8abca403f20399800c5f20006bbd046d7c5e1535bd7522042b8228000058028892020440234752016d126401000469126c81f5454dd7d5314000fabeafaa62c0149fed021bc070723640000808b5bb207240a17,
   0x1c07f8f82800c03f80406dfff4fa060000000000000000810406004b784000300000060e,
   0x41fa1568a295702c0105062b244b7e531c31b3ce30140548c00174000880060004ec466886ffffffc7fcbb7ed45a02247fa03675f21be93d809e03004010080000114a49d429a2412b81374a8e70fffddfe94ebcad418438873fb52b08f9cc96bf550404babeb04daaa013ab82ef3741fb8c3cf6e2dbda6882a8d9abacbd9356f5a3c87a104681a004000a42b50008400309400201080002548000164000240800410402148502590052928103800009d49940522829d23c11cb8943b315a35610c0902ba8bd0a337100008a573b010201000000078b3e3000896cf481ec58bc1773dd751a77e41ce813eb5e7479507d2ebefc9db63ef34ffffbadc36d03558bea38e1ccf1fb7b08940150a82cc9404104e0024300814334c7112f7814cd9d4b6187b64df7a8413ed000988808302c579ddb2040784d1413281e311e8cc0370953ff4d58405242ab3c4bf8a61872ca906d07760402480ad01281cc714ab8072400004007d000402018008144a85014010640800140090012200402200400d0021100004810c4006df00404203c4000240e00e08241025d009a0002604010000008000018811a064200310ec23e406c005dc81405612205b5b34020401064002c140068316200c1a209620f102749223b71dd6245cf2042404811068df4cd39ffb56ef4d801304025800120408500408fa8ff7574519d1900d5a408da1aa43750e9efb1037fe356f30fc533de772df4b82b838b1c6098cf5c596ffabe56d5e53988a00cfc38608a601fff8fff7fff7d03bf5b01dcedb1a82679fff5c889d0f73a77fbdefe11ff48033fb2621006789edc9000217102844042abc3e52029de12242402f979a6830218704c6173b4cae95ffffc8d59f7fffe524d8317fdc82bb5e0121bf5863441006c8d9aec20f0c4,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_1 : Ticket 6 11547 11547 :=
  ⟨118,
   0x807862d010fc0f899b5158c0ca7f5300d1495a5d1800cb40801ba23b62d00087e020580dd780100001c2d4a8740c4f7d404cf1b5f5534dd1b4913640001c228944001eb1ea420c348d124065b21684000400001eca341001cde039983455454905800221a52025fbf26c8da03638a2cb546903ba036380886288da448115374041b,
   0x7fff3be000ffffe0003307ff80033100c0a40020000e4201694fc4,
   0x254830403651326fab2eda3298775ba3e7472d20300092510000800438080000181081027ee6192ccdb5a1a0655852418106685dedfffd46f6be78bd3f7fe8e8711d4cebaf695ad0db982ad53f26421a3d9255b0d3e226d66ce65d6812220211004b818282c0008908826e4029a0c2466146351e281c202203a100818d068089868989122d5e18b102420106f5c500151ffffffffcff7bfff952bfefdfbd5f0bf3fdfa7fffb3ffe3cfeffdfff63bfad7ac080fd14dae9fd920000000001c5000046412600300359eaefbf5be3afb85a86e194c51687801f43fc3faf00266c6ed74ef726f100e6ca0a9277ca724fedd6030da8200001010400248824404000020441020004721d0040820500002040040000464000481001604a0400001004004040052000000000002108a0a40023c2edda83a816cf295d298455682b1c766114598405285af0c450705040a48bfc110b40d12e182276860dae6ad4804341063c9259bd60787fe7fafa2be27561a75fa8127bf81f4cfb9aeafbf97bfd85fc97b333bbdbfd9fefb653b687fbf2ffdfcd5bfd8db2fb8fbefeffdbede67ddc041bc6fb846b479c02880e4c0885c97c6f5e08cd9548db18ac7cf0d54269d07680a7e403b5a7313aacbd7ad01848ba31a7047919795fbba9dc8c5422fad98383c516626001030635332ea7fa3e693029d924a46340779280924765a4528205eaccac6243893060d88625cd5f6dd6d674e920033400c404c00000d232694005158434a418840124800a060000640c1a0c2046026000a200100cc98330d000a1b000a04c98007405107100800073901c00104201a54108900504001810014010d106319e50440c846640bc1a496401931609184128050010233c50033c0018c2010020082300043a0328031ea624001010004a4022a4c16206060a0789910e2202091685040d2900da9b4507401f1c42fa32521af213cd35861aa5c01988fb424528ca0b846201a6a7f7ff4861aaccc98483a6a61659c701140c18332c8032e79e709020427e23c535f5bb22b55a81ae77f95db3dd406828834b27d7edaab3b22a9e90bc0ab9e49b7e2f5e17db34e348773a9d3c400023ebedf7f9371cd7ff77dff1d303de34fb27d3d8c5ba10855cd7ff7fcf6e8a276ede2c94179b823210793ffefafbedf7dfdff0cffff8a5dd76d97d27775d59cfe5ff786010a76e3b00b823fe7fe99fff1ffe3718283fd59d141f0ffd61f61d141c622d08f961cdb989629f9e9b7f83f5f71441336e682838a4871a68ca906732f97ea809005c02a1400980000098faf8e6dbf7f871f2980617ec098339eca6f03f20e20b3020012303017c1b4707a3b53312601f2510077f5ff6fe9ff91f7c99f9e59b763c7424058a6848fe54438ce44181401bf6f8ef6283110a0010eb11d3375619ec43f1f7830eb845968b7ec18052b05000528ca71525a09,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_2 : Ticket 6 23094 11547 :=
  ⟨132,
   0x7db98800f6c5a07b798003918100697a4a054b81d901ba211cb16800f6b0100001c8d42a95206b580e6e024b81d1e36814fe448a23691a801c1c05430141d6d1b4716380e0104000180400001110211240d084a0080e4490426843093a4089a000aa02647d600001080c12d23689112b57172542059a2481400000833501320dd,
   0x1e07fe0703c00ff87e00000336fc7818d5850291bf400000000001a0004a00,
   0x864af501d64ae07a5d0002010004c00008220402005592191093527f72588a98337fefaffe6ffd957e2cffd083ebd37fe8a3f76f91404a8c99a9f209bc03bd2a386cd4405726e20600c711d884140b1339002800f404da84681700206c8b8112d8840fb334016148b8b8f5d063e6924ddb3c89e162e13c041c1719000ffffef33bec2fefd7dca6fffef6feff3ff6fff9feffbda6fffdfbdfb77ddfdfeefdbff03107838b00040304886a9300f079dbe0f9ec015e03d01fecc30e68d5b032ce50b563174a01e5011c0044c00000000110004412000400010400000080000913010080400100352590066040802ae120422086927133030d1a11281713a1021424c0c90af1e03f00821a32792d002b1ffa8f7fdcfffdbff7f47a7d77ddedba37dbdb777fff87efb1eff5c67f3475d8fd9f46c416bacadabb3b5bae94e6808286d07143c968aebb5de1b0b40d9f43329a103a0900a1e460dee80c79a2012a977a7a6455622a0b92269b9ebab033c27f662190441b2d3a4114468024d9005c440aa3006004200028220c1964004001228620004c80da4046408c1c06bc11191070430081a09101d09200020ec220530400b0020cb02942401ec31668310c5ca96b78c021938996c1a6f160581400c094106d080088c019b70203345e040201d2538fd9a065d92c7b7d8fcb53eeacc24dcdfd9e4238ee7b79db29f6f97a7f3de5bfbd1d403c33626619b59332f60c71205e54322e62ef982ac7a42bf67f33bc2b2cac02fd4bd81adf072f07afffbd0c3cd3744a1a01068000801204aaa2846400040c44000280fe9ff3fb6aeef4ec5bdde479dfa0617df7d75802447b1eb2defe1fee79b1120a2b00765918c3e80a22c6746ab636fbd8a1fae6498e04258281b837ab250439f056950b2002344c10469896f66af29b6fcb37d667ff86ffe80cf1fffc710128f65c450357996a48093c638b04c220084864f9d03253bf06760818d2098040fd184bb900607c2aac56667c0747857254ad8784b865133e99731521642cf1d2034160184012005631a1370e091041c4a058e8865a5d0280080800061128089760ede101f7f3901eb8aa780ca5fcc0f9fe5aae39ce5b034f70c8505142,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_3 : Ticket 6 34641 11548 :=
  ⟨61,
   0x76f000ce6d0cba846475a180e2b144000008ee00a660541e4a58835be0000fd0107c085b6b4047301c8c000399c0801c7c04af22400601ca00e236982eeb422200e5fa083fd0317c0737,
   0x1eff9c234c0180181104000b9,
   0x3e4d55d1f17c400004018d322cc6f159f2b810bb0526c482206b58e9894325d8396b44383610a8064008c082004102045200024218494889ab2188412100718801111368888c3b499ddfe3fd40b245f61fe4ac0708d40036c30ff1064503c90a2002c2039a1826e41792120204001880000138952101806058047aa0040a204820e01a000650000a083381d080081f240002a829d18701a98e018000e15fffdffffffffffffffaeff9ffbffef7efffffefebeedeeefffff00401ecc294f59fb99ed221012200054481240619886088d77fcee3df619a89990001fb860049d52e380f4abc69f718bfd8a4825e4ea65485a98b864b149d41490812498ed843c0078010402000082c0a000620a8421400004000901051220110010000204000340000970200c84000014800c0f4406014109208ab9b0422242607194a8930c58173a10a86d71c438e055eb4972d01750066ab7aa144bb809c67455242340e705f8afe5f644bbe2ae4dd7ede3ac117ab5687b56b4fe739e9efdbf7f4d71d7bf797f7b7fff9356924b1323d7df4d32f8cffe8bfacc1ff44859e5cb20223c921d11088f87060ab84d443abedcbac64217fa87db729fcee8c08fb490008c44e69678c2aeca090564211135d3cecfb261e0dbdc006f2a614a2ea5041f89b57c3eeacf43f3a3fd3971e0aaabd584f41281a0241b2a8a92095301329085ef401fb088488841f0805ae020ad1100019809430409b520032750c24504000100004024407b2d0111425620440408048b0832260014c1111019d09a37500954bf7603d5110d6301800000004544e661781ab0e4138821c2a7e7528006d60ec8443b090105450064400001112140c98821111012204510cd20d5d468cb08041b3bd50875000c96e29356960582018d4aee88371f3087b713099c41016ba17e625ed2c3015e55f7b022e40687cab1fe104cc3da934e185b068584a7eb64f44714fa1501014f824076ffaa9e09f92acfc45214b1f23e1b1b848416d8a865989109840657e1b30c05ce2622cb6d78061ff9f30996c6287d7f2e40b3ffddfff7602f5c7befefb530e01b83e7ffef1da87b6b7fe83fe92ff1137f77bdd9476c0590f66b083cfce51c0b0b2ffeedd0433bdd6040297ee74797ff3f5b7fdff8dde799effdbf84b70939e8260edff9db18e0feffaff661847f3ce013fe06dbc36f2e1daef0bd6c545f29905006e261fbff76d993fb73ffc5b7adafbe4a3dbb9ddfcfbde1d5e908284c61e6ef5781c721c628abcb30180ead2e09ef52b882413beeb3e8170faa71f9b9fd4bc2bad0e0cff6641a8080fa991407db8f95c25c1eeea9d80b85612f545f480b2ecc834ba42f9e787a0709b,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_4 : Ticket 6 46189 11547 :=
  ⟨105,
   0x723b0157e07b1800449ca43a62d45406570204c05eb5341457387b1029a220550aa2afaa2a0267814fe0291800bd321400283a800534690200000a28000c0000000000000000008d00000830ba070ea5280005253d3c4f1246436a4226b2aa1140aeb65402280a2f2439a004006b3,
   0x7efffffffffffb0000000000000e040000000000070fb3efffffffdff0bfea3fffffeff0000040000,
   0x8309ec169a6e04bd0de0001860c81a21ec5116d714a6b6016182a102127414905f94c0200006202050001052000035c10035808c9e488551026005f7ff71f7727768280e11290deae6a69210bb6004109063ebdeb32481100b0020840341424848814439487460c212604404801000010006eda0b43702ba24909a692b3a2041d00808840001ffdf8ffafbffff7fdbebf9fff7b6f59fdffff1ffffffffc000152bc0c57621c5c65bbcc0000c01010020112a2c34131dd643bd1422c330ea2dbc80894521d90f60c02070090cb80e2a01a9001870507090204160a391efe678057019824000000001000008c80080004201a908004011200000144040000042001ab200f0100490120a015800042260270097263106d9846564078440f884000620c081c28640a12008820208d428da83a9ffffffef7fbfffffffeff3afad67d40cefffd0c680dc73dc3635b1d6b7011fc0cfbe75fdc359c76fbdce4bc384718cba90a2ed8c611079ebb4508031108b1cad0c205cc84da0635dd3ded8951f149be3660961e05116cc48e19ee002193cf914281d403b0429180705802214107f2063c6304240b01000830c0412720c22ed000001697e87f1282808c1b9400e90900a44939fa500020842064a00e8f608094a4f2506100080402c2022a00040080020040802820090906400002205a01008440a90c00c24034042172002daeb192df33f35387f9b2d7fff02af0eaee6a9cb7c9fb1d8b5d36d370a72fa44633a0c91c348287d81a169d19be566ed618a7800e613e8272c0060405e8040827aa3fcbc19b400280e9e790290bf6910b0430b0282808940038a9f83fbd71c7ea6e6722219084f7a2260b81e251b60577c3e2fff3dffbde37a7f23a443d0f51fca646eac046510f0402fefe0ec20086c258ed8f1a3f6b2a278ac4d60e5729246ace76a045961d4801803fbf9fda77b620204a5d88e002203ea0a72ee7adfca9fe040546128d4e04c01008000000318a220602da51b2476f8036fbe412dfe19bfd3bd8104ffde0222df1ead44878d2a3be60ed05ce90410de77fafd80fa69d7ec02277f810807ffeea203dfcad04413fe61ff7,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_5 : Ticket 6 57736 11547 :=
  ⟨24,
   0x38ac03485cf6056983dae039b8092e36b80ee7142e808fe0541a9dd8240fa701f7c0f07,
   0x79c3200a7878072,
   0x2285e062f42800000000c0019a80808062133320a823316105057ff93fffaf9dc7d8f5fc22ae31eaffb0c30076cd33ec86d74a48274a0410034b080082a5440109902c038487108aa0ce5184820140794ab82bfa93441065ac7b53a399a47e032332c8c06278e47ebff65f8e4fffc9efffff7bf6fdde9dbf7f9f3ff7967fbff5ffb7f7b3089100203c08e67df1d2965145f27fd552640a9bcfc000400008080520082100010000404100414488000200f01020020001673e002e11373844550219881c30240ba626100fe49d724092920bf5cf65ff19752dbffddf7f7fbbf76ff97abf7e0db9fb72b7f7b6fdf2cfe909998f1bde5341937f3dc8c50c91041b931588fd6e05a9a4e22a9da9e062c1058c0e5c32555908a50fd49f20088183b861a235054e71fd220089202e0463091616025706402166500b548032203210c4086382023311c00063000e48340112f5019110128090f92014581321a10180c0a990ce0cec000a00cb45ea004c40e00405b40853ce22602869c9c04250120cc4570bec84b8664b19a7bc20ac705a76969eeef105faffaa75e73e946f78be67fa36bbd525fcb6fe98adcdbd481b38e53db9bc068023d899fd701a65d688737e71d1eaca344feff7ee3d7849eef0dc6ea10d68b4e8cb34579d7fe2ff2f0aa800cc3441721881d1012ede601917b920cdf4bf0300c8471c1eb0457c8a1701e7b3a442f77ff4ec111555fb6121880169900fbc460e09301008b2e305440076fbdfccdecef8767fe84bb3f0a6882f9bfbe76b30340031fafe4fb805200e1f121e40640e63300631028523f196e0b0fcb71a89eca6fe3bdd6b52b9bfdef7f4811fbe261007eff5e27f281c6c386bd71f7037861f4ad38859bfdbe344c2e8fc0a000203af3fbe758de2ee7bfa23fa567f4d905c4,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_6 : Ticket 6 69283 11547 :=
  ⟨19,
   0x3b7c00005dbe006b2c1b3f6400040eaa0814d06b8c1aab,
   0x19ac0021,
   0x43e798386e04604a0103607070bea08aad0110e98dace00403685820880040000000041d8020c220080003134300994eeeffe80010ce647bb3a017f10000c661f1aa428ca53000060504123ee184048ca12040c980402ee0c040121228045e7813c323008d4d027068e0b800920038851bfffdfffffeffbf7fdfa7ff97ffffeceff7efeffc48c4b853800110080804020180412ffb9b2fdf7cfcc0800fd6103580b520020245a16aa78000a65bde10800533480200ae000850080000580000000000800003100000020001000001800006182f34c2540a23e0a0840660140482bc042040ba024006282201cc2a21987cff1e77f559bb98bfeedfbffd7b77b8776aac404370f87dbfc3d95c9bd4e7e5418da7d918f8808af1a87fe028cf60f9900a0806050306500533d286f00c13ca2b2e05b6f066fd08f3a2eac516ca0021040942c396170263601bc9d048031880081f1885458000000480f7001234f3000101d0d1540788c4803133400c0110254010070ea354d98245a2888020540868c2078e32100000811c2510502105724b000230020060a4608246a00788a0c31880392276606deffebe1341077e40bc518d8da1053a5b209ff829c2d93357fb1165dd9de1effc7fce0277518281f1e626d802afce71fee8ea0ef863f0fbd7d01da2a09d3e169c06706571ff43ec215c2b851c1179181d7b303a8df2f27fc49f88442f2276980c104205347fe1fed58f1fddd34fef7fed7917fb0bed1cfcbdee68eff1de1e7bf1e81faf7bffdf578e0ffff14e7c4327e21db257ff9c85f9bb068baf4005419e31fbf7fd1abb6b9a1bec8427b2a7d9dbefb017919ec3638d8d9c5b46fc77bfb863a93e7ca05e882575048b0c8e2006312fb302e0823937ff1c43c7d5c18c3f08726d0343bff689804bfc184002d69048be11ff3ff017,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t6_7 : Ticket 6 80830 11548 :=
  ⟨34,
   0x161c581210c024790203ff80f3e053581686b280898401d074544d080bc0edb0000010aae8008d5043533,
   0xf9d042805000,
   0x60a86e277652389edaec0649201d82301a01cf68ef4ceb453316a8190b8e813201100d06407436d0954000302800000010002628148a99831520040428e650b20f9f602eea40f2a1f9e4224463e680f924002f2f7cb23505ad50320800c2000e802401202431d9000232c389100004ca00202a82a018220431dac108fc83491000161a020476dfdfbffffa1ffffffffffffffffffff7f7cffffffc1017f5935d0e87c0800000435001080200200805857a08090120031f77da63863ff6feddbcd00001c4461a1168a608078a4607bd4469268337510fc7a2425d8ec96f049445c844ea2bf7a4651a70d002011152115b44a98000000400100b08012000004220880b000000a400120144220004214800001800181a8c10402122000110000050188a6c040100200428000000500200910ab3a803f0600d058621578f40c44130093015a1020c030e1040c549805822280089758d2a50435001bc1d08f598253c059d060dcb8235141030c0017fffec5f87f3506df80adeafcf97636836e75d28407dcde2f53fdb1cfff9b4d7571e0c846290cfa0affe73f2f7ddf328157b6a791785cfd6e7f8cfbffffdfbe90b03e05044b00461964db0432a268b71b540050c85513206edb228a46028001b3868923c43590a8000038502a35165763d3e03ed3522c875702ebcd4011900017000f0a0fb000001e043208549a9a1150147a403d6b841d170056d1e92454f089ba291114e0b08f0fbae644e8f5609c800205768ac92fc029582002612880000181008838050c2a0a00080028200a03200061008020069420f4a92fd780200c159820085542230802012541284240006820bc0880284003d521630002a221018008e409507a01bf10021000853c2745e0b80c381c11010ce898a0060301040e9009a01c000422c80328008584261a0813d78c02dd83f630c1000a84a1040585c8c810c23720225c85109cf2603000345200587a1a24a4150020388a787a19240080e814a2241456320bb29d00c375d029f52da9c41c10224200a4f80f42c878e7bde4ee40fded4000020106e2211e55850863e40fe94807ffd03f5771a76066c063cd07c1f526ed4cb80084fead4e2c16f8100b68a8387d989d3b994f4d02fec02c23c00399f72d12e2f3e4109d09ad5f9c2fac282c1cb8523ba0a12016056883a8fdbff80fde78c3d3ffdf7f37413ddc6c69fcfc4079de7f478a8a109d1b431f7d00a10815c10240febf7a6418bd5582526252f8ed53f5fbe2c240c701e48034ff8061b3c7c4feefbff6623091cee358af7ff7e5fbf4130d683a987fc97f4fc2403207cfc71f9a78cffd17121ac3b3a2024affdfc99601e45e00ca9ffff2077eeffe556cc3e0163601ff3f8dbe39b5e7c040b815c7ffff0298034afe093becffff27eb53f0267e3bb870156de2e3df018e5f14d34abdfbfc8a3dffffdfbfd7fff6078e71c3ff3e9f1e40b91cff7bdcbdbafbc0017c2384f2f87fa1fbff7ffb22fd447961f15cec37118fc687fcc1047e374189fe3cffd,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a6_0 : RangeCert 6 0 46189 :=
  ⟨(joinPieces t6_0.piece (joinPieces t6_1.piece (joinPieces t6_2.piece t6_3.piece))), 4,
   0xed700096e760a0020096800803f59f0000000ff1200100640040089048ffdaff31fe26efffc8cc22200000b000040480400004114a47e1dfffb7ff58fc5f3005120d1e4a2aab96c415564c4be0c090061b000800186008000a20415005b356ac2c52109bb451327ba832dcde80a0176ddcdcbffee295fa8934b3e77db2fe3c60887fa685483236e78f880000000000000000000000000000000000000000000000000000000000026e1008000401002008000004000f92317c01b16d4c7a5ec31fec25a2f643b0dfcbe27a70308880fc80388bfd7a0f59baa0ccd3c4ffe06f69f3722a80070081862119524800ff9e62284113948453f246579298b763fffdfafa52400a500d5c0c41db0040400a203c034f4cb13fc0027c1d3eaad924000004060406080008088916700d40022a01041004460d37ea57ffaa2fdf5ff77d3a27104577c707d980ac404098e0a36b039501482807f1ec0720530c9408020d730c405a60a51279026320a157f2c120d4c2783820ec28c100a440a01000940280949b1a30000010a20541020c12884503c44b78800c8b0021bc821212864100140c20014000000b628404805080004120016b04160a21b6a014c9b90f0e94e07e082066022a205f60712c120cc8053d4152c0a4be82144f8240308482bac0139000c26a0109934fa0ef374cff288108458d71cf4a7d1e57f397fbb98c38f2131ae2f66e0c035cede9483c728db0bfdc8b2cea40e20e055a8e00dd3011ea922aa14c12080014a8b12001488c4c0dcad269698d20007b0ae204c80dad1b76d220402008b8940c88a0a8010009001a9a20dd78516ec224310ae60881002000630168001c03d50091980120080300b00a2028825a64210040328d9b0c58e12088020091844208e004100450817bb04400080a102348708800200a80050039202210003484500455d0524480c3495c18200080011800015c008058803b4000c71040005840d1940c2020602908202041002020a084244024411a010008000006030101710441c005001200260006038217f76628610b6442062b4f1cb004800c0202c0401442000654080182ca2f0d0802b284c7d02624000340804c791004d87c76fc1c6284d082e4da0d40c85882d1eeeb2c4da0004414578e8c04e2074c200c2820454138aeabe29748b7406f7dd6b24621df7d3effec0597d0ca90ccdb6d60c8102eda9f5df4923b00f89db7bfe83ff773fc3b0c784183706ddfdfe7ffe1f3ff7ff9e7faee2ddfef25fe480f5fb6ef3ed7f6ff8f723ebbff80caff1ba9fe05d0b7fcff7f9f57e8c2fe303fc6f381fd4ddb1f7b9dffb042e2805746fb8660167fb8f4f19ef7b9bffdf49bec7bd3ff0971fe9ec92ff9fa598fb2f2afcffbb92e5fa9bfbece57dbbb5bf86ed8c996f1af25f6e9e614ddac3254444824a089ffd1d71c0000000000080000000a000000018859e000000000000004007080000000000000000000018009a0000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083800000000000000000000000000000000000000000000000000000400000000400008201000000c6000066f6a6000000000000046806f00000000006f0001801b9d87f00000000003e686e0000000dd00000771103f80000000000030c01ff000000024ff00013af80c6fbbee717fed0012300000366feffdf02fe200e3dffffff001bfc0080443000013effbf5802c203f7fff6007bf8200dc3800000667fbfc7807f00013bffff30001dfc000fe60080001d000da4011bffff932020106e0024de38400092451c83ef6910180dffd8200b44460e4b81003d8890875b2203806ffff32008231bc0980dd8800492c01c43d33e782499bfb48617cf7a7081f3f265adb187f4f705c60be7c977dd939237deefbe43cb077596e7fefab03ff8efec1d155bc9f1f20f9e6675d3e0fe6bf25b17e75ebffd8e85b0004078810f75fdf83cf21888cc40005fe0040c20ac000054000002b7ff7cffffff5fffef9ef7fffc1e77fffffcf6d62731f3dfd90d03ffffffffffffffffffffffffffffffffff7fff7ffff7f5ffff7fdfffefdf9fffb1f39bffffe6b17f1f3ebff730e81999980140140141080000020430a71cc1411614e00000fe93692b6924b6fe08010400104004c806ea006ea00dfdf4df974df979418c4800c48160567281472813ec5779c1779c19e552dc152dc13960c44a0444a0100e021250c40604401490a60501c186029220081c954c2014a008a02284850de82083280220a17c4002f9f68f64e0a4c8fdc2913d001111823f1227c022400a628e721040089821488d4680080224091191002022148121a5040008000168f800000402002d1e0000448554a06000814044001000040224088040080040002034248420080400800743de62b2681128088c02020060048114a8030088802c014090952b01811202460002008183000009005c400040001804138c000100601e000000000000c00b600800007880000e00000006180292d023058004001040000800d108980209006000011c5080178210086004c0000411b8c00a6e95981e002c00808003dc03e7de2241c002c8f9c778210043040860000001028c00a629596025800b00014010000b7003c39e0109003000038838c4297dffcbdfd04006841a0800d080ff9bc7f080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000001f0050000000000000000000000003e066800000000000000010000000403000000074002800000000000000000000000000058010800000000000000000000100000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a6_4 : RangeCert 6 46189 46189 :=
  ⟨(joinPieces t6_4.piece (joinPieces t6_5.piece (joinPieces t6_6.piece t6_7.piece))), 4,
   0x300fffff3a018c54e0020000204a4425e8421c042144200000420081fffbfe000001ff0000da002400b07fd775440733920000d800c00000000e000c941918528002002080b9a8833100170ce7cec100039b8f5a8af01280c112004124210108022080a788008024bad5904200864f5d3c3a5ef1a294afb597f5f97e002a08401ef703f38a8610940c04202002739050814381831d0050005131110204200602003020600000dc1b41b62892310661110a6200e9898a460000020e04a5549f11d3d4580021f001242229cf3febbfd7f5f5f7161eef97effd75cefdbb37ff997a7df479edbcf370070000040000080000880000000000000000000000000000000000000000000000000000000004400000633e5200008000027fca7fffffff000000227f30e7fffffff000021b7c000000028000278100000258000000001501000004318000000000070b803e6f9cc98bfffd83c5ddb010c0000000fea7c5dd988c0c00000007ff85678ff91e3e7d40f7d1ffa638fde3fffffff1abffa63a7ada3fffffff85f5e208007d8dbffffffffe7ffffffffffdffeaffffffbfbfffffffffffda5dfffffbfdfffe199998000000000280001f80a81f81f81f8000004b54844840000110000108030028070400a0722f00f8268470879180bc23a080200124004480f60000dc001b8000000031003b000d000000840000046d11c80010030a08000000000104bc80e4000c00c140100000000000824a4528500000000000000000000000000000000000000008000000000000000000010000000200000000000000000000008,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m6 : Margin 6 :=
  ⟨3,
   0x9e41e1e0010c00040010000003102000006000800000010c000c320342000420478101108200030181fbdf3bdf3df7f7ff7f4e6bfbfbb9fff7f3f9f8090200018242d0105280838011990040104209cf09a309c0d8e611ca31e878824af1dc8742488020064ea023245e6b4200800296604d2101200190f812186d8a9914ae000410006713c832c000c810801c2816214c11250051c60e721021d010060001950000084040606a426898409001825c05b05224ca40330b4eeb3ad2e2bf02608378f3b6badad5bac23bfca91cbd0fbbdf54c2d4e1d797ef57dd251a18342fece7fffc022a1fb5cff332ff78136318da411dde66663c95f7fbad7fb9df0a332f5f7effcffb47bddb5aa62d7b8a1379002301d5f75aedfe08782645eefe0e084954c2caa76fc9f17e8a9e6bf05bfcc0259ffcdf6bff8b2f4a7f5a057af4e6817aef9bd0bb037bfffdc6a6de155f2f0d04ef9e76aaafb01681be893beb8a75baef911d1d5e0027150e5dfff7c8bb57fe968f9604d6b749807c361855a9ba3fefda2ce1326831d1839c1517e7fdd53ffd3388385000cdc2702536e637e7f331827d6566e846bfe0b0269ebf85a368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b0000000000002000080000000001201000040110102c0801021040400000000000005a993f4d0ffefcc1c7fcfefe61df1bd3fdffe32fddbda272ff14b1c7f7ff422efe7ff63952da7eff4521ff77a042a377e63ec16012538a511d1f4bd43bf5a69010fffa63324bf8404000c551150b74980c119048490154284000006401210001f00089c12314a8003252a08404106100000164004800000bc9019804c6540940210008c4a01282040240610200000100042040008053221200322401000caa2f91220c8c018b2300606688a84e34a8c003303138a862540c4a8a01044044080404000040e4186b1b1d8ae4902d9c90480482409e1eb63e42010000020030068801800019f876ff7dffd27130fa1f7b628688218b44590856146984007920ef1c3f72ffb0db527f190014202580c3424015da188080200044c00012022a00002004001218440b0cc401b8001000600880800000422f1aa5da2c418086adc440025ce2b8b2c5f251255e02c6a96573b63805d85c473414d1030065dd7fea16186191c35ec227b7a7bc595bbcedab9ff9f91163963d9fc3ffb0b3dad67b08fcff658545901400c010c441c2a0101178d3c99d1728aae40310c379a3020300e80764108658c9420026200fcc38c19123e00645300a1eb12248b015013b12c708104439fb4130e9e00a00d0c24a007a3a664a000001643f004237fada3b80092acc3224a043a0ecdaac71be60ff9bce49810569400000100000c3000400c10400204c00038000880044414100050944021024831108060224001084303801210100040004000820804440244000000000b8198a840002000060205031ae2048410000018417e80798153c608644020024b28a7fd5565b22140c80084020006030224e020080208aa0004188d54a5000142294417873054dc2240704e040a043404320c1041000991dd402700840c83d0d0020182608bc034e531628100800f240104488002400d21041840020018021823411766828802000c011849fff7fffefffffcf9fbffffffffbfffffffffe6ffbff7ffffffffcff6ffebfff6f7fefdf7fdff9ffffffff3ffffffffbffeffffffdfffc7ffffffffffdfff3d7f8dfffcfcfef5a239fffe37d00f33c0b080001840000200010000400404080000c00000203040044c007e090c00c628af424064870e81c040f70c2c582b030b3ffb172fbffbfd7fbffff9bfcbe7effffe8fff7e6ff7daa8a778b6fadd27a50be6199f5462afc31308a86641835c9e109070c9c10cc3dbf2887439f3e243ceff4a4acdaef4ed5dd9cf4d0512d8c6e41c58edab9cd13c6ce75599be782f75f6e73fee7ef33435cc3dc5461e2fbcf9d0c49c30f96112e5be59ea7c15a6bae7f1abded4dc1f035efce76647795f001020801800080335100020021850000071001008020000c04200014e104014001926000245ea404a10a681400015822d0182800000000004100011002500400000060083003410a30585c00ac408140000004500c04000006200042001100528802c0000000004000064204010000003804e120a30020180400006100440400016882088000040300000419000010800130400485e00200400200040433800118282102101808010080012803141d830595515a1830950e378010aad80ac6800440011a3ad0b141a4b800aa8d6e2403655900001c4082d9abdd641035c00222a091804e500e60c862a641831d410086516bfb1acaa1ed748002a401045200e2aa50107e454a2530fefbf60557e1229c0198708286e23b0000606a002202089c11aa522d81540822206149b81c74a4a080980940003d862a24080c205a1a28761012e2b00202242aa0b40b5592153ab2fa008809c7f68e75200f3fdfac4fc7be0757cd0ffe3cf77d8beb575de0fc87ebfd813f9b203d403f0fe8185eb9d742d1428f738169df78e1f3fef7fff3ef5fb7b2fcab7aedf7e7e795ffe813ecf3c1b477964eff34dfffde6907fc7d57ec33d5477f42b96381e775fe04fffff17ce52d76262ffafff3f957bf5e1ff5936f13ffe7feefefffbe25f870dfbbfe3ebdfdbef1beaedbdfbfd3cf5043876729fa656ffe7ef57a5c2789ffa7d3c5bcff9fd9951064710058cecd008c1e003e0a0a1c31c5396c7ca2f34f1e286ae22d825c1381e90430a348878d85e216c23c31600a581d320d152aaf1f73a36c1c3dd1800091952a00dcce40071c6200b0e610f603ab34167f281b22f4801105029fca123d1c1239a67826c2618247ad25b1c3500a89738b1f3b9105a0bb48baf758f93877fd8c55c1b2e18468462521027942bb692cc6e836810849307e6c2fb01212073483291fb738802c34a2e883539110a838877a29b5641be008842cde2c402536761490c8d945c1ee2ec8adac094d37db2a4176d05fd01291a63c17e0a606438416a0a31410ce807d151d49e6f2561d64f0d6b68717c5e0dc0938a7582e6d484700214bf4f974954454f1ec1fcc1102ae4405e770e0056ca57a0b7c9c0f04544addb6c765149b923fcfbdfb4caf9b40cc74ef1a79a84a0e404af034ce94c306304817b8a63bc14a5f5fcd62761e034abb81d4fe92668584ec04c0202f50e8048000ce413c00800000809410868a5b000a90a136040006984200000320481100027c0000230102b000800b2058080d00010040018a090008810000012400020c1a000585726e210015c40280c04494111802081404e2310a34c1182404a000950ea614203031c05b9cf82404100746040002070002a4080550e614a320421802332543080091901614a215b2a15c00001200064a86801100080d23a702001c0022260ac0980493680f04035b0000042813848f481c0004049148604204689b0480c0a9000bd369c823000000208d0aa058e01000101520c08be4c0800000b1083a7990a2180780418000a8080200648d0024408322705d33b0502001b405c8f909a03c1e0002c122703284041802cb18a00004a402406b608421b12634a002b28ad400810602287c0c44109180ecb4282c20890111c080910472020c0008800000c9e010000100c802e0e8688940510181d420670822040e141800060f4190c4004a22108202a00310181007b22603012920400c20042cf73838001000085040996c3000380481bc1200e340e8201872802559440898002055be0380020423c308313ac00d010479c02000f70558040c88013b7020e576595e3c0318b60c5b1c50df37fb9709c54c1c77e559af4d019f6d2fc9b3c548286102c9fa45f80b884c10ebd7fff4329f0d1f9d37f97199901736ad908b1ce9d77f00953481a93ea640db529314addc06e562244404b5ee24e0080054caf8ba6f1c110f0da8020002cc640064bf290ceb8033001082b52006374957f3ac09711800003fea00800780837ca9927ecbde0c001003800dfab01400a80bbe7db1d597c5400801360407f80804742911730402c998b1edcf133775d0fd932d9da530f98f3cc3b1095a8b93a755f6d79392002ce60c020388e3b29f66ad888414048005e02fb57e0bfef00db001143ea27807d83ba41e3c2551e44803400200edffb46c0080341ca01cfa1eb45cb357fcefdc51347098a81560400a67b3864e1201442243a3fa80604c2161a766c0fdafff07dec7fedffefbff80e107fc1feff5fffc39fe1fffe7f810007307c0377ff7fefdfd9efbffdcfe000000048000e06f75efe5d9f7fbffee80000000db9e3ff3f97cff71efae0f8337fc0000000ffd3bffc0000cb7fd00ff8efbf1ffe77ffc1f007deb000000003f8cff80001b71ffd3666ff4feb3fe00082ffa00000003fee8007dfd478001fc3fce178007d70000fd09ffae81bb0000283af81f0303ff003fff3029c000dc003ff4ee6034000003ffd581560706800fffc14000001fe77b8010407bf00ffe00000f80000005b800076080000e00000eb99800003a00006fc73e55e182030900000770000002d000003ec000006d2019f000007c000ec3b9f3fc03c002e000000f000012000001f0003b8ecf0001f3d28010340810007400060350d39c310c0d0fe0e05c5cdd3380000100c7e80f680034044da9fccc0ebd7bff47fac6020001801bec07f808b7fdc2bfe5f0f5bebfbb47fbff7e95d7b9c7caff9f7ffff3f7ff79bffffffdf3ffff9de6dcbe69f7e33f6febfc9bf6ff8f7fbf0734b7f7ffb9d7ffcf7dfff9f7ffefff45f7d9d9dfff9ffdffefffece6dfffffbfbfff7e2fffffbff599dbdfffffff7fffcfefffbfdbfffbff7ffeffffdc1bcffffdffffffff5fff77f7b7d3f28fda7974f9fdcdd3ff7c479c7849effc9b1b1eaee89fde85d25fe7fdfbde762904aefcfcf7ffd79ffe7f7dbd97ffddc9ccf33ff97fdfaffffffa7fbcfbfbffed9fcffffccab3bf6b9ffbd7d5fcffef5badf97ffff47f3cff7fbffffdfd1e4ebad7b25fbeef55fabceb6ffd1cffedaf79dbd1fbff2e73f1fbdeff87c3fffcffdfad9ebffff92c6b477fdbff1dfde3feffe39fceef7797fffdfc73fa1ffffdd9f37087fa7fee983fccfdbffffffe3fff7fffb7efffffffffcfbfffffff377bffffffffffff6ffabfffef7ffdffffdffffffffff07f7fffffe9fffeffbff9fffffff7ffefeffffffffffffefffffcfcfffffbffbffff800000038001000090200000000060800000019108000000000001200a8000210004000040000000001f010000002c000200800c000000100020200000000000020000060600000800800010000000700020001204000000000c100000003221000000000000240150000420008000080000000003602000000180004000018000000200040400000000000040000040c00001001000027ffffdefff7ff3ffddfeffffd82ffe7ddffffffe357ff7bfb07f33f277be70fb7feffdfef7e7d32a7c94ffffefeff7e77ffded8ff87ffa1efbec8f7fffff8dff7ffffff8f8006af7b37b7f900000000000fe1fff000001f180100000000000000000f100000000000000000000000000007181f800003cc070000000000000000000078802000004e0000000007c78033c00c02f83fbc00000000000000000f1803c00000001bf807c600f801e30078000000000000000003cc018000003800b1e6003c0f300600000000000000000c60000000000000000000000003e300001bf807c600000000dc00000000000000000000000003cc00002c1e60000000000000000000000000000000001000e20100000000000000000000000000000000004000000ff800060000000003e00030e30600000000000000000000000000000000f000000b0018000000078004f1180000000000000000000000000000003c0011c44000003135000000000002200000069fe00ffbf00000007eef800ff0000000000000000000000ed9e01fc00000003fe01d000000000000000000000003f7007800000705000000000400001ec8f001c7010000000039c0000c000000000000000000007230007000000009c00002000000000000000cc000000000000000000000000001c3800040100000000203000082000000000000000000020800030000000000800000000000000000000000080000800000000000000000001e3a00180000000308018c000000000000000430028400000600000000000000000c000000000004000000008000fcc0f300000003c000001600000000000000c1000cc00000518000000000000000001a00000000080000000000000000100000000002f83f8c00000f8c0078000000000003c60078000003e0f00000000000000000000000000000038c037000007980e000000000000f3006000009800000000600058000cc080000000000000000000000002021603000f801c1e00000001fcff00000003f0f7c003e000fc3fc0000801fffff807effc000000000000000000000000000000000e19f0007e000f03fc00000003fffc000003c0fff801f887fffe000000fffe80000000000000000000000000000000000000703fff801f007ff7c000001fffc0007fc7ff003fffffe0003ff80ffffffffffffffffffffffffefef4fe7ff83ff1f0ffffffff01807ffffffe07841ffe0fff81e01ffffbff000003fc0801fffffffffffffffffffffffffffffffff8f307ffc0fff87e01fffffffe0001fffffe1f8003ff03bc0000ffffff8000bfffffffffffffffffffffffffffffffffffffc7e0003ff07fc0041ffffff0001fffc01c007fe000000fffe003f81003fc0383fffffe01ffffff7f780000fc1ff8007fbfffff80003fffffff00000cff07ffc0000ffffdff800001fe04000000787bf01efe7fffffe087fffffffffc00021fe07ffc0000ffffffff0000ffffff000001ff81de00007fffffc0005ffe008001fe07ff801fffffffff00ffffffffe000001ff83fe0000ffffff8000fffe000003ff0000007fff001fff77e017ffe03f000ff03e0078000ffff81f0007c3c20780000601f0007fffffff9807c00007807e001fffc0003ffffffbfffc3c207f0fcc03e0003bc03f0007fe1fffef00fc0001f807e001fe000007e01ffffffff003f1000003e00ffe0002fff73bcff00fc001ff01f801f803f801f007ffffffff003e0000107c00ffc0007fdffffffe007fe0003fef800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80005ffffc20cd80c8e231005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done6 : Clear 6 :=
  closeAll m6 (separate_join a6_0.clear a6_4.clear)

/-! ### Residue 7 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_0 : Ticket 7 0 11547 :=
  ⟨271,
   0x4480b10184061800578c60100001800300d000b807180233210008451044100b3e80080000000007931da6c98260000026a4840f200000288c28411228b0c441482374bd5050822451a1d28aa0a4000b1400001648d36748290028c806a20c0684513746d0173c4b70d41480336054150448a28a9baa481b9546d5374514000fa9ba36bba02c400c0004c90a20784d2156d1d4802347541badcaa36a80e6e6eccb968805df587316f5c60009e6e9b648b42ca0000a308c24804137380000081d403a9002aa2201241000800010a0127803640b28049f10a4480dd7c415a91afabe20534052bfa4086b000f7e0045fcd42980b1b,
   0x780bf702e0001b8023d53b1f8018000000200000000000800000100000040000004001aea10000000000000008c,
   0xcb024214d002caff4bb0bc21a8a37404c00c8c00122041019000931840620821ff507e00090f141be0904b840668000331028001140400008b3ca2800f634fffffcb3fbff96ff9ff780141505ff8a2fa757fb003ffc25f7800008808001000030801250005060ca8d1c843fb433c123a251bc1f3038f77beffffe7ede50bf1013e2016a14c04ea43743e26c906cda9d8f8b810d26a79bf283b06c0a80116c7eb9d3edc5a237a412d02dfef5fff695d05e50d878236aa0719a505f7f7d3ba22d80082202a0056882010c834208048180e0020028004204008991000002a600040401414c280112ea001202001d20a12608168988110315dc081202c41066924a8051c5523024440808bb004f410102c25a0000a061008b0a57f86dc6da0bf5a305305602a08048353ef5d5dab955d87bf7a2ff9e26b1efbfadf98b7036f07189943e7ecd79f80a40ca009c42c81026088820322008377d3682514a1c79cc3fe789adb3cf10380554052400610a01cfbbfc4804e87520c400001708b340284803c1ead40009810f80f6a0bde9c249305ac94c055c0d2d011ad987d5c021c408000300018d4430288003438010004c01000140240113001000000000204140018880403c08a42490802280550346a3802e008213005000001001c220008000200007400048464340443233c24b82e8056c07b6980104c201b1c811c027000000a5085080046408800500182028019b4401a63842d2284802302cf7b954d69639bef968a8807708009510128b415824e09d30f34fa7ffd40b9a20388014288000c19291740899699f7d0ee60076cb3f078e0541effa092e3a084e070d954e87be7b87f8ef4af68fd298a77852aa8913128027ffd5dbfeeddf63be99179fd600ea82a35dbdbf328a031ff09c7079f1bb05f908327ec0b003ecabf1540020ed040483d3b37ac4a68158fe0ad00e1b0a70367b9001441d030719b017f3c9d3fe12008e76f0cb0220c3df57421c0c4af27930b562aa3bc10ce16443289728b8a602d41bfa442,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_1 : Ticket 7 11547 11547 :=
  ⟨141,
   0x45108dd3d5393c41a29ea07240a2200d6f8994b9ba02226a80807e5dd0004003ea9aa0003640748a2510019aa0ae6b740484c9300a6692809760069a03e40a1703e2b0beaf0eaa0454dd5240f0a0581e48000d232a043ab32800000066202648538505487110108c1f499a0368a5e80b26025feb2801c1d000009364480b100242225b86812660621d80c5f1d489374041b,
   0x485a8607fede9fffc10000050004000014080300000004716c20,
   0xaa8571c000001061ea74b862b17c0ffc4cf180b6220fe26b802dd7f0fa556c028028260811028282816a301840a414011dc80263a8257521c22ac04000c6b0099fb1bf37eadbfcbbee7c81000076046e34e66d0a099e97ced009088ee6f281640b0a3702edd9a1a0c01806a082400b4b60683a42894008e8f0d1605da030404096670041a0c01f080180200851776c30024b4d0ae2918c2ec0314bb98b8487464ffffffff7ffffbfffffef9fd3fbefdbdfecfc2e8aa7fb7bfff7ffdfaffdff7ac4ffdfe200011c157950eb9aa83bbdcad5edd3e500410000000800005c00000090428000850100418c9960d0c3fafffef5f4fe0e26fffefa46d5b677e2e94c1ca65a29a18a14b956578bd83cbf58458e0c3a9873b7a5b06a84966d88090a6b34e14608467ede602c60e32ef83693d0672acf9e00000900140805905135801606400001400a00100d3100210819c00200100400440183000408004081200020040213000c2045038624c2040000804000045819520009060000800100010244c143dd26a1dee9c2a59c042262208cd4766aef0ed84d0107f18aea05319ae4e47330417b2e23768a0346ccd03b28c218e40528f0758040d8c0a9f2c480086300b1432c9503f770d7ef328034d9e4e48ce6a37f671679a1abff6007f4e272720ed0faf07ebfd77fbcbf937fbbef6d9ffd7ede86c60fb5cecdc76632ccaa67e7d9cfd7a0066e5adabf92b37efdbc80d031f954ac84503d088673d05fc0620000ce86fe2dacf8ac9f10e23e4024a24de9ee2750bedc510123ef5226a161016d34010a00d9bb0310fdcbadc45448275ea62c149cdd617a21330040732457d14d04261c084004e8c89a215e49b915604c19c4f00087aed72c0478423d1689d851a921f264b92440c9bbe41fe245cf825213c47eacb55a1d3725279b6424c2db2002a0080c0010c8008741390c00d0d0001d100ad04082a302204c0890113ec00200040000010320a050006080231005f004560000b84790aa6e08002256010260458200a8206580303100000244041140802900020891022122100904e022a818200a8202810100221000000a55144e0000225224452700080020020104ae00100e89441475a868000062442482b8441029402cb800009000034102e468a396be93007a6bc0112a4819c020500003d00428111b8021e00122c4b27e0280ec1171e02e1181b8412f10799f492219320407831e0080223b8f3baeb2ee212e1482220422c98f260f40c32d021ac2c20fc9c09a621f240818040c20260080e6ce0dfcde461fa7bc407e97bd2f3bb006c090240847ea5c7ff0440372ccd96acf74fef52d5f13f755634b77aaf8093f3af93f5ff45bdfe7bfe78fb7cc3427ffde37ffe7b23fe49561148826ff9f7e7ffd7c7cc200d5ad8130ac380620040323ffffea3f676ac7ffe7fdfea3debfff62d32bdf7bdfe38facaafdde6bcfe1d3f2765e1057ef6e7e6bd818b9bf992f7fb73fb7f3fff018bfdbdd35049d1e4e131fdcd01923137022da9c7e97e00537d9fffd3ffd00e27dbd35a83672c7cf86c7451072f07b718bf70fc17520d1cc8e1a130600228240fedfc9fb7fc043fbfffd82ca7df880094dd8ceca239abae059418cd2c29ff248c330ae42d5c181f2032028a3dd7ffcfc7fcbafd1b7e14eb0caaf8d7a9d3f754b07833a4d7fde32f431d22eb00a50121641ebef146f8c12e2acd760852b8087b8a04e2f5368678,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_2 : Ticket 7 23094 11547 :=
  ⟨143,
   0x1f6e620400dd3d62d002d4ea039bc0737d15e131920f5879144a2003354970d01cdcc5502b4ff6daa348005272f7c02a9810360531ada4e80d6602bbb804971b5c160e2c740080000a000c0000843214a001d8108001440a0324001522c90a01140000b24c804181040020020088600040374851b488680dd3b61001b2a1f45d5b4f5010201a400834dd,
   0x6bff80b920003ffe500181fff6ff0c10e28003d8dff000002000001e400000040,
   0x13700008032087466ffcd80dfc28560f8495c8c11b7c3584d0cc0110c2005020020008020004120004058210efea82491a312268a09582142101a17cd7c97eefb14fd7edd07fbb46cf20401d380e82bf145b96d1fc10e4c851c81c0593259744962248392d82463824d20702d32e0a0019841524422000010094829804001a41209104206502000200629647212791176312040293433a1083243820206144048cc2080008057dff63f592d7efcffbfdbff7fff7fef9bb7ff7f3fefd7ffeffbf9dfbfafbffe7fff7e02a2613c200102000c08c20401220542016198c7ff7f7ff0f7c379fb425d51849b807ac285341ceceb87e04cd641e67b8e895f81cf96384488081ca7ea20016ae3a0003072000a84030403001000028003200040332801c022480a2800004020010001203480096000100220190089e711883b9f181aba0e4041f006403000511bf0643d5c20fa750ad16e201610a85946027c80e62029040c0084032931e3531ff9fc2bff943edbae97f767ffe7ebc9ffdafc85ddc53d7f24adbefa4be5f23fe9e7e07fa807965f1f472576c7e2269047f0f9948739c0941a11b1b462062e11c0b1282740ce9a2415e23f73c3a48cd02fe81d6a0210428791490cb093bc366173bc1351a71702a52f59136e395723f9230c411802000a4961a8b408d564ec03f2032000f4318010624080208f63084a08d08411804b0000240200d412630121804980003801c613c0030604000a97081829e48000208000c505282d08cbc41020820a086800830200e00024020021700104c80e61d9242607638469404bb40217000845c804200020151849b7000000662007001400004a0591040989c00836b145ef070be66e47d307ee9699ddd3433b3cffe2fd332222d201f7005bb34dfe674a7f36e1c140ea45d205714d077a2030ce0df504a211fc06e380e2f6e035cebf71dcfb4bf3fc04aaa25670c47c29dffffe78adb3f60038860009550001000a6801c608000e0005910400095103000fc1fffd25fbb7933de87ffbf16f93f326bd7877c7e4e36b7c5da80fde0f3eee0e8206047369c6f810437003a0bbf7b74ee3b4ebf3f1b970e494cc2047899c026316d09f788642cd820ee13ec0ff454eb4f4120b47bcedfc353e9e8e0ab5fa9a1480bcf8f43007ffff986010a1533c004b030d200387767f7cbb136ebf8200b70851b434235c47502e358e89051ffed823f0c7e2a10403a164fa08e35904713720172d609100417ea33824aed33924095c5296139641280084002de82cf0018241b43d181303e7f974003125f67c7da72bfe30b8f274858ff763a5ed1357c43e771f39d,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_3 : Ticket 7 34641 11548 :=
  ⟨90,
   0x17a8ea0f465e1876d80084e8a9b3c012cc042b0155cc5526a0000cc039401c46d305dd684440294c176f000ed6003db1680a7e04fb8920391800ae7e040c7b5000c02000a082017480165026898513407c8fac100446096962621012fc065b8b40637023fc49,
   0xfc800000000014008000000e000,
   0x1d2a38a06a411000a10c008dcc0c24f4bdd8cdececc85ebbcc12c98e28214c06046005944cfabfb2d6a43cd04be21c5000dbfb500a688000002200800000008280e04109001110c4040202000245234601209ec28e450680b4ce6db0d330440a6c03940181240c23c8a10fbf3fe1f9cf5fd5ff839cb512ff1d1fbe45230e00c01e8b3371a5407a1bad2993b83502d81c003f84044c00e0ad00bc4a46b8dfd0445d929c4506e30090830030088258004800004e020018004230a4400050100144400a440100030200410820c00043308703e40c802420050530300c14002158304d60100010800a10a1000024483ffffffefffdffffffffff7fffbfff3f67ebdfffffbfcf7fffffffffff7bfff73ffffff7ffc0000202c115fbb005861e6804c8fe9d771a0b16d4c00000080928400020048000000c0410ac200a42212053027612e8e0125dfaeffeb90cdded5fa3033ffdd5ea23843619213028f3ee90037426e60edf3a17c42794ac62470c2e348ceb41639d9c54aed653e7a081686a259442bd6ed04a4670ed08300bc0110b638851ab431112f25e0016186a51c00920000500650000080201c2280000000020000205920001c05001980001402008310000001043194001000000008000010000000004018200800e200040009408010000c46208240302390d48886d0c67488e0370afc38408594491c002f282d0f4deb90ed574b64264060aad7da588a20f79553280036508065098852205e13192828b1e161085d8d732839e390204abf276b0f28f1355707db3e9a5cafb0d5c943dc97c5ebc766033d53746753ff7f7eb9673f79fd2ff7bf1bbfbf9f7bfe30393d31790dc6feb2caf85f15faed7df5be99bc53004930c30342065e3aa4f1b8b9429161060e010c8b027696f8d1f48169fbd9279bd14881a27fa106215f4d530c56c37e3b860326034600f85103680581672e39162f9991c3844080363c922c14e0a46a584d6d7d0414be8397041f525195b91ea2dcb908b2351c0994e051d310c7b1b92276af1ce603e14010002024102202220636019065009c72826e0d860297a58840060e1c00801c0011a07a20123eb029100803402831a091183c2d8da01090326338004401189006560af00100a00701084014422c2446c00800768200009104818c9d4403d18009dba55d43840526885001080202e080220349cc0a000b7809248045ba4508d782441600410085b0c280118404000106014044134000040e0049600c51142c09c86e12464100e822018146c15182de64564ab10005108561001064b840f78579fd609120689bee333f03856796200be11da106061509b89c31412fed9ca006057a3da21260771648cf6e8f1243ae24412850d007d9c5181c614619a42dd70f00424c8cfe8950251df782f27e1b61e58865b1f2ffb84a07b22f0fce1f5480ab10685a85424bc90600039c0ae7c80c6622040a0792601623685afbdaec6238b53a378cc797d68843fbff7a7e52ffffe6ffae73ee05c4ac8a6f7efa38d0041dd5f07fce8f5cdf5ff77fffef1bfc1bffcb6f1febc9ec10303e31d2f88a7e360b86ce8a89869f79024c07c18c2273e7acff84675fef8a94efbffbffddd95c7ae17478547cfd7f427b6b9fffe996b973bf2307c15f5f35ffe5b7f5e185b011a9e87373fc233dd77ebeff5c3a139817e02c8e1d021c0c577ff5d74d2edbedffff97f671fe8f34eeec6027ffeedff9fd8cf323e63941a82bda58097908328573e4edbbc2625ae41cf70b43220a3cfec1a985fff7fa867077dff86e92fe6f1e4f221d111fb5f6f8aee5aae68b7c1cfaffc3f7f4a89f3bf75710b600be44ffb3e3f7e00d0ff04be5f127c7ffc8f19fcdc801,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_4 : Ticket 7 46189 11547 :=
  ⟨181,
   0xe460575f140507f726c8da4680c415469018e18b40029da328a8084f86fda44c920205f33f690a056be8aec806d147850913ab551107d270814f600148c005af9baa00004971a4080000a480514000600000134060000400000000000000000002240000010308a434902c108000004d3b44988842a88e9a6182509b6822102080c46704010bd4c4492e12bc8010a884d41723ca43820085c8006881c02319b3c7341003b80299c0fd,
   0x7fdf7dfffffffffff8600020800000000000f8020820000000000043effffffffffffffff1ff8c05876a42fffffffffffc000000402000000008002,
   0x2412443de1595c107f3116f5bd300800402e868d50eb04c1648403d090292b043a611148bb9084444c23c08104010800480000408430808307a63647485031420430851fbbf8e55e7bf7b74200026118b5f03d575317b7008402e0969ec5394123c40742842260019004ac03d80288400900b000080408100800c4c5bee70ac89240444801a801e02840200003fffbdf5b83feeb7fffefbdff7fe97bf7ffffffffffe0000079ef088eb19b517860cfd6000000003c40010001000bf858001828adca207fe80d2ff43f33f18bb222884826fb821286c08024824015b40103b458a2d680890080aa622046e7c48c40c12314f83d2ad2a06304b4802828800000540004144000200408242800140000100400280002020000202002942008004c8004038030002a0038194045009082093142bc4e8e1a54c1719dd23a100181a0dcb8268040006114518404861240a2c68ffbfaafefbefecffffbfbec9df15b476ec1ffc9069da04c27e8e904b7ac40eb9b146e8683359e561305923bc7f7aeffb1d03a60d22518b5d48cb029e943060813031cd242ac0710005700016110a5039f8809a5f101810658265ffa08b0b8c839c055ad46bb90890a00c083b860e841400625e002f0523a89616902481710408010c28002c408640aa4c042380ad9880002450e000c0954146a80010b92222180172004725dd008292000004322680a3000000000420708000808a004021814400600501ea4048a09c0010000818820854b5a0801a4f7e1c8d74f1f5f9e94b49807751a03a2dffe06cebdb3f8b9eaede1064f203456714e9f0a94842e2e1b9d27c98e2fafeedf5c33e280019800111841005045015295cf2330c845c191208cb15de001812c7085062e8880c00c30f8cefd77e7bf45f17b470908945d6a238353d226ebc26afeff7d38f1e4934a78fdc224c83202849e006de208098004943b8ca80d7cd6b794df81c904fbe7e1ac3ac73bc16c0fc8e1407bb8443afe71ac4c0048edb0a3c020a122015271514fc702aa0b2d091c436080180000000800000a0d4a6042005a61020855a830bab9d865d9a4f3b0a50dbc32f77fd000077afcd29012bf8a9fa04806fb9dc7f37cc7e308405bfe4ccecab08786c976000a1f861e800477f09424167fefef1c05bffd7bfee,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_5 : Ticket 7 57736 11547 :=
  ⟨34,
   0x3481dc014cc40dbcc400d298dae0300e50071194460bbabec0440806da1fb451d15dd8b407af,
   0x21c7bc703801303d1fc006f4,
   0x1728abd7c7a2b0ae2c915108b444086010110000000000800052000600c004666e2802d004614471d4800809b13ec27bb5bf53fdd7fffc7ebafed7fffc76d8248dec9204eae51fa0242dd86ea5819883cc5950c7448742098c784843740202088510444040280426158620313004ac4160080104a0067a086f80808d239a401f87c3432fd0993e141e06ca5b2fb188c1f28044e11809c923681c0c43427fe7dbfefddfff7f3f7ffffdfff4bffff8fffeff7ef7ff7ab6fffffeffbbafffffff7fbfeffe800125b9930a5bc883fc901100c450400485042204556fc3b3efe10530c941351690118c0444de30579a517dce28a880040059594854022084a200040820402010040200c00800041826500004021061400108000020008040001128600128a413d408d0c12180406a0003546a61d20c45059a580a8820330471c28110207c591c62243e8d9e0bf3f902177fef9fcbf3f0bdafb552d7fffe7f5fd5b89611571c629d5f37f5defc7efc79bfcf7f5f868fc46f11cbc660fe6d15b9a52df1b33af07cb43aa6404029a9bcc2448ce26b025ab1ef8c51b013892e01498065d17cecc3ed534239634f3181d069f8bf6c050460490a39214e9c29058ac322502383a582a93a60869280900e01c51b840322880043815a857401c9c0a211540104110141704ab8de006b8425d819c0e985012008198006144a040071a40d65e128a0053000279830ce0d84001280284440330e34209441400000904410690100498e125a09c7064808009086106099201818411a01b4c73fe23f28caaa953509f718d044f5489e302513acbbfff854b2553cf59cddca29f772a7e79e2d5072161816e2f316ff0fe0b84adafca799cbfeff57d2061e6a481a73b3eb4290231f5e3a02141dd7a0983a8b59fba814fb9bd7e2e7f837d4c740f7bf03e11f6b20ce9e123cf37f5de6a35677eef320098d6498e862050b04ba86cbdce150a364eeddc79c7945fcf56bc002cd7cea1304cef0ca0d4f90ae19f2c9dceabfbffba7f80f0360ff93d1c1cfc0b1e6265fea3b41cf935b2e01c219142089fbfbd79c6fd9317ffc3cefd8e94c5aa1782afc7301d1e5002833e2e0d2c91d08c4d16cd01895e2003b80ecc1f1c0cc675758b3fc0dffbfacdff6f477f5fc7bdd820f30ddb7b6bbce57e0be941e8fcdbb1f453ebff71e6f25f9c7f3cf9c52fe07d2ffc78ae0f91878087b43002007fafffffee5ddf1fffcdfe23e22ffe23df83b772,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_6 : Ticket 7 69283 11547 :=
  ⟨27,
   0xedf00d2173d8fa0eb9810d607d7aa0000103681c8e80005253dc47690507c19b3,
   0x30080000,
   0x8021ba25ac86e3d84bea0183cc08b820850e1856010c7fe041620d5af3388050a3c6ed263039600015730ca88a0549b6200106888a3f6a47400066c0248180400020080000000002820468c008618e109848080200002d008079c76f05c268c8eb13ecefe088201b83d009790c48875aa05d050f8aa8220006d02c0046640004a004b4a23120620002001c070386913cdc54000000182800d00100000410402680004000202122004483044c0000dc690b081590000104d005a00850880048fc8055205e0d7ffffffffdf65ffbfff5efb9ffffff5ffdddff97fe55ffbeffffefdbbb002005157c5ad8010d89a3b436b00000301100844400491c2ec0018f5fbbffc40271b69e6ba8ff00b601c092023e320c4004e440c51028611b271eaafe00c22016d41172f008320208200000400000182500000300080301008000040000001002202234041c400001090020022020608b00024000a64001a3430b80395acdd7ca010c20086c080bd80020a5e02097624849a40ac49a882010e1222009008c01c5310d41ac1a964801405effdcfda5cdd23f87fa2f70dedff9fdfbcfc7fbee317bdf5f7a6dce908b857e629b06e09d7e57d236773cfd7cbeef6eb1a34116f72b7d2ad49801072d23c25eda71eb503c1aa11ab5132f999a2170cf40d120a101bc816304b665828ea6643855d0144d2d70f0e8a608e01924cf7327019b4b10d179314820ddcbc607863a1069120c150260f6f648451042a8d4f7183a220b704840206a4e809214010c21128424b9b6012aa8064000049a03923000018a18c9238306600b420220503b04004088085600302c843b4603e040030401524c220fc9244a091c1100000210200878924108022a492a05816f27002202100a020010b22012811800a600c0044020110f8012388e439e03bdc6bfe4042064302863c400551465f6006c99efc6040fbc1bf7076cfde73bf14c09dcdf9a0032a30e2bc80c5083ae69fad3239d705c2cdd05212a66e9a6af0fcffa2974049985800280060d4b37fb447f9551e82a735ee0087ffae844b8a2421d021e7b8001174640fa041a631cc0874d77e544bffc218f97836e07c308198820a80f32ffbd9f63bc63797787fee7ffffffffa73f5eccfb9dfffc9f7f9e7f4fb7fddfee3fbe6ef7ff9f618fecd8ffb7ed45eaee1817c7fffbc0057042fb0f836af251301e363f777ffcef7abbdff7871b3ff63a8819df6e7b19c5eb0b340f821d42c235a897c3973373587b2f1ffde7afe6bbc6f425dfe653cbf2bf91c66af61ec8ea46e7c87f3d06002d30502110bffc0148458feda61939d9ffd74e90b9a2557fbcf81a433ff501200e0a03f8f73a27a960e65ffda79891dd,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t7_7 : Ticket 7 80830 11548 :=
  ⟨59,
   0xb0c242c4462d4000008679545308852f459818a7a943aac8b0800e5f003008e35a40c5b1348d740046a820ab384ebe003b6c0000c2c800044a82053433e3,
   0x7f0230200c4032000000,
   0x2007005c127ee985c0b78f9c4433bdde625dc016580014300780c9022477ae860409a3cf0540940d3fc46c7000a8600fc4b21449fc440041b61bae0590081b76c401801259c107fd0665930e22104e02240001002013010411c08940800053008000498e50423886496198d120000087b1161024b8c1202890a72a804bcd804125a40c352200004000100438201428840c00dfc0044200002024200a263c088415c081294700b010211004000041000001000026480000040821800c441504003100000002514200000040e4400000001c2c12c43da3ffffffffffffeffffffdfff7feff7ffffff7fbefffbffff3f9810172cef257d77c489684bef6a00000062000004341004000b0000800784010008322000092525c85124be1007452470313307e0999bbffca5b5a4772db7afcffb75fc1bc3d9fa3ff0000020419110279e103a49ea01f5110981e8388002007468b99619490be08e223ffacd8ffd5e90480437449ad603a557aa3075f39025db18405a0c12417ec258587f4353db90967bccc1bfd53fe8d5068d00250150001df04e9452211059135ddabdda0a0000002208090a00085040000108020b0180882402018340203209890210a02040000c0016e40200880260242005028e006088800003408002a11000808002000008010740010004200008200300880000000000082f576b82188fd21034208e820427e010481ae2a8038036224d78c94c10543439e89100003800491818b800a24c1c3c25c506002866950330c85403469530018097749571487f70183a14474b2740020e049c488898262c9feffafa211e7ee35f7117c477bf995c8c324149d160d5230301d21b6369e4af1d75dc70ac6fad3c12e93e5ca3d93fb461cd09ec12d7ff926d57ff30e5ae12876e0abde0e9ef43f84fc9fefddd41fbe011e47faecff7a07d8fe808422c10408e00050a3090088128220625ee41e08539a324b64c9a59400983100030584a3854846a8225522e684460031daa8298132580003ac2d4030684852785c98701886250d54fa682868c00a11507e1f1027b0c1100c00540019900b1010e09014020180920d78044802682430416b511c046ce11c3a02608800564687260c14b7f2ba4206234bc87cc20a16ab211304e11bb00b08900938d61b2c510e46f04667000020047dcd5e10008004e4429000100c0281100013010e4180004400002005816c80980400811040e0254120008d0254c802e0010113088470080021004001802080600103c810048110c008e042000d50410a08b9fd0440483a7ce00098017c8c448271e0f000014220080000062905c36c4001c9680c41f80c010a34184a610800080b0200c000288031201738319384a80a5122800004a52b20023b680080680300501600358400c4600034201e000880908000863f142d0cea608380013320520062a01e4010d80e000060eb4e80f3e54b41810040420043e0070c0c0f901e80005469cac73e0881b7800000045884c0040eec39520a81900167c45ea27cb8f5f96a20102354b46200061c0053c042e1bcdd46007fbcd0101bef0016606f1982678b06633c0ee3090c1168607bd80a1c1ce203100338b102b08d041287d1aa0b8fc6d0fc9f7b04d0077addb001ca80003ee0df962000009ae024478001924f9740009e271462720002008f3691460471103b737cfa3cf5ba47b89f43fefcda7a92f92fbbff7fffcf888875ff818dcf9f814f1e1ff7efb5646a309477bf5a7f2915fe260d700ecff2eeabc1df194095e197d6143fc51f05cc298a2d44809e3cfaffa8f35a07798bf8dffff7d9ffefe40300f1bc030a5e3ffd6cbfccfec32bfa6206b0fb03ffbf6047fdb9119d1c57ed40bff7c54002fe56f1506c7df97fe45ffdfe3fdbf299807e81e0affbd9a0b91b97fbf0016bfef97ffffb00b04aa7f059f9f6ff8fd78beb8b67426ca45d4463258dfc18767b1a544cb271eeff7be91f7beffffe3ffefe7fbfde10057c9e27f4fdd3dfffdf7722fd80dfe7bc5ee5357c727e0ae19fcbef161ff6fbadff8faffddf02fdd76bc7d9bff7bc1d8103bfe8794c9e60321b6fb77e779fcfffee,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a7_0 : RangeCert 7 0 23094 :=
  ⟨(joinPieces t7_0.piece t7_1.piece), 4,
   0x66a18091c6d61fd3081299038edc20c463d9c0001008800040100810010814578a9c662ac009f2a4c4522043ffe3e1775cff3e7416f6747aeb00a4c2b2d040a5920781712103f82513448e7169016603890c3101683c082818000000e218800014801020004041850434162a02140810a0001be0bfd04b8c58f0979d801e3bf3b01d80ebc63c3fd838282ab7f069fdf6df8af52fff862d75ffff9ff9ed4f77c9f1a73f8eee3ffff3bfaff9b6e07acf0ff4ffb7f3ffffeec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cbbff3fff3ffe7ff7f7fbf001153001b0016002003100b5a233df90f7471eb18b584a8fbe4fffbff7fff7ffff87bffe709005516019f096e100e041ff000fa004618402104000002400040004010008000060000118158c3b543420e6218015e61459d20997ff5deb05ffe3db12cbbfabfff555a7ca2ee41194da8659a09642f598af20b01740e0d09905a7101950e6681c25180195c2030638c80072d071384923184000030a000644044170060442020048160002001ca01ae12800402088b3c0587800019390eb04e9ff37ce5f21dfa0ff7e2241857db6fafc289ef9bbff9142e085359f5e0a67d1ca94bfff7e849069fd284d58809048dbb100485282d586c7dc30fc31bba3e370be6ca7e23f39bf87787ee8cfdf5027fbca2281f7957abec0fffc10e7737b039b5f7b4859f7f430b8a2dd50313babdbbfb708012aa63b419b845e57d3a128403e8eb19cbc4d835bc0b4758080604800000004120004000003828c00200000000000000000000800000000000000000000000000004000000000000000000000000000000000000000000080000000000000000000800000000000008000000000000000000000000000000000000000000000004703f3b20040000000000100000104004280000008000100000002000007b880044d3f917b9f3ff976000ec8f02e0d4009f0010390007ffcc071905bb8fc080dfebfc47dfffff6ffff7acbd1bd7ff71ff6fe9000941cc0218007c923e86cfdfbc463e102add4b0bf05fe00bf88e00900efffeea77fdefff7dec4fb89107eac402020f3ba00078824064a25d5c8f99c7ba9207f3777d1202af9e6302823b0857f3d88397fffe0e2fbfcb7edffffe0e208a0723c1098aaa0070940bc428c11006bf59183069b7d8732f2000026000021ffde1f0020003fa349b376d0be00c01f996c043080088502000080080000005045900000000119b4442fc8ac620a802206005e0021db31ed30040608b413a81b288afafffb4efff0be630202316fbdfcbdc804006080a48010d42040380408003010c400c02552800b40d638e1108440a5210001d41c0018c064477d41459a0e3500940100db6206c610104417a48dc221e02280100028801e04216f91e131104704a0178664d82419f140180a04c80c03a042186831b8401038cc1c0382340840112403080304ea205310201092102800849041020203e901440004c261450200a6214ae0818040600818000056880a204048d804000034060c00004002a06800d98c108196d0000010d00a5404202800147e250084c01ed4834828200296ad03090804270a0e0c7c00a0ba006000800c10024230c000841007a8e18e0a04090865080abfe04006633000060db348f256ca4006a94bde60bff8597f2560610ffe17470e3d110477e903df4028e20c02004419a513a43601140a0ffd6a89789f9f6cb0700500286184205c8610000498d050933678003115405b0543852a2d4901080908058a2824804484544e7801a2d2100002208c3085411400204863c000619c3478c480585203908000033d640000030a9419103200012ad05dc10c443626a488004100e81a8490704942665c0b380c77e680c010057060a184a18182c0425772a66b40513220428920a84000041200800810078408402008000494480046850052060000000000420420140100280020001404000002261848228c18400000f3801034220132010877400106d10000b0308000a18088810000000200010805000200008000200700800160020000800042810688380016843093a9316a0041a066000034c6044c6a100088070019a0125e220402000000031198815ce601b02a5628cc06190201001a7018b420752d8909cc6851040800ecbf885ef81099b080418afdb0c373ec0ea00804080005aca72008908400200421a78dc54c4004deeb60b770c38d149a0cee005207fb6f40358075bbd560c7981ff08600421e9128917e7f9904e51dfac14289a7866539cfcfe61d6fc3bb55f7280b46fa40650e5000038268ec26cab5ffd536f7f2e0fef4bdff31945831ff0d044b5008b7bbc3fefb57bd047f6e79d0ad5d81bd7feaa63a20f8d5560305f503be7fedd7a3adeca7659d2349c7c513267315c653b632e2f7fd26dc9f57bffa0271ee799605cd28ffef7ff93fefef75fbfff042616ca276df0070c0fa5fef78fa334203b1ff6e1c85faa635aa97c97aca719b1462d9afd8e393e75fbfb6e97fbaeaaeecb41f3f53b4be0c080701c0c0804ff299801c0000000000000200000020000000000007af400db0fd00000000000000000000000020000000000000000000000000000000001000001000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000020000000000000006000000001d062008005439f981837e000000101001008402000000000c7c6de00200000000c0000001fff81e780000000000000000467eef000000120620007898068f80000000000000001847aefe0000001cd134907bc4f2bfecff57800cfcf80000c8ff875ffdfee7fbfeff73ffe00724007b3fdffffe03ffbffc000f800007ffbbffff7bffe77002200fffffc073b1ff00cfe200003b7dd7fdfbdffe4f00a20007dfffc008000b37afec8f6a01521800005243fe6e00f1400c03bae87a7ee9edee0008bf098049d9f5507f00e80007860ff000880079b9efd6a60041e000ff911fcc121c0165c0ff890450041d4e7d1ae0040bf0407dd46fffee9735c4012c0557ffcc3e4f78f4dc00725f2358c22b4d0e746dbffbfabe03ebec4ebd56013e1ffff17fe3a0037fff0e9c2560fffffdc05c03de007817fcc17ffe3d1218d7c355e31e0ffdffebe0fb055779f4878881a01394002a00c28498020dbfffe1ffffdfffffff3bffffffffffffdfff7ff7fe7ff7fffc7ffdffffffff7e7ef7fffffffffffffffffeffffffffffffff7fffffffffffff7fffeff7bfffff8feafffffffffdfdffe5e5df8ffefefffffbcf6b7e06199800000a0a0a008618f399f178011000bb8cfff4419bff77445d90000000000000400ac82182c0296fc26b3fe26dfc808b24c14b10548c16cd9d16b157641200781207901469140e6842cc480546ec052aa88480c445088a402020c285010822a0401c6981903030085ce0e9389d0c4c41ca22044e0d02cc3ed0003fc3f8a38140c72d06225c8e010031d50121c8c24410207c415010129643131232000104aa40b32a240207a6f3096c583ac06000053140000eb06001535a8004862230088813c400040002003801000000000050000000e20801000000140000427cb8f8e522e5d0b0b004800790e580008904524000001e07582044822ac000098900007cb00003384410b58907cc2b50680d03003410239106046c0006042001002000000040110000008c0000080010100200808044200000a0000000040380002008c12018aa05007100014000149fe8000706dd8a661a1211a0015d00000669947e2738046088031520300620000900000a1fc8000306cd8ccc0d08823400029a000006698a2711c7003e7f20c0602010f53800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc00000000000000000000000800000080000088800000000000080000000000000000184000000000000000000000001000000010000001000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a7_2 : RangeCert 7 23094 23095 :=
  ⟨(joinPieces t7_2.piece t7_3.piece), 4,
   0x43746f9f427c1703415c33386ec010020004000011660182401940099649bbcd31ae7c16201a074180109084900c0061a1cb1480088e4c00680722490c10001800053005459f9881de014345f35c74c631d9bc12db4031c50009fdcffefbdffea51ffabf4cf19f79ffcda39f37e2eaf466ff1b7f5ca00000000000000000000000000000000000000000000000000000000001fe00000100000200003fffdfddf0042df80000040041025441ffdb4ccacc9fa54e823fc041ccbd4bfd4dfffffffe957fb804c6bb100018240108280dc0f808b7afe65c782ab17095aa00080a725000a028402a200020800158009010444618079280ceae3f3a2647c0713b9b38b48feb9811a07a0018cd69bd0be6aa71b7cdedecdf67ae268fa5e868003db709d70064801a467a900400000000000000000000000000000000000000000000000000000000000000000000000dfc20400040200020001000103880f2e8fa27631ee006680329f7003de9e132043805fe22000201f75e9540356ffef6803b7fcf71e2b52e2dd16b5423f8f2857e1fdcfdff3755ffdc4c10acfc0fc03c040000804282e0242f1fd6befa84302ea6a0de00e3043060118a21b0bcec10702ea41040280ec0842bd073800403060402ec608589080144140021911001008a23c57bd906400d1801100008f0286118260040c01f090010012040890284c941e98ccf910e0bec9baffff6bfb19ae49197387beffc7b836bdcc4cd387f759e388c669f8e06471addafde4d33dbf87ba5353241f5241362d804c41bf312fcedf732064409b089a2550a1282000484124880e50000106abcd00803f0ca7ce400c542408000000084544855000554811d05112554201e125242a0880029008020204241880a5465101001100685012100009180a03a1022023e420074c2001192108115886e90214100a482e9891412d8480989880390036422a3450900e281f26f3882141e0414c6fec8099a1706020173d6a0d4b9df8ef1a6b9a912ffbffe68a0cff72832e69b3cbc98ee3c7e671e6fa9dfff9ffd7dfb3ff800f7bbfe327de85f86ffbbe1fffffcfc7fbfde83bbc017b31b03efbdfbc5eff8fd40e605dc27aa83de894ae64c8aa81491b1912adcfda291fdabc5caa69dccd5bf3f756dafe58d9a1ebe18000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8002000039f28944cde01700000c0802000264000039f07f077e0ff8000000000000040001cf820822403ff000000000000800020119f03f80006d36603fd0000001c3cbfbcb37d01f8003017103c00000119f3fff9ff580fc0019eb987f000000108f34ff8ff093e8ed2f811835008408002dfffffc7868086991cfc01838012000c06fffdcc18000c09c7e00c1c009460700dfffdee19200e09ed8faa5e601cffe4b607f07a40fe39830cb51c84c66b1cff3fb03faff20f8b8837ffbfec7340e7f98589e02fe40f8bcc358d9b4f4311b007f5fffffbffffffffffffefffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7ffff7f7ffffffffe0666660820804000000188031999040080c54aee176aa116430644983462898100a001a42000000e4140141000428091d0410c1bd8d8a4d4b9c96c102410100c10138c0a00000004040429c45b021002a0a4104314871d01f540c2005415820066b01f000802240cff0040ced2442a8000000080000000000000000004000200058be0200005400a80110460000004840400056410b8b70100002000a801008100000002040400056410b3be2310660000000000000000000000000000000000000000000000000000000000000000c0000000000000c0010000000000000000000000040000000000000c0008000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a7_4 : RangeCert 7 46189 46189 :=
  ⟨(joinPieces t7_4.piece (joinPieces t7_5.piece (joinPieces t7_6.piece t7_7.piece))), 4,
   0x36b8000001d01042a922101fbafcbf3c0cd92eed148945b8c0928c04708045b6aa0209e05615d41577045346159faebb1f5a45f7fffffbbfd3ff837fb6f69efafff7e5fc80000000000000000000000000000000000000000000007addfe77dfbfc42001882040a7d681983e963ffefffefffff20003302df0386984fe4012f6427dc20c0848400538c0f2aa1d80f1c38f007201b2007e0d20200000000000000000000000000300000000028820010004c77fe002c6ee00fff4100010010dbf9fffefe00014b9a014001d633b60fadf893e2a4ca004bce0ba81d77048010f6579f7f804078bc00921440410008300000400800002000052420000002602320084020500a10000000082d244325860000448020110000833281884000c18963e42f50440000081800000001805e49e735b823d7b37fcff673dffdfffefcdef53f90d1fa9fdfbfafcfaff5efff7fff7792f6b2304e235c35f207603110208d20703841400923c43e0ebfe7e7844e7a846f883b23402455ce231407520f207200830700501280a09002c8261103692988d081cd111bc180119b0440222610d00a60021401049404a54820a0d0680028a420e5080501481c4040881a30230a02880210121080004020c2b040339007580702995108cc020c0100719c981401c66080010fe63a009130cc0eaeeeacc050c06838241c46050c281c1806b781a3a0000c55804e21fe43588260214b44a07a00896a380084c40d1a80462097b0add5084d932ee1ae0304bbaea81376fefc3e98803fc7d1e000d56b5fb4986d4ef273c9fd767f6effeffebb77f8ddf5bfde7b9be7bfffbcff7d7f3bdfffdfdf5e77997db60efff7ffda7ddf7514dff9f73ffee7566bf7f3e953bfef7f7fcfb5f8fe1e65f9ffd0fc79bb7ff9f64f1ecfdff7e7b278f31fbdffff80007f8000000000000000000000000000058e000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400200000018784fdd2e4a64200400000c40204000000000000c1fdcefa42e87ffffffffffe00000000000000000002183ddc8bc0ef90fffffffffffc000000000000004804198f020120001000d1359b8000038e13bf1c3ff911a3e000000001101bd178000000000000028c7e71f8c0347c0000002017407102f000000000000000061bce3fc7057fba6317efe4787a022008103bffffc71ec4063c02aec540efaf3e0220040583e00000000001ffd73808e033f8a81df5e7c02200381147c00000000001ffff9e011c018fafbbe5c28d0eb87fecdf0ecea44073fc70e203c081d6ee59331d0ff0dee7ef8681ffffffffffe1bd71bda23dbfcb6663a1fe0de8bd8e6d03ffffffffffe0bff8ef3043e9d8426fffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffbffffff7ffffffffffefffffffffffff01c738e3800000000000000700003f01503f03f03f00840042309a5c9744282a8848914200800440100052000080120032206800194140083008494680081021004fd7d076e7fd0a66b3fa33735c45cc91642b990008d5890403602950442816a00028006c0c9c0403014190000200e0506000218ff67c4c2d04321241b004030ca590700033dc00a1f8bb61f7ede00008800800000000000000000000000000208280081101c883b0100928005800a08062884220000000000020080c148b6f807110191076020125000b000a0800c5008440000000000000000c108a9f00c2200e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000400,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m7 : Margin 7 :=
  ⟨3,
   0x279861e1000800008000080422a020000d10000805062100438041400ce1aa24548d2808ce4afdd6dfbc7fbeb5f39d57dfbbf2d7f760b4033104e331e1703466392045c0d40a20411d260423ac2e440980ce43a01f6582486d50d1012c662184e60800420024002020d10c840028fa52604001203396400146b428588d060233024430000aa03cb9c0c94b98a46cd10304c141808a0054a1080a02a140880812400000013a448208092841d047460b501840d1026120410620ce957d7ee2f8aef89301e7fda3d6ceda7efb9500b7f6bd21ecbdfeb77efb5cf923f6c43fef970b7c567f6493ffa9bede1c59d7373b7f75ffef99f5537bbe49fd555faffbe57fbfbb65fffff3f6afdfee2d36ccf7cdd58fa5fd2ffd370fe6f96791020bf913d405c6fc19fdd9bd2ceff6bf21b10f2124a82b6b8efdcb9779ba6cfa7b7af018387bad2ebfede6f7fbe5ded36e005bc4d6cf5bdfb7d7acd13b7efff94e2fb6dd78d6fd1ce786741542d64c2294526a6afbf7b7ff38feec12f07821d0533deff8bfb2b47fb439fde7eebaa25b882d5134427197f77bf0cbf2ad1edfa39927ea7060fbff7fdeff173eefeec00a4d649024f49bd97ee192ee36390807fdb8b8a603eff71fafc9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a0000000000400000002000400202080000201084040004000580000000000000003abe5fa027fe80fcfdfe7a46f47f2fbeffaf7b65897c7e9877bf4fff90cff7f7fe5d3655341fff10fef47073347fb0f913820a4a52379dea697fe9ad0024dfe62533157f580140048a28a9504fe082424803072310208000090180000301848c40c94a820154202011002500040c900080000749044c08c4a0128204020924a0850810310488400001000a6440014322401000908000017c8f2300680065280066138a950312a2800313848c4a8255004aa02082206022020000080000e039206b62aab9c9b248017c92006023092a019e01f0d690044c8c24410246c0040b7eed7cf469e6482fb789ca52923048126564d1401c0813a6643142caae49a43c81780000220ac0200b22410300047802000100605040041520813dc18384828030260000084010089bbd2f206816495f1b3814f193612c6b00930667ced0650f8f49d3a76162bfd3b7174942c35ddf21ef4c03056c6f4849d9f179ef57cf33fb208e5fee015e095ba17efb9cbf6f3a9ff7f9e020e705328401905ca1607f7584642521664d3f606c29dc18354ea0e24003df551e190522ea89442a8f8201070000a88e01dc0ab4f03b9f2e540f6c9622714156183e10c214083c9a4cddc70bab1e8947161a0473b2204fd78016748e07d20f6d964f57426d9a1f3ceb97c859c62800200100000000000004001a92e8082240202000030801829238984200140201800010084800000000008e021026c00010881830402814000902028c9a0820f30b02866810107c800000000191368016a68a0200142a24104931880024c1c0201000898080100400940888a0a5e808000008141084031a0faa22201cd40402841a3028450131004800000000078a6c086a2020e03803216882011094200a9581008004980a0900fc2b4008c4026ea7078015401826d96dbc1ba10023bd402106cffffffffff7fbffffffffffffffffff77fbfffffdfebfffffff7fffff9ffdbcfbb7fffffffffeffffffff7fffffffffffd7fffffffffdffef6fef5f7fffdffffeb77ffff39b000000443ffaef80b443ffb7000b23fff8000200000050002101000140200014000000000820000000552180990ebc40ca4cd1005bbc0b2566ea3fa13aea10e584ef7f9ffebf9bed5dffeb3f7bf8efbefff7fe6ff97d6ff77fead002db08ea23057a6098da1038fb07ed33fbbc0d188fd79fb6de43c779c7932f31d573447caafd9ffbfef62ffcb7b5af5859720b208c15201390080eb69140903900043c2282008d541a5342820191451e0a7858388110e2232185dd0d0c0e251e5a7acf2fe73b1dbef6c1cf509beff775f79bdb3ed9fc566a0040815081581060000800100022802004e808080244281010154000e830a40089c44000d082488006600a101020100048200080011100000880000000000843100200402002448840104228200200000070000000005518000380a010a00000000442804c4048040000030318086c204900201801200800200000040e8000020001080010105c220011041400438402008040000042008444240008ca0c4900182005e0fea800af7c1816f4082d0017603143e1123c453248a228e8339946160c8ec0e208004e2f620480024f0040285b880868c015ca530c6e1ae054044552c4469a0df64d8c710609c3487904045a7401843d0021ac368dcd80c81e14005106ad8a2430002668a38240c6c21090944790830831b885d7455cd5201402266f0380252204a06ce611086ad14a081313c28086dc2252144515222f005831d02e7c022f517e8182740df6f9f80ad9fbd7e7ffabc7a1fbf5119eb0d1b9eba96f9f01f802b9f62eef44ff16543fbf14fc8f6bf0212a79fbffd77e3bbfcffbc3d5ffff5e95df53bf465fb7c77fc537b7f67217f76e64ff8161ebab93e9e3bff6ce27f3f87f94fafefcfbd8e3b839599fd89fd7eedc37e4feffe5bfd676f9dfde7dff9c1effaf5d6ffebffdd8f2ff5fbb9fb13f315ed74291d7f2b5ed94cf4dceb7f97e34d5bceaff4528073a1492b99005900c23833d5d620001af8b115865daaad800a68c3e15b57b16ac822c99a800c2462444029610f73118c5944ca224088208a83d9cdbd2d5ef43c5214f7451d051435d050ca95d005ac740fd8e0170d1b6f21180e0f40c4133d5e67c2c03bd60a0b800aa61c3420e2a04672f7afff149c5e7294d824293a5c1e7652412c04104706a7e18049c268be1310a01d3454f30842341f984484aa47d256eb87c8808091ce70028ebf179bdc206000004466aa843db0ed15e072ef48b574895b440344c7dc2926740c352120b480be5bc14319a44e192182cf672634dd0d629a0505e97d418d408f82287a782810644a80012660131a619b80a3d7421100192560404f414c4560108205601acf1dddfb5932ca81db56fc39e08006e3f6131848cb07829cf542d281541400429a190c7a53e0e12050ad69102fafc2cedaf5116a581a40180000e3e0014001e68321000000001010012280402001857c44c00398e80000e0c51000420612420e9b155004f080010931f40842000c02a0e4e00022e02ab7204000046302002191a028800055020a284c2d55e28d02820a3429480252508c1329650200905010ad001052040a011f581800080040020819d6f644ce9042003c411cbc20a5c0c1c410391a30310405005252a00064202214204192083000404cc42025091120800a1f7d270010027534001467652082202c1e2118cc28802511280129c040a0384401c00c609020004009c804adcd15546100c002626a014583832800200200e1a53f6199040a0010401daa88202036c3080005bc8165c00336789d000e65812e80491240496008944548000789232140600000801a0400ef024a48188105150df40c84100041e0fa211800208284aeb1ce7c2b631c0001988a441b008800231820bd080000c1c7891504c904d141330e8a2488000012140800844cb0000014184940823821c802100860987d4da84102191f040090018e59584b120300000403a264022008a037713003140d4824405444b2ffe1c57c038ab62fa2a7002106e4650a1ba2030845571402002f082fec7000056271a1177f0f3e69801781c2861ccdfd3d5cad62cd8f926ddfe595dcb7eb91593db346d8be885bcb0a1c1fb7b21fa3ba0fa3b4f9fb88c009d0547e4d722ea626081b6def24b441c3fc0382059a957b34560c0b64842bf55f8e42ce23010880773500401002a6364127c6e542434102e51650200b9f8057b88308820a00025f830faf6b3502402c005fe799021400dc00dc31d0fc960db800d86b82023904a7809d03fff6117cbbfe3940c0033807ffd018021ac3b14f313201f9c086adaf4fb5211f207e895a98dbd9f9b32e917f5c4b7a4aa626dc270402ed880047c07c97db3f0c0a655a014741fbe78ff90208754c2979bf04eed670b712c5b23a02f18099c004001bbee29481384094a2c93fffcb6e576274ff2437e1011c51e2008fffc600fa00461116209f77be0b35ba08263d8c07bffffc0fd7fffffffd79ff80a60fde07be7ffefff73f81fff9f80001066078015fdfcfff6f667dfbff9cf780000003800741577f7fcebfbedfff7c0000003ffde37a4feeff031ec4607ffdff900003c03ff5ffea0002bfcb82f4efe7c3ff5cfd406a03b7ff000000020ff1dd70000ff7ffe9dacbfc3f8777c00c07d200000007f5c00fddcf061bc0ef71e03a000f0e801bbf07fe3d02bc0000cb5fa0fc0a01fe003ffaf7680a800d6000eff4fe3010000003ffb002c1fc1ff0037ffffc18000003fcf9a0200017e01ffc0001b00800007ee0100fcc00001080001ffb600000de0006fcff2ff003006e5e00000f0000003ff800004f800001e000eac000036000779d9f7c02400f4000000c20003a608000b0002d9cbd8003da2ac0080340407000df0041d82901e38306268103f8184987af22000100801ff009be000071c0866edfe0102ddffbc03fb8f2010000803ffe07f803e2bc2b31ff3e17fffef7b8ffd9fffc93bb9dce3eff59fff70b3f1f9b9ffc794dfbbfd33deffefff175effaf79ef6ffecdfdf432b7ff3bbff6ed7336dfff58ff37fabbfffbbbee7d3dfe1effbf7fdfbebfdffffdff7f37a3778fbf37ffff933f3ffdff7fffffff7fedfdffefddfebffefffffa6ddedffffffdfefffffffeff7f6e7be4ccf1e7fdf3dfe79d9ec4cfac02dfdfc57e4cdbd27667f54cfeedfbff02dcc4c81affbf7fdebe7ffffffffe6ffb7c219ffc7ffffd5fcfeffe67fcf7befe4abff8fed72ceb7cbff7fafdfff2bfeff3f7f7e73fe7ddbefffd4ffa7d15bdfedff16afaffd095eae777ffff8e7ae93ffa2cb0bfdff9fdf23eefff04ce2fde13df70ffdffd46d7fbbee4dffbffd3b19eff0fe33fa4edeeee7fffff8f7fdefbffb8105eb41e5ebef77197bfe77ffffffffffbfffbfffffffff0c7ebfffffedc1ddffffff7fefff7d32211a55fddfffffdbbc7cfb7fffff7ffadff77bd79ffffffdcfff9ecff7ffffffbfffbf3f77fbfdffffffe000000002000200000000079c0a00000091f110000004008004166ef72d5011000001221c18240000040029004421430000001180030980400000020002060440201000000000000000100010000000003ce0500000048f8880000020040020b377a962808800000010e08000000020014802000a180000008c00184c02000000100010000201008000000797b79fb3fc3f7faf01430460ffddf84cfffd5dbb3dae03fcc3ee7447d6ebf3aff72ecbaefe0913f9593bdf53f477b45ffe3ffc7fece271f77981f0ffdff3811009bfdd47f6400000000037f07c60000003c40000000000000000000038000000000000000000000000000000b079800000f300600000000000000000007100400000c6000000007e1805f00101fdfffc0000000000000000000e30370000003c7c0f18003c00e301f80000000000000000001e2008000008001e0f3003c0788020000000000000000a30000000000000000000000000f1800078f801e30000000f3000000000000000000000000000079800000f03cc00000080000000000000000000000000000180030060000000000000000000000000000000000000000f3e00030000000001e00302c0c0000000000000000000000000000000007000001e00100000001e0008e22000000000000000000000000000000f000060400000241d2000000000000000000000063ffc00fddf00400003b67800fc0000000000000000000000001d97007fc0000000fdc0078000000000000000000000003dce00e000000718000000000000007271c000e70000000000e460038000000000000000000e8e0027000000003300000000000000000000c8000000000c0000000000000000005c10000806000000000820000c00000000000000000000004600004000000000200002000000000000000000000000000000000000000000000001e18000c2000000118005080000000000000250180000003000000000000000000400020000000000000000003de60078000000030100198000000000000030028c0000340000000000000000c00000000080000000000000000000000000000006fe01f18000000f1801e0000000000000e300dc00000f301c00000000000000000000000000000002c1e6000003cc018000000000000788020000046000000000001080cc0001880000000000000000000000000000001c01e003878000000007e1fe0000400fe19f0007e001f03fc000300fffffc0ffffc0000000000000000000000000000000001f10f0003f000f03f80000001ffff800000381fffc00f803ffbe000000fffe00000000000000000000000000000000000001e03ffc00f801ff1f8000003fff8000fe1ffe00ff3fff8000ff00fffffffffffffffffffffffffffff8ff87ff1e1ffffffffe07807fffeffc07983ffe07ff83f00ffff3fc00000fc0000ffffffffffffffffffffffffffffffffff83bc3fff03ffc3f01fffffff80001ffffff1f8000ffc1ff00107fffffc0007fffffffffffffffffffffffffffffffffffff87f000ffc1ff80381ffffff0001fffc078007fc030001fffc03fc4000fe00607ffffc03ffdfffffc0001e1efc003f9ffffff80001ffffbff0000087f81ffe00003fffcff000003f000000003c0cff019f87ffffff003fffffffffc000003fc0fff00007ffffffe00007fffffc000003ff07fc0001ffffff0001fffc000003f81ff803fffffffff80f7ffffffe000003df07fe00007fffffc0007fff000001ff00c0007fff00ffefdfc02fffe07c00ff0f081e0007fff878401e1f9807c00007807e001fffffffde01f80043f00fc00ffff0003ffffff7fff0bcc0379fde01f8000ff00fc00bfc47fffff00fc0003f01f801f8000001f007ffffffff003e0000107c00ffc0007fdf33fdff01f801ff01fe007c007c20f801ffffffff083e0000381f003fe0001fe7ffffff803fc0001fc7c03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8103fbf40e48019a8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done7 : Clear 7 :=
  closeAll m7 (separate_join a7_0.clear (separate_join a7_2.clear a7_4.clear))

/-! ### Residue 8 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_0 : Ticket 8 0 11547 :=
  ⟨340,
   0x11a5a9800018000180051148000c0200800000200006d081a001401088032008d080228b80a2002c834060000100000000002220409a2147802778e000800000406ace009b0100826834268085009ac3108d1360421c25cf0a1e09a0214026d05d22404489ba2344d80040000c902f226e88d136001000013686a20c045489144d91c405cf0a1224044bea26e88d13600100003250b489a6289bc224dd224dd57559134c5226d53641088a26e8daf09620011a6688046be20134c513786cada2698a44dab5c808f66c80817873100bf17740ae825caaa2604051136430f3850982eed2a8020088310610000022424814890ea00005c12405098a428049f10a0214062984b291a8880dd77500374717c5f57c40a6fa2aafd20435800537f48a00316f5176409ea8a6a80dc6476585,
   0x6ff200407570000000000000000000000000000000000000000000000000000000200021a20040000000000000008181,
   0x34196201fc1e47830001660c89002002100887b8021b480fb67edff18a8a08d7788f943601310104006c15c0434b1010040fc4b05554843fbb8c9ffffbfebfffbcfeffff5ffdc019b50000010108d805fffa79fc991719c10dced27dae7a86b1f7e39dd3410405600901800108000400483a84808c4bc881d84c054074c4083f6effcf6aded1f3bb0d1e8c47a13dcb29d6c857c0495c09f141838303528df0e054028418acee01020814253a3d3005aec7ee0a89c498975a41868055299887cbd240724000a11002042809500094904100020040080006804011800210000a00099040288107140001018042003509d210c04002d8200080308622810326e904a421052890008001c8724c88020020348022c2c15101afc3e6aa7c41f0b54698c376d5741476fc5be0db1951642ffeee479f8bf7e063088f8a1fcfc7e0bbdfe3c020a11010b80840207a1b050028058a48e014c2541303885211e0636c9090e0002d4050f02a3ffcb8281032e081170010288232ac1fcb462b1e861f00d11222bdea846069f344623088a4e6bc6708065df8984002900002c0010490800200020200002400045164081000028088420075c102c10103001488c4603c0108109cc600034098800514090a110205800005004409c2820696610005c010c2343100008041848ad40e7a48ac0110bc0013c800068000f2500a80a374400102be4265155f172f0631c09080a9db273ea94432674e6c2895831c90cf3f3c060eefc6548451c3d8b4b993826913ad118f7bb31a0efd657ac043765282172880012008001950488188a8a91039c8000a1cf81657817d001204180801950d647ef42aefeb06f1828003500080976c5fe9248154c65e089fffd1740754aff0bc51480da3e020c03688c04fecbf5a38c3a420fed1ffc0a7a1bb87d84a9076e7a0027803fafe4df2d022820805de60058871bef9ffabf339674200848fed07012880e00a150a080208482e400c24f85a849ff54e335ec60c7515f76570103da10efe3df49081a07c5071cd3dea84821d896081edca168406004daa19eff89cc8160a48c586f6b109c207,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_1 : Ticket 8 11547 11547 :=
  ⟨284,
   0x8511482364001004d2244329aa43640000335000001e40000dae3340001020f10c0110c0000486808de19428040001020234d5010a42811120125214d1499b049ba28b00cc0f24000862a0508a000000198800001020234d5010a42811dc14042ad288a420fa404288200122449c26e8da82a40ae8085e0fa4cd019cd41e236a9519b6951446d454dd374690112288a2c2340a03100155c0200004011ee40c0150515b6002000000000c64c00000010fa4090d944511234ab08083e4003d92007d13406b546d01620000b06400097fac98046b7d4512944d23489e142288a27c9fa04122200000596d18d7d5284053f0110c516f5312f57162baceee228903de8a23691a81d48922451cb4e9,
   0x31fa08103ff3017d9cc04000000008000000000180000000000100000000100000000002010302001304018641,
   0x5a0d69c78ca000040800398175413e84fc617da5aaddd0dfa28b3a8e09b29d620e9b8a512923fe5ac5db799188c0003001083e4400a0546028a094581020c4d61208028000422883919d00407496184d49d6094354b45e586459d661539f7587c73ae570208600e12092302049e127c40b45249e81091d0a54972d138710143cb95ce718e09ddb839f010500490020102255001400112901444e500c88000800a0602010141840463224e282000110083008000a430888e1a2be838aa04b692903064c403418c52a977f7fffffffffffdfffefef3fbb5fdb7e36f15f7433f9d7fff9fa88ffbfdb7ff3fcffffffddbfdff3000004001018004802e3c100811ae7f7edf76f0f82fca94896149e75cd5808c939de48b9dedfbcbef9299e7de83e770c90969fffba9fef404202010920220003010045460212102400021602070010920409b1910d351f0282242e806203062404000708e63002ef887d74deae34c003da78bbe89bf0000c059ffeb5f9ffffce2c85142dd13d78020207b60045af002066044f4c729d82f92f28029100bf63e221d31b3badcf92104e048b48639c9c107a74055635d8c921141eb581ba19c50125060429e94b3e5e35c8a84ade42b03512a2f14322ac5450222a249df26742fdfcdcfc81521151fc7c173fa5b6badc8c2004e0552f6f395d86c92324002200128040280c2400040100080101200810aa018ca81c00000181060820208c22002100c0200800004056040a0c9a002080202000e060010402000003114800238034800000220050262a00400802008060419000110108001054101b8142d42100e2290190466d8004883178122358443a7e13900105be15ee284d835d024126863010007272d646772800033007000ea10e5101010a74211a89b49a2485465207704a0b80441b5c274516821c89043bb8fd480603945ceafc4e66b9c2b5824c3e7ffa709939458175ed02f94dc0a6c0740f0893ec70681fe160ef3feee7a4aad19b47809de0cd1034895ba878d631fa2039f36f26d1ed03c80a6abc497df96dbffff5a5f7c3bc0800c378442088e02d0420712182658c910020c95fdf844abc0327bf926c7e445f17dfa213490542505009832d8a0e0d30569cda3c00eac40003a046c10100631f800768ff15840c341ca1074400a8974d131ba06f2a2c38a35044339b08800096d2e711d1b863895008001d3ec2d0ee9280404dbc3973800848531b12b5f79a1484f9541e2aead98928124801a001121e4408401a8a04109486881d39b351f803e4d70e00b100106e65e322ed7520e81500003d38401000001800030590000142c00c206048002824460810a898884000040d900000000002012006028201000089053c20501008c0200000318c012106861807001004019801c0c24440100112240f488401008c821c01006208a00082110600810009448d00a08aef0040118000041788362420a6003195645c064048548143c414730180d041a2402020200490008146c2d10807902a44803472c20401822801460206000c1200194f0000002a202abc002be08ddd42edc18e972bce958c00500023001090fa00464920220da00004600090ab3214e462008882dae29c03a0c0840b0434317f02c18036f9c0a802004801c12d0f44126f6a90460cb06880ca04a481b0183f3176006510e3820209168a592a6c80439e1300a012247884a73f2ab8ec946b879920f18a549fd164b320593c067a051cda05077f81834ecb1a552c40c2709f8dd33853de2717957bf72c96b957923e01c38c686cffe7beb13ddbf5ebb7be76fdf05d56fd2d31ef96060fdefc910d4985756020c09d0fe82351fa403d3bfa2b271fa978cd481b3da7f1043794044fdfdeff59be97f80a7fffbffa7fff0182fdede3577e07677f8ab9cd98fd676377dfd7eeb3a5b9a6d3409070efbe9c77170b038e7a766effffbf8fbfef5bd7f5d0c7fedbfca1413391dd2b025ffd428046ce000d3a398fdc43ca97f8803eff9fffe87f29005019c1e7b8ced00eea82e70c0bf67ac7c87b777e18bac050dca4c20d7020248f01a0007efdfc93fb6783f9bce3fff00dff94986fc3db6b1e16e9d39e543201eff607dc74b27c4eaa688dd60444f2b8008240c013bfbffbff83fdff7fdbeffd4fff59dab7b3fdffd88168200025ffffb39adff59323be774c6a000c5ffffcff1c102310170ff399e6d084f4c412feda12046741c2ffba4d1,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_2 : Ticket 8 23094 11547 :=
  ⟨258,
   0x61b203a45128800cd525c3407370236c0983b040aedfb6880956ee81981e480008442d5028450000000cc4090e1a039b8131ad40027380b26001acd61400e3e0014ad561c40033980ce6288da0567f0513741602eec6dd95a160da708dac1654c7400400000018000008000000419460180000094000440000000b4c000000001c14282c8bcc00003288000038200000e09a2a8800003400000c2004040000000001008000000019a400075158653740200000e080488b22009a26924000006688000010348ba288826a90d9000001e4000004d60046a9007e98f1,
   0x42fffe02140007bbd00001ffefff84800888c000002380037dfe000000000000000000014c00000020000000000000,
   0x66d36680008a400963effc2e95412d1258845ef0a4b622d9560080900440104228820000002620001440984c76c4880804f0cd108fc96061af866f248336fb97ccfa668793cc7e2ee8753e4ea18a3b24df2510a66d43c201813683893633288154968bcb1e6a2810d82800489a02421320618320582a2040c0925840014978971002a460258b780a8023eea1d0f97806d1d50381c518312c2c7c01bf01065e4070cc4081d129dc44900a81ccefdffb4affbba2f0efb3f2fffcffffffdfef177cfddffffffdfffafb5dfc77fff277fb7f7bffbbfdff8800400380effa5c24a1b814d0c943fff2a16f9a1400002029410200001f20606817eeba604468a20080040046a23d7682aec5f7e3ff8efbdf41f3cd022350207048788582f0774a41a179b554307c421de9171eda42e32edc8b1814ba7321b95a0a1e05e9a0e502a18a499f2926a7f3e130c0a81b9158008280015014400912001200006000011500800401040000100009000000902110002e00844a90030819020508052400010212000000088110409c0ad0012c13e64470c0da1800454bf91441648b2a150c22f2811a8e809d7001b4c3202000307100137191d0037c4219005820020022b0090c81823401803bebddab59176a4ffe2fd3be1b781fd03bfddbc3d7edbe0d1f77a4d691f29fd139af8f0ecbeb8edb8450ff8e05ebf7e2d702efe2231ffa0fcb2451ad6d4c000da44f91d418e20571782557cf71504017abfb524e22182a712c04c538a57f84961863023efd4eede3d8727a2b68880417800cb0343d9648c206d88d8314c98d36023e7ef7a2c92de02b20c6f776451fe4b5e0304a40162b823d80c715182be58e292615b867b0d52994819109208015216041049106b8342200008030201950141180000310220006c08a048408f71501230e0010a1220480c0c03c00410a0508c13544c0000200448e01b0a2a005a01018060300838080005808041058800918600600900200041180088784806800310831a0d680a261ca16410063e42aa6f298054021a0001b01008000920002a018004300a4a4f8040009f1a015e1b9015d1800dd0043c4fd83087d130a47b134536c2f7629ca781f8fdad02b0309034bb143d58375bd167e12a9b3bd39e8852425a061b03cbb90971701c021c22dd38e22a89d04e0ce80038c7e604de9b77fe897f0f04f880526b9ccf63032483f367dfdcd94caacd8cd60001600818800800009005400580682a7c830304eb79b20ffcfbee6dfaafeb0975ff77fde9471f615f03639fdeecc051de3ff0452fede1be42fc36f79b22ec3f00022022e1c573fde8f2055b30514fdd7d6f6cdeb1ebdfc6fbf3b9f608ecfdd003e981a0a26bd0102b8c025ff956605e83304f20a4f19fbace98b2afec037ffafe2d8040598ff200f96e466f80ee7efa75f37bf770656504007c902d8001618400013fff7c3f87f8efeefd1fa5c7a43c13f7e23f1d010518eca000087dffe51fc7a52c3ee0a81046473e1bc00d0041621eb8418191044103ff043a0d17320197ffd9800800b163c7103f4004e30904680008000001104029500c94a0035906805507085c76064f080100c08de7e1fe4014f9521d8dac683fe00cc791012d3b7e801679712926,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_3 : Ticket 8 34641 11548 :=
  ⟨185,
   0x2b480000b95011552406c972228209c2490480d9995e18340010271275ade5405e7324064d40030140030080006d00d201b44d6344d01f23eb04011000029696260901b332b1a2880c0e94a02029f9ea020086f76b8a0d00bcea48100374423962d068b76811fe03b7a8552a40c073c46d01cdde1584dd1b4914000050006000028a8001254000da01140549c201140001ea01c440500401100600806e90ac480dd4a501d14850492ec8aa6e9eb168345b1584023fc49,
   0x6f3fdc7f091fc6040880000000001c0000000b0086800000000d00000900,
   0x80002a0011b1bae7e4511201a473e7e8f19944f76b109f5ef6fc51a00ec12020101390070000241ca90ce455a88a007000ced868440814b65598c8011fc4725f96852816f17602b80dc01bb1be0ddd205a190342011636418ea51bde104995d84aa026f468fad09048414acd1d08c4771d4c0f100050433205eb2b0971e12b84f0138601200042400040400000001348020000000500050980000c01130089000024043812492010e02000100041646c0114416e9444ea030104a15125883c1a530ab12841801c130080b14754054f44fbc1502cf700c0168957513618056703854992410a0480210c1d570443804022bc057fc03005244010200541a1704b5ac4084041a0084a04601164245db18f5712d808040b97449120d053003000100e3d0042428c2080200860000802041860402410a48814028310002480004018070008000428180ec0024029700129500000800001210060094001b0800042800960427e14003100080000122500000039e0d7ffffbdffffffffffeffffffffffbbfffdff6fbf7feffffffffbffffddffefffd7f7ffe7fffffdffffffffff7f60000010001000984122883df2ebffdd90d33108068211ee4c1779ed267dff88c6f4af18485e9f43f79e386c000434220100010142a22510301100000000840123244038500480014412c87b51011ed086510f3ca0154b348c902084410484102a038800fb9457dbcfe7a6820415869dff2ad3ffcdb7bdd04a29ec6270b5ff800b21da9a509b6d0820135019ccbf0fa5f9352e403820bd02628adc51243213b09237dd60c2767f89c52d3d6b11a77d07e401e8588194893e67ddf977b16f400c18fc82efde078ff7956b4013900b18302faa41034454dac78681c22c44979eee4fb1ebebff43100c0980c660055491ab685ebc3199e208789cb74c04ebff9174d3f64dc8303504e20acc002008000c000c642c001a841409000607200240010080040203020088041081000c5118011400400040242701903419120263a800184000082014880212000180200001010000888800003112008000000001000042020a220e1000082200011080108480036008220240e6621371000a021b4745a172d814c82c289e205844800402240940006107c9004400214cc248298066712f3620522b194592080b0807078430652040019629185c0500e82402061e2101811050941080d0a2f5e967600817881920144082ed901cc2b837af9c886b0323bf1ce0737635f8116e7b0957f66b56e741a0a76a81c41c102c80d1a0eee8fd9fd7fa5c363603be3077fbf168ae4bd6cbc478d1bf7d1f9ee76cd97fabdaf3eb7ff65cac6a28f00ac0240ae8e0bb40a850f5a7fd83f8522fcce4cff09868eeac0cc3e51812b12544c762212cf9160c201a4b05731942801c6408c202509104053028f007ba1d3169d4110482e4e9f342c116a135c18490218e460edb47f235c0a17c51165c6035efd10bba402800a104000b1821020a20280813c04e850b257823cca001f428a1d8f94498305e9d91a2846e2f5104c5c3e3a5ca22c449110a0866088874c1030046220b760bc9c6092583427935ab540fdc1eecbe9d4834641c1956103d66b6ef85fffcf81e908f1142bdb08d80240040d90800408b0c09cdb4c00583627495ca582640d6d00adc484ca80c22c2050d4203024224908450048829040732d802e104922820010820009268102a006d0840615f0c016b0000a0038f0000007000100000010004e14509a0b9203d003206d48171d07921088c000003803660013048c7f74400626001985b00a4882018510f4001b00800002a9342ca00086c81020209a21100091405002187d206d56078220d0486501318005461a038841308440006021080e0060124c0028000d008024c0802da4040051a040a5028c0303009c6c0c0002ca419e02d48b20a941a24c8e001ef6cde5406124f08e5670180c3170856800244268403fdf80014223400bfd444580401ff8918d05c44d02ba3010bb1804010a467804004f6c00800011296c1d7c090d01fd3ea375c36e48080682494c3c1fe6017c017a38098203efd1d2051901b0c51475822754ad66be080020750040d69b05d4075ff4b8134bed2086687b7c38418e58f8c6f67dc3266b0ba98254f1f8705414d620b24148203015c40e02a0392f8004422e811ff9e03402b480102a50c248806e13bb4e5e3e3e8117e12a5f1f2fe5d15299b5a778171cefdd05f6f8ffb820dd187efe2215c08eb343ab5ff49afd01e3dc0befabc8bdff6ffa65fe96f3cfffd3dde9a6fdd968f9dfffc8ae37963e3c78836467ee038f9cf38942daf10329033eccbbeb80a6c2a89420dc10cc047fff2f7f9233fffaf878a41dd1dfdff6b0fbb9643f9e8fd15e57ffcf8fffacedc7f43d5da5b41425ad797fb7eef97ffafbe7c6fa5fdceb7f7ebf6f12728ff139f3ff802c3c3cf2f60a757f9ab7b9b6f5b7e6fe5be650fba146a8230843b3d803ffffdfa9ee1fe7b976efefffe7c6fe51833fdbfb7fe2cfbecfd570aefffe75fbee7f872e90d3792dd0e9fffdbf0b1f067302045e7d80ef6c29c01520b1cdb837ba218300ac03def8956fc629afff47940886ef9fe62993b79f12ff37cff8117ffdc7ddb723f7919deda239ffabe0bf1ffef7f67f8521bfa4ff9c2b317fd22fd33debfc3cf3ddbfc5f2b7f0ad572e331e3f197a42f56b7f006e0b3,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_4 : Ticket 8 46189 11547 :=
  ⟨260,
   0x62b811ee024b8da44800615483480058d84287440066a44670d01cdfed2264901e9fed0283d4d7d54d544850183c28489225694551100099e053d8005075001e02e3c6902000068aa4805140006000004c500009a0300002000000386000800000200000000000000000000340000000220a2415069008040804000000000092a04633441200000084500800334c01e48010c34157c011004695a020002317292908ee16a400d2669bc26a62a5040200000000054ca2fe8040000022c44400006688244d5a1564f9219192c602601ca00e226b8c1195756844010000008fd,
   0x7dfdfffffffffffffffe0082020000000000000000fb8202000000000000000104de7ffffffffffffffffe0eb6000000ee2c5efffffffffffffff008000004050020000000001804000000100,
   0x10040fdfb9260f5c3172788c789e3b05e7c086100044020108d48f0866706913db3ff4602039d15205951c74082123c5532119018505b987919000e410d061d641401a506dc8191c2708f1600480000010202440200018020000002841cc7089630c1d023170424e00001000003fb62d8a3f3a3ee7667111ff80004808041b820a27471803612e689099c0002400030328cf612e680a2899a24c306000020001801094088c84dc00004b4014080002300120060140800000000500121d01dc487e40c00864d84de040a3089123e0a788000008020001f7dbeefbbff95bfbfefe6dfb46f7cfffdffffefcfffbf3f7ffefffffffffff00000040000034081b85fbf6bd00348b806797f08fb518a76a702fee90280978ebfb7ffa66e00002020104000005c080400101024424830a032881e0423000054c10aa08188bdcfcfbdfc60a3bda7a22c2aa3651a3d5416009f0840050018004069b11122463d7e292570400521100a14c288c1078dfdec2a8a800204a2a422786192a0aa4ba895cbbe900000a162282c88295515144160a63560440621098210629090224c0000000800100622003080001101100905800000040900000909a09000800001020001080b0188810e40a005a040220a0002000101a586000b4805806131c575d528e20230109c25c0094800044dfad066441080820019f2298101080320480000af13e1006de80021140d33ff75b797b9ffbca35fdd95f79e25f21b49453e3e75efdfeffd02083f800431e110768b8191c0258137e80c47c00454f8a401760000029b2a1ca52bfda94a8211418cf1a596314a78a2e1bf2ef76dc551a1e020218708a1a27848cc01061636400bca784233b12401300344a25170442603236b533e4648528c60002842c11f4c203eca4a8a4f048001047815b1532206700210fd780209860025e2590043900810820900000911505005100801ce0840ec851108034e01045904016d10e050aa9450a001414c06000050c40233023008230600501d144038100530118048800340e02800010d0004000a240000832908240c01d428414036ac0085a5900210000420025e0096c018000081f70b0098057f0d3b8333bac19bccd3fd40f8572ccf4dd1b9b935ddf2fa160d14c7851ad9edc7df1296b52840b807f1013539ad26778ef3ce2f0f84a3e8c0a165fbd6f990347a0260000d002040012208800132bb1a60c0e44280a4645bc70592574001e474d30004e89b620608050c37e0a008c14677be4c1ff9b8b97fbc72c07700110bafc12c3f000020d4043fabffdee5fce736ffff83eec6411e71f1494298c2c9790800fe8207ef3741c0004bfc343a2e1c2d3d6ba1fdf43355bc5839e1ec159bf7a1b076329006443daed605d8fe09c92c75e20220c05c3af12dd0042009508033a86fdeaec46fe8401d57800841d6023e2030000000002000000002a06203402db1006c92402413c637b20e502cd2759a99ffb2edbe5081fda22bbb2ed309a002a3f9888206f2feef78812bf9fc80676e3fff56fccfc40f27febbc105779878866d2b86063a09f1c964111ff7ebc75c11755ffdffa21f7ff97dde417c,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_5 : Ticket 8 57736 11547 :=
  ⟨83,
   0x300e500711b4c1775a1110294b7762d014fc0de7df408039bc071b668aa68a2c700820000c0200011640f098200da26b1a2680f91f580000420098b4b12037191266a228f562d018dcc083988dd01e3168007af,
   0x49ff13600e06000cfff1c00b0ffe000000d000050,
   0x96b80000fa480e03e13e92600002004ea26a8046700c24ebfb307e28824863a0301563c435fae415a55422cc93bb2143e2db24a23285404309428242901c4c188082201520060e26090802040909021a3ea460024136c5310c7aa08d41b220301a91924479dd1091ffa2ff95f362b2671dc7edddf99915512c00dbffbc680291440ad11c508c1418fad94d8acc908c83f000c4e9d500146788b4addd7888f301a32b670c6440401003109eb14982482214040122060234fa20b8000420008380421048581a81480d4694c2c20040910127588204c0000e104885220b800be22859c93603e38662210112ba3a1849009e50f87307c0a758db03880602c4019cae081e07352a39a5dfe9bffffffffbff9ffef7cb7fff5fffffbfffeef7fffedff57bff8ffced9ef7ff57ff9dfffeffdfbeffbfffffefbfff37fffd7ffb000050041fef001042083fd90c672185bff0020441a0440000860cc40400001308084800a302e0100518139604dca99e5f33efdf00fb3f63c69fe108088b814fb858078e4c0d0505ee2015d52b10a700483a44dd7f35c8490ef777b3e844f7ce02f33ab0a4cd334aef1a80024824c063c400187663abdc1825ab5a7fcbc80000100a040201482010c10201200111000a80184000000082409002488040088280205004000805306228401604004200241080004140248200808903024204001008abe8e00e8020b1f0ab424110320d28a130214676d313bb8100683219dcaa8413c0480e022317040d8210221181012911dd08408aaa28518180604ccc0f2176d124fb9aaa8ebadbe28a200d23e17e57e7a7ab47ab64fcc7b7f21d5ff261bf6cb3fdf615dbfbff93f9c683e0865ebe45785e3975e7c6deedc9f5d68fed0dafc9fee1e7e79fef2954478ce9697828c8e05b013139bcaf5d43a3d48e8ee8804b3c5b4160ca62ba5ab670096c2260d0000783007c260c4491f10cc80c0ef2246a07e641e01c41b071e0e93c86f2848224162ca86f85714d7c0606280f910afa8117c90404bb95f26da85a3fc1e40051a2e661924ec03e24005a202033b5473b5581ca4989e317a419f4bc290003b0420004900210f081611841840804500621593012581a020070004015b000281824c08c95003a2028104991303201494030218807270b0ce014a00860cc2308102024829424a0002048390c1780e0381c40024600b05162c00c8004a0028004206e04600042e038069195c014c21414806604324006020a901f21580b3c03420c570a80440840d02070649012408a1900d02818a82a43105ac4039227e49f90a6c29da0811e505820034efaf3fbf054438f07f1c5aaf983507441fae9260029817c1cfd9c41dc05ec45289f205df98216c07903315ff00ef06ca3fc6231499e30f2d8ff9faa3e0f24f74eba049734c011f03510a68005b189c3d8a501fc05c043e82f500189951475d15c0a0b63dc3c2f40f45a70667d9daa55aa64be06748bf820b09b48318f1ba592f7c80a3ddf7ef3cd4f54425f7cb1268990fc03003999e2f3ef7cede0ebc7efef35a02dfff7fffec81d3f4ee9d9ea29c7fbcc3c30ce18c72fff02c76f52eab7e7f1f7417a23dde0eed577fc0f9a3da7fc795b608cbbfe1e93fc1e2b77e60f7b87f33e00032006c3a3040ad40dfffefdff0eff97a347ef7cffcb0d4f8df8ba09ec71b781a7d6f6e7d15b80026a3f32a5cc66800c85002020d4c00cde5d8360008ca4018cf84198c487d2fa6f7f82213ffbffd93879bcfdea97ddaaf27fff8ff021772eaffbe4b357971cbe321f77ff7ae7feafbd6dfffe85fe57ff7cffc21be4dbd9d6fd90fffefbff9dc05fe43c41a28108ffd5fffcbf7ebf79ac7ff14ffff1f4548c7f0bffada8d84df5e,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_6 : Ticket 8 69283 11547 :=
  ⟨54,
   0x76f8daee162c0118d0400528e30a7a0c7f801ae7440000010308a48888000013d127225268b8b1afe8805af0021dc04093b03b80299c013ff,
   0x5d638040c000008002,
   0x301000040814013effe1992c419701fb2426351f3c204d3fecef85110024100a8810d02841b5cc4980401c7853839711ee639c0e04c9017c77317f044d0380324142201ac9321241c2304107066164284d4010212804421fb5f762e414240d183e61b20210f540238483623cf38a60800c0c02000c800802a4000015020401800020cc8398000206883801c529ca4080281155c00004000820002102810644619a2213a04006f03e3ebdebf8cdee800028006d082ca02e1a65d463b7449e4f006b8aa4040f08c068040001400300402c0140110db30c328800480222d2bd8b02982389200001402240130800021188c22c71088400002008000000a0021400020184000000000040848294000200820081002818a00904100700000c20000040814cc016009000001900a560ee0148020469410c008c0246c0049f6fbeffffffffff7fffff3bfffffffffffffbf9fffff77dbf7efedf53fbfafbffefedfff7ffff5ff800000000005040009c8ffffad8790b1a4e40761470dccd1823dce1419ba962ddd5816ccbefcec8806400222803028149690584842510051122a0821c110000501012ebf625a0629f7a53fd10df606540d805c25d0a41b96ee808379b48a4846009040b084984918325e051252d45b0a801248660db534044d21ec894a1cc10008004006e28c242f635f5315f5886b0040084804446b0014f166c99873897ee00020a5d041271b82298101000411082e120400842110540800608608a00008cb14444440180008300c89200011010f021088601110004880080200440240840500020c18148606004081040000502a440c00851280085041b36080c777cb3028c0088298020897c31544384cc29a60c22030500d1c2be612246ad080613902241520984d782001401a010040490218040c00124510027095950010003eb5501ab018526e77370ffba7ee7defd2bb3a575effb8715ef74bfe3f9ef57f4eef75fff8f3e66dfdefe43ff2db737fade531e063c80303900e80b89c8b20f281838ad5df07bf180c3d3ebc662da27d5e27d17c6ee2e75e9e417ce208ab0c970b2da91e1d4dbcd4d11c3bf00415afb7ecb954614318ee8a2681bd5fe308f028e431b40880900200045a068056410205627b83d810229bc81a204a6050acaaa090ad9895a314d945c77aa1008d1400636416f963f230857fe75c42490e293384cd7b601e3d521438720462b10d630d9c04c0e00360080b49a8060060a2eb392182c6126eafa6090ea0565edc1c071914d0410f5186889188205822408430e0110080478000401cc000d00a042001234e0246005055b27001010149808a010a868c680225a0830024101851034090044600020428010c44e801b820202184002f13558903122902400aa8844d5c08ca010006b0640130280c00000019406800019a440e9808050e2e40a20365401042080002022800c285022081000000042821c0240a2620280003a8008000084528831221c0d40fda00ea524fedbf8a3efbeaf2032dca004701f4040483f8d81e01035b30dd8efc59ec084db39740232422800f8c3ec25a16df8c9c1039339c4b82014da7e8403e02650606ff3cbfc180fac9f4ca44246001c80384e273a8425e2b70f03e9ce725ce580c1b8015961600003120100384006e80b0bd406aba60304bfd3804d05db01a86251ca5d06100f1800826355644781465cb980d029a7e581946a48ddd10714c00cecfedef3f7fc7c6fdf9cf89b7153f78440362b25581e57f7d2eb75cbfc77e2f7bfdffcffcfcfbcffb3fdcbff6fff8fdbafffffefe7ddececffff03dffff7ff7fffff9ba5fff7fef7dffefbf2bd379edffcfbcfaf78feffe88e7cf9f7ebff191f737fbff8d9ca9ff7826013e57f3ef73aaffbffbd3b7eaffcfe22dfff53d36c09dbebcce899b3ebdbe9bc28b815500b4168ea5db41f944d43d627fd6777d7b7fff4b3f9fae88c40803ffd05d1f7f3e3b5fb6fe1c664c86945ae17aff77ffe1a7c0071adcb7fffbd6480c2b1fffff01b44d5bfddefcce7ad4c8387dbffdd9fec1b2e6beff62567e8fb7103eb7fdfc1ee97b0df7e9ffde1fc629a1f,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def t8_7 : Ticket 8 80830 11548 :=
  ⟨127,
   0xfa6d0f2601859d20c0008047365081caa30075422a260c2309826cc9b922813ca2ae8008d1f4c14040453000080000002385466c922800127a011595013ff516008a6c800044a820534040f5000201eac0a4fab84811de2bb589001426080181fcc9120593e5201a550000040813d0000a4a7b74838d0109c0ff703f1c083f,
   0x7e1a04200200000040020000000020000000,
   0x1250fcf2020800002316012281d1684427336a954461e22213bb2e2110eee491944c3dccbd55f7a7b2b52530d6d3ed4535026f726ec01c0320041c200014808a80000003a120a4221a05205406cc08182846c03b01255a4017080fa7e82c86e00c3c041d20040aceaca833a40090033a12509080cf09302a42603b362f0d3015020184d0044180240c045a70948e8e24201f21e098331b55448484cda9a12000383444000408c0082d00102a5400200001002341282020048083020180800a091c063004020300008000f434c048aca490900b001430100eaa3058605c41a7000080000e47b6084d67029201381aa0020105222b0e009819c600020002d081a0949c0240006c0054c0402fa00a639850009c000240002206402644d6440000840000002003e00182090440000004000000000006000c0400000c2e308204008040210020021080c2080c4800604004000000000408144a01010806503ffff7ffffffffefffebeff9fffcfffeffdbffffbfffffffffff5fbf7ffffbffff7f7d040080084001094541363bbff5bdcd430c684009b313fca32f84f9040d227bd7fd5ee8c7b98d5b84e13c0080000200014600220000140800800100410c30701b100102c6802400901010000182055b2d2100000487ee151159805a92441cac64040bb01640461602b29c01090e0c2c5450d50696f37ff9804087f37d707ca05d3f1ac19fffd67b5bffe7fe39e19fd8f80dffbcdffe84004b40400c09c30102540ae101894c898300004fa62567bf8d880c70248008bd2248bc28024a20104c6c0816b8175f8520c270489040d162adc275c3e94a590010082daf2c2840105014eef0407667d338684500a25c91c34cf9b48ad06e21944902c360d8c281845e00800c0627f3844c4c3d070e826b032113cd10572d83396eab77e01b80bb8ec383f20eaf50b10734c44008bc161544a0827254104891a04281f47746f25a00140ee64a22eddf68941a8020001081500000c04c009442c20000081080001a064094c000800085900201242020000000009000060124025800001010a00022006080e08800090803180000020314ce0000117201204204980080010038060100180004001184100020010900820800041009480400126141854840001001122021d0208000084b9fb8d2170801502000404900960502f28f993b8000000898119c0081834d3ac03221460b0001c00bc0087d0825054cc1c0021689000e034167108a14c96be30dc0818c3f3283602a240f521464a82fbe6019a25806ce0708040280032fd88039514d10a6e000470800491407716323805b8088040e225bcc1046d28913c3defd8ff8a32767f00040c9e0a184701d7fdd29b880400aa8ee3c988605ea60748923bb31781a4287480079ed8315bd024ee5e9118719853e354d8a2b11b57c66bd02dddc4d0a47f61ac86ce2fc57c869dffd6ffe465c3c8804f0801eae7b40eec3aacffbf083f9f80126f83f95edfd42740577f3d11f96fbefd53ddf4e13c478910810a004400000884001c5224208593bb080000e90b5388002858662b2bb276303400882854808212180128cc1cad5a5a0013e0044e4b502281892892bf00012a735c004a62f31238428a62b102045ad600090328004708016a2a980c3108617b53002cc90010fb009434edec200c00a404520639630f66f031c8bc54978e318000080004088c00581220941091010800004983d849882000d78a483069c38200ac284d80808e92201c1c0828302898203870103798015d95c17660081984363896088220f18d6004d873e203d8e8e40833e9800b2001a8ca0802992290a4a6080146001694830920b38025380d9b1983859000e27dc5c04c9a1430114158e421140400a002c42cd015000000004c410980082006200040134000790000028001260000e088001192000098081510a7400640488804000012100c0900020417900040180840010010a010000966c0084442024128048306703c02004244b998b420453480206ba00005b08700f1404000182081888c99b80004201406046800588800a10041c8c07da40020d255c5088278520040220240800805002000160948300330042902212a460008b004042214302004300c158000444176456ec2f048140c0905000881098c10280105240480a0000011000838438800886243a100002020604478df01a51a8ef4fad8140090469302710501000006710020d0208010000055a7851e7a08c1e60004185045802020decc2524df0a24065ae617803a4c40d400fdf7e820c018193660010140826028082a086229720101e06caea08ab88b8724ba970607d6692d15281092200783d2804012678c01007170016b75001f31a190500301efa0d720086d9016c07cb00219bf0000200aaae1dc860c300141842d120a3e800000003e00204214c01024089c16d80561e1a000d151a003cc1bc5593800703b9bef0180ea40283bded450060d2640e180080fa5390d605008b03f50e1a679e3cc301825e1272007010fc5c998880c00b3dc440dd6195fb8a7d29ff9ffbd5c7e27ff1a3cf4d7bff7effdd7f1abfbbf72c7bfeff03030fbfffa8f8b9803317e42e79eb77f578d703792ffe7e3014fe45eb27fd918b000384bc4345771f1f5dd5d13bfb3210d533c900a2adf76dc51e21e1bf7fb406cf2064686f1edfcf77fd9c3f9fecb1e5f9ffdfa9feb62dffc917fede7de80280005f516faaa41803e4dfbfee4359fdfef01517f9cc60017c85e0089effb37fe4f8467fcadcf231d542fe7e656341d9f2b8bdf8c998038fdbfd7d0b8bfbbfef3dfdbfefef984de4fe895c7fff7f63ebff9bf6e7f782315677fc27e7f9fcfdffc50af3e1e833dec75f37fff7b9fdab49313c16283f99d66262048878687c7ee61b5697b0d66debfefeaf83f67f99ffeffdf7ff9ffffff7f747e0271dff31ef94ffaffb939afcbb7ff67c0bf0e78f3ff6cbbfc35fdc773d1f3d7f9b38daffe57df8eeceffbfffbdbff1feffffdbdf6df3878f4af67317ffe73beb2d22c8eff87f1bf7bbf2068afff6effcafa477fb7ffe7,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a8_0 : RangeCert 8 0 11547 :=
  ⟨t8_0.piece, 4,
   0x41cd3691ef762b942010002c11008414228775e43c61df7bff254d0220118203bd1907d22cec8e000314c00000831030e00001e1e0016ee5a4506889610f81bfb2a690466277f53793effff353cfffff54bfeff12f6c1f07d4a00000000000000000000000000000000000000000000b000000000000000000803cb95269fbfbc1ffc3f8eefdf3c68313c1fdffc23a51873b99cdccdfbffef6ff9d7fffdb77fc2fd2a9408307cf03478c071d0c2b608210801500040340418360d18202824151128619fe61cacf46698e3e2ace6497c2262481652c322c20a8a82454d60831802390d4c20800010901052100100074062051a61c80337f5b0d3cbc9bc46049590fce845018523296dfa7c530bbf601b25cd808ac7e69f53288059a851f48e02157fc73fed0cc62ff1d3af9ca83b8077ba014989410940ae28611002af3f89fc986007105b0000006c008000c145000000000004000000000000000800000000000000000000000000000000000000000040000000000000000000000000007df1000c00200200000000000000000000000041dfde2859ffa053d62180f8a1026dc00106000a7dcef743f7f5bf3fcfe4eba0543800203621ffbfdd8c414a59bf4643288fffdbfffff021ea000569c200815c8ec880205889b4a6f231c9a32db76423f2fb0fe16c7e1c7565d3877ff804fc4800d1344d40000535a08242a7de9f7b040007e7e00067e0606024008000940000000a220a48400030020ea2bfbcf9aff9fbdf2687759d21c08c2827020011009011840323088625ef7fed2afb67f79baf87c0841c657319d21ff0639640000000001008008400000001808000281000800a14038020800001025140c01440b2d2409020003080010018c11a001f3de34db3902a0402338a02667a204012cf485d4851e657c94ee86c363ac8280140200c1ac8d781452a6b4afffbd7ffc3663bf4baef39ffa0f0ffef7c39cffddc7babb0cab5ec9f8b6f339ad8dc3559f6506c3883f1cf9c4ba85feb79ef30da7fc3abd823bee3047733e0010ee4e1c26e0002ca803ebf0a9d40b0bc35a6688030434bc13c418ee800286318742006c18a53823203866695939c4cd495403c450e849008d1d4821c0ac1c10c422410bdcd4db25eec3ac2500800140103028c228024000005c00621004050c875300840924c40501008408a0047ab008012020010dc801123909ba08401a23241784ca0818858ba014000584200814b02000fa0241871a4925a0800000008000456920c20003a4900ba4200049a2194100012e8bafef8b8a2190bf12764b5fa70570c82242ac8630e844415408010d6b41955340840d20da0a800043a342860c14fab6700191b5efaf6ac010820e663ecb98dcd83bf97243ff30a01bd7b9da718defad33b061a8e87024083f030883e9ed9aad79815f3dbcff08100e6ef785e5e000fcc08003f8f3c6401c6400200089bfc85d057f13cbff189e5a0d8000075ebf4abe44027bb0898e45a9f3d4a6b808ac600a1ffbfffff981fc6f57d4bf9e06d18ebe9f765fffbffe3e73bf900f9f5ffc6811edf60cdf67edfce3e7bde8fcffdfef7279fffd7e3df7afddff7f2aa0e65e263f23f648ef61c76cb7dff333bffc70760a9e567da9777d37ffcf81ab28a053f1bfa171140273071ad6efb39eecf47f904e25f16f4ca6cbdff6beebfe51dafeef6cd7d21dbd66580a3376d3fae644a8fd73204ff2736df0000300402000000000872744322180000000000000000000000000200000000000000000000000000000b000000000019000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000840190000187780015e000020000000040000a00000000000020000020000442f2ffdb000000000007380000000000000000000000000000000b000611c7ffc00000000679c000000000000000000000000010000d8009823afbda000000001e79037fff3c41fff500000033df89f3dffc7afff9ffcbffffefff97effefc1e868012001bcfdfffdc0100002eba5e7fff3fffeff2ffffffe7fa7efc371c00001fe7fff800000009a6cbcf7fe7fffbfcbffff7f9f93fbb06e28212007f3fffe0003e40bfde230ffacbffffe6103b061001c2800b48ca0cbe3fbfd41f1b8ce00240005ff21810fde6902fffe8a2d0c0006000084289fe5ff4052f8e600e0007f00c0dec2037fffb2c9a18400c000218a27f1ffd018be15c01c100bfc0600f75202506b34e7a885d5a07e3b308078336f9648afb8a9d58a0a02aba206a97f9fe3c7bd3790633813fb7a91e345129e7fff2fffd575100501614049ef3fbfdfd6802790befe48f8d96450cdbee5cbf51d4405007840926de7f3f5bab6011d85d6fffbff3c9d7ffffefddffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffbfffffffffcfffffffffffffdfbffffffff76ffe619998000000000a0cc000211ff621810642b396e78d67ffd082f7c00040080000080163444004d4400b856acbf89acbe1171042fa0442f80c43499298c99233606d4f043d4f0800c0ca08b0ca21973942302c4230410120080008c190020101d00250280407c02704161800289550320101841f40f0044400e4dbfbeffcd4eda0008030041e900a00c000c0c32dfef0042d80328130500a00ea00c18043de4de6f478c8701080308019c07200c000c1920800101600088000800000800004100030000800008100033b0449111f16c00fa9a088001099080c10007481099001910407809d038f0f03c61550dc079cf725f743c52186c400140000000043800000020000020000004008000001000004000000008000000000048800000100032ed000000a00001ec110474800801428800a108482500310c0100a508051e2020000100038ed000000a00001ec1208e9001000428800a1082419400610c0000a5080a86a102975100dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000400000000000000000004000010000000000004000000000000000000000000000000000080000000000000000000100000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a8_1 : RangeCert 8 11547 11547 :=
  ⟨t8_1.piece, 4,
   0xcd540e2d043b0528dc420f91d4b26b30040200201401d800b60001e05c948029feb02fb01002234005018900051e6932994085002120040480200120800801036082080003174d13f9dfd2194e365b4aed0a6f604ffa4a7779bbf75cfbcaddf68df3ffffff6ffde8b15e58c9fdade9b7cc7dfd4beef77000000000000000000000000000000000000000000000000000000000000000000000200002cbbfdd5ed31bffc7a6cc34fd7fbd26884000486103085b26f251728ca36e517efb3fffdfe0ff853806445183c80187c07f9e1e1cf16fe77b004fd88377404f98300006600800000030413012005ff3c858cb7fb45f2006321d8c8804054064720800000003ca9e5808744a20982380e0112030c0400006095e4f6f7f7f975df3a975fba5c0aa77bbe256f8f75e375ff7db2f92300179670300310168de1397a00155c2e80f5a6947a5c03fd00b7ead1fbd028d9eafcd7c83e0d7c80efdf5004cb464a70d08f4c759a0143a42f184887eafc00000000000000000000000e30904fc5f804006082022400207008028010c0010000001123800000000008010200000000000000000000800410008081041180800000100800200802b07bd0ff0300120000024000041000000010010b802b07fb5ffbfb60007e1380508420f802100b8ffed801ffdbfff9ba3fb42100c5ffc00141fffa004048f53989f016ffbfcc066279f02658df9612a2a01f76528102fe975e2cfebc9f7e22070670de912609d85301b8c268c52058122c0200331c90c62a580000463b261c4db8008004a4080116c1814ca53850a019af8c4098a986f3ffaff8ffbbf3e2bc0000943fc47826e5f747a23f77c200000902106000008000000047b180232000002208490500002015efffa0aafaadff7b6fefffffb9cb26d9b80a043b2e99bcf6a00d6e3602082a5ae9996eaa919a00d4d599b3120fa060880550095d2a3086ef828a00a82303a0ee65d000e77303b8af8e7b8efdf610ff15c0900000068018031b03690002082f100a14208209140904002a4754a2d67469420e41aa482d00040409204f2096e0d08014210282001a0000010750083004448024d402050c45e150620858110c20a24cf9f184b825105d02200cc538180c0121ef9ccad71ed985a1bbce3aac84321b3709ac533c59b1613930003c0843c092a134906fc7dec4c69a8c0bda127b857e27c2e7846f5cd6e3ef2c0dc080047ba5b8354af9ac94188788179b1e782e0ec7e40bd1b11b1e7e047a13c201c25d0a3905fe87ceea377dde1ef7e0f17f56f5deedf88f7e443028a30f3206c9a1905460088489c41203ac401e5421d18068875cf85c6c7ff0a985ee7e85c404006239a98a1522bc22156813ba8c9ea40c381a2d89cc38f86c7e4cc17346f82057588a3a0c4011914b2ff841ac0b4003ba4a8304a798c9418063a45a262610a04470d225a201a5c66d056a00ea400900e84c4fcb3c7ea3473d8c420a8f000001094042a0a32870012448000d0003144000428dc80a0045f060068a07030022814c001a200101018722a0c00201800801c00204c0040008000002008000004800002c100000b1001528030d54006188428100200098044021000140040020008001304023104102f010047a00100290442050800100302421000808000932840110a803200684100003022100184000048302122381744c0064e1f020623241f600a98f4c0885487e23de88f4a007304084cbf25206101390a424cf805006204821881052220806204609021cc304184c11014b66af7b6dbae6bff4318904972043fa1012404849c03029129e26bc220d99c9598f84e149e4c91453316df831efb7809fd71ac1206e83e07db8f9ff77a35f84397ae09fcd36120de207fff56f6bf22096d438407d79eef31f9027fff1f967f9ee420118017edc4410bf000bbf7b67efe3113ffff3f3e45411bffdcfffc516c19843ff1bfffbf9ed7b2f40067ef548b0000fdf0ffffef1ed6c037ffe3dffffd7dfe817793a39db2f98393ffbcbf9fffff37bb7edb62fa820ddfb77dcfc79ff6fb77fe77c7ff7d6df7efe3e6fe17767b743a9bbef5fed5dffdf80bd2ffdcdff7b3debabdbffd5eea085a7ae108dcf1def5cd7c0007ffffdcbf6ddffffbe1befc9f9f2c99ebff7ffe7ffb9ddf67072fffff7ff5fffffe7cfa7ffbc2e333685fc97405227df5264bd01b457d6e81057325e805a2bea74082b64fffdccc8cab2577c8000000000040000010301000000004070000000000002007ebe00a20000f9540020000000000000000000000000401000000000004000700000000000000000000000000001001f38000000002200014e0000000000000000000000000000000300000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000810000082800000000000000018000000906500b300000000400000000000000000000fbc0fda6400c00506e0c5e00000000000000000000000000775feff4030073c6d85afc0000000c000000000000004010f743e53203226247e00edfbfc33077ffffeff9fff783fffffffe7fbc00000966ffcffe3e404e858bfffffff3fff8b7ffffffe3f60000402ff1fe00e402940817ffffcfe7ffd10ffffffec7ac00004b37f17606e001c481bfcc5e20021f79180d26f000000c3e1f6243f01004000a9a391f2811d0001e7f7033ed200001bbf5e08a0000000bf8c39272500fa0003efa6064dbc0000397e1d08bc080200aa1e381f900096dd6f88007821b81cbafc000732f4bb146ffff29809f958bcdfac4a7518786422331d4f1c66516cb2dfffbfdfde0131e7fd55ffe800f0416066faf800cc9a9ba4dfff94c05e5776ebfeac759dd80fa5ffffffffffbfffffffffffdffffffbfffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffff77dcc0308901009000225cb2240ff690008134fc695240c00108224130904c8b07ba40134004d00fbddef12ec0e7b039a3cedb40934c24d303c0ae3505f4d17d140fc504020a040000400000401000020110403ba8b3ea37c085406d00ce036804cfe5a3c05458fd786480f2fdf84d4600000002000000004000000000020001000000800000000003900008601900030002008040100008400a80408001100000b0000002980000838064000c0008020100400021002a01020001100000b000000290000040fffc00000cf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c04c000804000000000000000000000000000000000000000000000000c0480000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a8_2 : RangeCert 8 23094 23095 :=
  ⟨(joinPieces t8_2.piece t8_3.piece), 4,
   0x1427f0f95080b803060420000cc008fac488f9f810100451a87d838809004418446a801c6120100479f82da5966e853bb9a743a69e7f8f85d9fc73fffe7cea6ffebbbddbcfc00000000000000000000000000000000000000010002000407ffffddfe2ff85f002000c036006c16ab8fef377cb6fc407f9fffbfe7ff9fffe35a0014ecb2c2a588140a07fc0da3f00802472d90985800d802000dc82a1016800e0688103441602409200f04e6edc429a100f0840e8302880033190c71030000585940890200ec44988a08220089f8868040103005020621e3e2d7edc34d5fd00b8208436cbd0347eebfefa3d9a5c0e48a3fab3bf970f61f74dd8224e9f3fd759fbbffbb0119fdcbc0201ebd79b87700703ab806b80200207a7d20000020400005000000a00000000000000000000000000000020000000000000000000240000000001080000000000000000400000018c5ee4400ff5207e006800d7bf843c47e3fc44f2e03ce04208003f1f11bbaf0ce9d9f8c1ff7e94603389788698d06e564f0097dbb7181d773dffea6b9e60de080eb01f66cc8025549810c501d600080003e40a123e00410000728ac8a51b9600c004943059e3678fede86fe330066dc0000042234fe60086021f3d36424061e9e297940842000c80008008020000080000038800084808900105020040d0700088a44037408900021d42001a4007def7d64d8d98ffeeeb77d997eedff1de9ddedc95be922bd24ba1c1d2150f58003a4a22289cc3016af646909ea510ca4c1b199cecf741d2f6c014e0500663fac9ec7a2800080a54914d496ca9008cf54a40fc3320e80db5a824d8f985ecf417dd086eea821de0d2ab905e6b6b5aa864000d8241f60592c6201961ad3abe8d7e3830208d20200409018a4000b80e11708c000000100903500100080840044603481a200018104000201606204602401080130100000400001608e050c0000804d0822849018420000422403000080041096000801410000120b00200001826102800000c80414a0100100000071483a829e14fe4c6df21e00c40400000cda070700090c912f848e46202438c0cea08818104043408a000c0ac640834080440c0030120002a507807030a408b0421deaa7bf68ff24f75398e51a1613f0281ef822309f38200ee5d02603623c0db2651069821dc43911900321d91181ef9b71125cf3accf9d369bdc19e4bc182de2e03077ef0387c38af6013f2aebe2c15c25135faefba65137e15eeb663930412b7e7fdfefffd66f91be8d1ffe026af7e5ecb1f13e4da7f55dcd45fb77ba03db7d14ff6dff10e1562626e97016e78d577d9dcbfe80527c73267458637dee5f1e33e29bc714c6fc4e37c8e70ff68c828000d85827fe37963100dabf4cdf0a870003badedb3201f6559f5ac9c9100169d31a76935682b991c2318d10031861428013a13104aa40c640ab873d8200b1402d944ce0861f3001770084a22e1f09c401553c27c0e1832b00409a48c7dd4caae063f103c187880008210225360604196b82ca60541100432a1de9010b2160162907a42414cd531d898914981281e6010ae0219200c542470660909ac4305ea4b6486308676b6476bc4ed0e939004a6402800d153188a41c5c2206141b9454c0284482180a96862b5c850040a087006a0e000c22780000800200e0404201028060145004804208810c000050218458285104108b050862281850200f88221008e0281040000019108c0003000919a0a01901c24708e600112c04885042416048e230400001857c214c42206891089f2c04048230501aaf024200680800300880c888803010000111101013001900002200ecae5014160051453a82a19102154004008c800002922000020041901282001300011a1420005282100a0008848cc20039f409809420620469558104049000280a0809202a500051508024102002100898805605000201a55410009008080204580c401580c1051a0c00146e016d801e3711cda09c8d289230596cc7b2d0c18b019c85dc2c56ab2b14c1f974594806e7e6b16204401f664156204646628002044a8b407a6080dd93363101089003e4e64000b0323d8c2401260dc1ae13c1280a1463b1512681a683099eb0011f9b8800762024901a0a0041c44a7669f400de91a2e7c03e074992079001469451ec82ca1cb81acef6871cdf1d7b371794d46f68b62e693f0c322047ee7f538e693f04ba43021f605f413d07fa4098e73727e94c030480a38355e159229d57f72aeb482604065102d810903914242f349ba46001900a3df7ffffffbffffe3f81ff7811f541f9f7ddff1cfff3f01bfffe6ffc5ff8c021f0defe6827f875fffb7fbdeaff807bbfff72011fb78fbfff83dffdfbff47d16e10283fef9f2ddbee35df07bfeefefeffffeffef7fffefff7fff7bffff67b7f3fbeeffc9871fffffd0015f9eefb7effff7bf1f947d8fbeffffe3ef7fffbe8bf7fefdf59fc5fffffdf35bcb7df82d07fffeb7d9bedfdfffffdffbfffcfafffa7fffff65ffeffffdbcfdfb2ffc86b8f71fe9cafcbc20035723ff5f7dbff3d9ef7f93fbf6ff87bf1bc57f973ff23efbe3c2dabf9ed716fba2d5c3e33bff22f7de7c5a04e7e7cfaf87a4e264d287d63ffce9e0d2c899fefbe9e5ece4d6443d9e1183fde83fffff99e7dffbf46fdbf77c7f9fdef71fefbd1bbbb247fff07ffff3d4efb61e9bf5fffdcbfc3ef7fffc0fffff9fc3fbf7f07efdefbbdfdeecffff4fdfb2ff90613abf9bfff00df3d8a80c800001bc7b1501900039ffff6a03260380000000000000000000000780080000000001e0000800000000000080003a080300001d0004000000000000004f0000000fc00000000000000000000000000007140000000000000a00000000100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000100000000000000000000000000000000000000000001200000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000001e020000000000000000000000000000000000f0002000000000000000000000704000000000000000000001e3fc381c2890712c0030780041900000002000000000070010000004000000000000000000000000078fe103ff801c0f007d9c8226fff0000000000000000000000000000000000000000000000000f1fc20681001090007020040afff0000000000000000000000000000003800fffffbffc002dfdfffe7e000001e3d70f8ec3ffc007ffbe000000000103c007f038ffeff01ffbfe7ffffffe7ff0006ffdfffa7800003c0073e3f0fb80037d980000000062a401fc0ffffffa07fff9ffffffcffe000cffbfff0f00000783ee7e763f7881ffb740000000000a0003f03f9fffc03fffcffff8ff1000d441dffd2020906821c03c60400600110018f80000267fffffffefc3ff80fc7001007e00401810080318bd7ff900201c988701ec0000c00700d82600d490007ffff9d5bfe03f0000001f80006003026b102fff2004030700e03d800018088c0b07c008950007ffffff5fffc0fc020001fc00030202f1b2f072cbe61cd20658e985e3fffe1828f1f0d01f7ff807fdf801ff07defc0ff80fc009487fe1c00680f861cf9438739f825825878fffc3ff8c7c0017bffcb2dffff827e09d58fe03f8ffff2df8e18a8fc81972ff0e73004b0df1f1fff87c118f86c1ef7e017ebfff803f83f5f3fc0fe3c1383fc708101e0e5c3f757bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffd87fda0204e5cb58b15ab59f3f860d0001183021000054000000800001f0f3881642210520900217f6fb43abcbdc58e5dcb6da838255e1891070c822b02b512032d21809323442026f520068e9bd004001200004204c0000a4923f6a45fe82d24018024808818a530910e71031d8d83813ea1cc2bb208004aeb66ba570000000600000000000030000000000000000000000000009000000000000000000000008000000000003080100003000400080000000010800009000000000020080030000001c04000400040000003160020a80c400e30040000c000000200000000040000048000000000180200060000000c040004000c0000003160020a80c40063fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000100000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000200000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a8_4 : RangeCert 8 46189 23094 :=
  ⟨(joinPieces t8_4.piece t8_5.piece), 4,
   0x6ca6bb77d0001e023c8d40436891063095c0011100631a6d2fa00281a62a031944188109841400052ceaa3b00b958406bfe6fd6b9f5e95f776b00000000000000000000013b8000a082110404054403e94442feec1faeeb829200350008653af7f7dc72a100100003dbdb9348000f4214ee041f5772f5cd700740a25c000920000000000000280d302840101848a2fff3cfd7bf27f7b75d810cb824201019638389924315b503ecbbf5fffffcfbcf37ea54ca02f4db19d503f59874090000c628040a678b4040200860003301cc4008b001000511c8004005010080005020220000050000000120324a00040000c0000402000002010a002804f000000000200000c000142908200054488000069088a28f21f9010112c21d855f0a204c10a7008c48e898701a4eabc5c00c48e8d007001e6e80400092500f102142b300117137ca5f14de40dac2021d05561079480871611410cb810a4287178efb1dc167e223b3feffdd29384c5bb91e19ffffcbe1e1fffc3f8790ffffe7ff3fff719697ffdff7fd7ffbe7b55ffdfd5dffb7ff76bffbbffcbd7fadfd33fe44df3fdfe3bdde5ff04df3d13571bc34f859f88120abc10f089b3d4e00175d5958e02ad58ce380175d59c48714163bb6c481d4fb908d6d76ee06acc01e827b0010f4045782a3a022a25a821e0299a87c9649d409e0267b83a4f0088bb0e75c298700101422f0082012024300809024540240120227039c10f41a670204e1b206523108032a54679c9e7995c503be03ff081df8d10d075cf1b086f741a86075ce071221000609a28044134040c18a107002511114e000104000b00001048000212050c000024004694180000800212086000006960608061c8010800e40008000208040001b04a82140840840107c3500202430c104059c094000681c000d81502010a2c63013030c7a63000061c5830240a00b606c862273020089448441203b9088af0811404202c01ee432270201128a1522109a0f0982e6799405e33c023073e80e896883f0141830308b01408408520a80009000010840d4010000a0220a80048200616900c3ee5f640c3b85084024080c1c3214c212698001141a9e088968370ea022865e690159019e029011c02a491690d320e474113a69afe08e23a60c8e03e8ed87e99742d0162331ca1d91ecfb33d05c5451c1ce03dc7eccb42c1446638866a9fffffff7130796dc19e1f100461f7bf96f8fa081fef7f7f13fd04ffd822ff9ef3ffeef30effbc6577ffbb7f9ffaff3ffbff7f9fffb62fffbee7e3f4ffcfb3ffe7fffeff1ffc7fcdfffbf765fbbffede69ccdbf5bfbf9fffdbdd7effffcfffdfbe39fffe7dda280f9dfdffffbf7343ffbf5cfed8e3cfefffb868f67e9efb8d1d9fdff57dffbfb77f3ff4be027effbb9ff3f1d6ffffbbcffa3e14efffeefe7ff5fbfbffffffee7fedd9f7bbcfffffffffcfd3fddf3ffdf79ffffbfffffffbbfe3fdffffdc0200001c0200001eb8acfe0000000000000080000000000000010000000000000000080800001f6005fb8000000000008200000010000000000000000000000000002000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000000004000008000000000000000040000010000000000000000049bcaf9f04409c51c600206000000000000400000000000000007732e3f0770461fa007e11ffffffffffffffff8000000000000000000000000ee05f3e0400c41f8007f08bfffffffffffffffe0000000000000000000000000180d400006fc8e3807ff560000000e01f86ffc1ffffffff80ffe0134000623ae3801fe02b8000000000000000000002a03e1f81fffbfff00ffc03e800067f8e3801fe015d0000000000000000000000407c3f03fff7ffe01ffb4401060fa00402238004b8ffffffc3f81e4007800000402fc0008811c0e0011128583c94f80000000000000007ffff47f0780f80010081fc0011020c1e001032878384a760000000000000000fffffcfe0f01f00020003f80178003e7ff903f68ffc1e69c07dfff1fe07801fe300000ff4d00102078ff9dc724dff505dc1fffffffffffffffe0effd5fe1e15ed81701f9b7020407cff98076cdff016ee37fffffffffffffffc0dfffbf83c0bd800807f36006aa7fffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffefffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffc20824934d35965e78a69a8a30c30080481c890c3912196208d2b01dc5601bf1fe0a9903593206ab118412a4a1254940361403b801877003628613a4582069f00444100c031120100c03131fddd74708a3741c0d8b21500838cb2150083ba23fd335b450ed39f759bc38e78000000000010000480000000000000000020c000000001300000004024009002200000783800000000000000000000000000700038158fa0310000007e00c00008048010008800001e0e000000000000000000000000000700038158fa0310000007e008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def a8_6 : RangeCert 8 69283 23095 :=
  ⟨(joinPieces t8_6.piece t8_7.piece), 3,
   0x3fa60c0d285db3cdfc677966ffde0000000000000000100460fb9ff1437f9b803374401000807260c0400dfa3664f7b73e076f6a5521edb6c2743b7b0c24e1bdfffecb6c2160500000000004200002c00000a42428086020706ffff814b4bc285abcead90ae21111087100e8d6a580000000004220000424d4ca6662800296475eeb7e04060f438da34008290100941403101781908000011040408101020409204400808a0104020922108200089001040604800200100000c000000020000010000006d5b6a00088000600644019820e10000022002100004002002463c1c06c0181300000802830318801889b2021046400403630702f4caadbb4ff1fd7ef6bbbafddf6dd6fbf681a7334a338c2680e943f8fffd7fecdffcfffdffffbfefffdffefb78b083a011ee107460d8038f01c80b244218b4d8f1022086e200a180c07c017806ff877d0748079535b713597c81ea9a5d914900037b248c183b03d1e1eb8fa118cc092866080053a00a30124014045140cf339182e040198690c024608404c320c4a9048004e083026a09824418400448030107501cd8c0858035151042ddb1eb18216f4a00a18aa02444a58e00801010a004300000900040d800a0800b082000090000025a000000a22030a0c280896022dcc2106041acd4800001902227d21a8030101c08b7e861082000301117ea184410280a46ee7941808f41c2259342bba4a7db8e081731858651c9ec50c68c92e6206352eec992acc6842949de145b408238c897e119083751c310503032839bfe4a719ee890719fd6180dd79801865b3798060c1b2d30198604009d13da4d691b698084a4ef25d85860821289cf25760dfef7fdfdbeafad1968c7f8faf797de5dbfff4fffec7ffeef7effff5fffbffffeec727bfbff7f7fe5fff7bf7ffdffbfff9fff6fbfefff7f9ffff7ffff777fd5fffffff6ff7ef7dffddffdffdebffff7dff1fffffdfb39ffddda2bea3ebf7ff3da97edf7d7ff6ed17ec7efa7efc8f9ffaeeffd5afffc3fbfefd77f5effaeffefea77e5fffaebff5efffbfa1f800000000000000100080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000307818317000000000000000000000000006018bc000000000000000000000000418062e7c00081f1f01ffcffb00ffcff000bf0e0000073a20084670ffe7fc0ff3f003c5e00001d0800119c3ff9ff03fcfc00f07800007466effcf8381f800c009fc01c0dffd09c4f87e60005fdae61c006007c0335ff3686f9fe0017feb987001801f00c07fc9e1be7f80023f7f4e0608e00106d8700b3c83f4bf0c1fff8c5ddf738e9700e1a381c287cab0c1ffe2f77fce226002068c073e1f3b8307ff8b9cbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ba057ef8001a08040b078e0f86a1508c4e09249683c2914890023200046400283100844201088cfb5471b2a8e36400d55024aaa04900604400208800544205a0d1ba0000211000000844370c7777b1b42088719188221c647f17b6cad8eb0f5fc0000000040000000000000000000002000000001500501a5628000008480c404308c001400197020480280d2b1400000424062021846000a000cb81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 120000000 in
def m8 : Margin 8 :=
  ⟨3,
   0x61cf614c29ac2182828010010000400004009210000000800300017202100041c0824c94a8410d4935004da8c2e1575af3efdf8fefcfb7faf27bff75ffdd3b3a8b04018442cc315856e68249469455840c334800aec826b808e91218a9189c3c30d0edf985145c10007c71228000302142024ab2c90c2904016308202101d452fa52b018580a08910802102a020054a0888a6c12080084c0149840a28620104000002001aa587032088130608014a8822906023040008001008ca840188a44dc220080a31025f099e082288002190a4010395fffefc17aafffddcebf7ffae69b51ae7df3f75357fedfd3faae1e8edfd2cacdf34af63d53bdfffbc7c138fdfae7ff39f4777e2f83fc677fbafbd31edf6b870a03ee07b7bacffefffefb7cceafd7ffbfff73f9bafde0a2fdd057ffffae77ed8f13efb6fbfffff36a000d88a0d0543d82c7b38c7bbd2f86e7f4eaf9a0a49c3620856782aa9938b7bbf26f9be1eff5ea78ec80f2608f9f10fae7e7ec6ffe72576fddf9f6faabd5fe5d5ebb98fff9fd2ae7b37b177aefba387fe1e7c15c39e593063b3d1f9e3bbbbfe4aeca7ff3c7422d4409d511020735841bffd9dc9c564bcfabecb9bffc6649d101974718355eebbf1a2bc9aa5f5cff6200bef0c56652d9b6c7ffd5ddffeeab73ffa42830fb588a209dd7fac63f55eccd013f3aba81fc0150a63d7fdefcddc520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294800000000000010000001000040001040801000840000d0000000000000000016b7d78337be19e7c7ef91fc1fd7bffdee29748fbf407bdf2ffff8373fff7f49e4d0a4a9ffec4bf7182d90ff22f83e14a243bf5fe9687bd6300b0ccfc9cd13d3ff9b000a20060a2a22a2807e020307204204a9040904006010000008241928154408062008802106c0001809200000007c0098249282142040c01a4a204204120a110000140322400064242000008000001e8e00198189c540c4e189514012a8082089190caa80a88215104081880841020200000400083920c9206cabb16c9241c90021259040448122432a8026b8001da05ac7c08081000026600400f91bfb79f862bcc11fff1c2e20984f19f003411f899f96808002a025e88a29010201008000ca00e006080520000126d00810220411004a0009000e4aac0e2090ab7881800741862b60393b0444020ec131059422d91017ff13667bd216f59e7f63f46f49ada1746a4f3866ef1df717fbd9cbd7be8024d7c403f339b29a882f0151cb9e04dcd16f02305009d0331567856030e8855e2407956a0ceb0734dc7d0b18926c4d4aaca800d4aba22009c28e900824da39282204404f13434018028b48abe08f9fb848000802418040040000088003c25200800a18c97c0040804228c3800cc410b34186d0a220780000161012000346511e858818e9508014124011a0040000000000426980203420280ef142ec08059208204080b4f44105b3202d0c000383208909a120405501a161d0904a9fcf840042010a224784000608043c1a2acd1004001019813c008000042444bb5b8414afb302c1e00078320012925003000742a3f9f970a075f600da1fff77fff3e7bfffffdfdf5fd7fffc5ffffffffff9fbffff7fd7fffdfff7ffffffff7fffefffffffffeffbbf591db7ef7cf7fffdbf3ffbdfc1ffcbf77e4fff84ee00000fed37c0f65126ff6005500200000200062000000080000418200000000400000810019040140b2f82d06880021886f14224284398011033600a0441bdbf7fdfdbf3bebfcefff7fde27bf76f7cfdfffbff1afff77efa3089f1e181c005103044581888c32004b333621c6428f08cd98324f09a21d8f3209a861d06029d58c28911159ec4545c85113223ee928979c1037c91be0807f426acf9c00b09a5afa0c2ea5ad511991effabf78ad7ca1eaf7bd2d3f7e67ed0e5b36299ddc6dcc6f7f5c56fc8f6c6ad9a6de739eea2ffeefeb9f5ea6f3dcaa9c388804442281000480008520242060a88002200024400100441010c003100a40c132009400080928003008080418820010000148808100028004082000c0002021400026008104000206084002100012140c000002300000100140020040200c028004000100600000008000720010484080018000420208b04000482102021200824011080400a164801880010900000001080000202080410806080091818092401280aa061a5160e410009c045481641d006d5888a00c8cd8602b0529292a91da504588241b81ed027e30aa4660796bda2800aad80b10680c800102478818112400145143028860a02000001416e2858d487d31a951833890410370b3444aac0af1a400d45f84417c0828906f22214d03d29210934c780d8aac006f0184c338a701049e421a01898876c8270020cb4b3314441045c030860a04c08459b896b936f02efefa2befdc97f6ebf9f02fde45ff8d58bbde21b9e82f7a01ed158bc00bf415a42763e72b60f4afedd18707fe1aefffd3d09f77e6fdefff5bb8f3f7872f7f6dcf59f2c17e6ff9bf7c9d0d70fdfe7fc5d618f7e07c17db7f93b08cdfe0f83f707e1d73704f07e7fc37f85dfbd97fe7eecf9267df6734c1f7bd7f3b9ec33f7e7d17deff416f4802df317fcfbfb335a095f08fffcec8df5d1fcfcb0fb01416944edf7b05204ca86ce3c10507b4620a834a6bc818a9800505a2b5829fe0064a88d01080c1e4f15bd69118808154174dd192280814a8a08294dd591d31add70c3023bc90c2d8ed8c5fd44685ca087165c3aa0c043260018d18d5281327f01c19d0010126280182f1d41a234714614cf055a12d7067304042fee9a825d29cd0482a8c7f2204238401893885438182739010f043c7e2646a420a94078f18a64cbc3a777840a7ee0306409ea4194f13ee2a3818d08599810c1da1dca04f823a270dd80dc3888108c9221644acce24f8cd1035ca25ef38afaa183ea8705216c74560fbaa00c0097c2848b320836c6bc6861e16b327e16016026420564bed55815cb89a10c9309b2e10e82658a60269ee420a6454c808cd844480386bbd94cfc12ba1961d4b9668210e81c8f7163ec82142ad9a2a008582f23786f8b8704810c232e803ac000044541453e00020b806c0a00a00000158201005969281003a12a000208220000428284161170020103002e2002e00079846800022ada800244000880a0010332f0c081ac3409b120054028cc3cb1040281408140024418bc60404082116c5b2003c2411ae001082a212209ca003f0020200a90776371c5ad00868c018400a00057b59e50430f40bf08024386c9080024244004552074b1d11c806001602540020a41e81503a540150213e2e881280a09c2b2415001e04062000029a9444aa3d71802001002e011000101d801a0bc8e30063a3300e1b0000f85c00004402601b4084e698004e203210140a08d1af065c502016200614e20582416c056002080205b210106080a82502000229230d71d20a00420828006c44be02090e81106cdce063a0050008b392a1044800a7992162ea8285dc4d00600a0080028541688d02006612a01f3542120e2182540c00ec00090180c00001c8403080000000ac2080428a000403104871d740438309d80062690884bf0001044010d1091000e11297c0005348c428211237961f8d513da02771c3103560a00029fc0f10456000203d82000109c8cd016a0001d5e162ef5d98c1e5575f847eda0f810a936dace6b88142508ffedd03b742ff31e15d0f25d616ec6b7f0c238b9fd2b93de28ce3feb9279f3f82fe4411c8d382c96748c9ff99079f674858835d1422aa89f755c1c34afef0335af10d96ccca02424b8bc2000935a7e4e469cc300620084cc5009140a11ae65d02c2820df048796a9f53cfbdfa8c812000843fc0d8004cb1c827eb68c6e838d000b058403add9110073a1efdf0f02e1c20013101e8412030f7a0421c0b8c1d19870803fb36133b84e9f9f461cf3ebf29fa711d9938d308dd8ae394cbb03c400e924001651a5d7f33aa0ac0965654ab3f56f73bba0044dee0b7dbcbb5189be2270c2801005ab0001417f4a28a502252379867ff30a38eb9f8b613c28c81c0291720816851cfc0ec00c016478e93138e3280f8c310c280edeffdf87f9f3ffe6feb9f020ec1f207cffffdfd3007ffc1e00000c3e1f01fffbeffe3f19ffbefe3dd7000000c0c203e03dffff3fe7ffddf700000001f5f5d7fc7fff6e7fdf463fff21c980007c07ffb7160001ff753c3be3dfe3dfd1d983d00bfe6000000c0ff1df50005ffff0dc3bff0ff1c7f80a03cb200000007d7c03fbf0e1077f075ffff80fe001e3801db787fd780e801c63fffe87c0c09f07dbdc03800c3800dfa1fc381000000ff7bee038181fc03ffdbf8080004067dbef0e00071f807fe0103e04c00000fe0403f4000010780033bf80001f8000783fb780bc03dff800007d4000001fc00002f800007c000efbc20003e00033cb2ffec05400ef0040009c0001ff380002a0013ac5c0000fe0d36900008041d009fd00e0d3e05001460312e5c0602b8184d9efc00000008c0601fe007b80502de068d3173323403d6e32cc77be80001001007f01ce8060d0ecd37f780d79fe4f87deefdf4febffe13cc7f1cccbfffffd175fffafe8e1f73ff3f67bc2f1bffb3fff4b6fcd6ffb82c53d6f09f77fbf2796ffefeffffbff7b7ffff7ebe39fe6dbef73fff9ffef7ffffeffefff7ecfdffcffbfa787dfa3f9f7fffbffbbff6effffdfffebb57bfdccfbcf7fffffffb4fffbbffe9f1d7e79f7ad39fd3ee1ff685ead39fc2e7dd88cdf8a786d7cffbeafbf7fffbc39ffbb5f8cfbfefbffddf3efffffffeff85e8787e3fcfbf9fdbffe7fb53feffdbf90eb33d2fc5f7fc3f67ffb7dbbdb87f4dfd98e5ff38887ffef7ffffcae5bddabfac7f96f9e55c682ff0e5ffbbff1cfc23dffc37bffffa7c13fff9f04fe79a7daef1b7ffe6c5a70efff94befeffe1f0cfffbff4effabef7bdff97ffcf7f5ff7fd9c1fd11ebfdf3eae9ff97fadfffff67fff5ffffbe9dbf8bdeffdb9ddefb7fe3bffffae3f3f9f6ef0fff7fffe7fbdf7fffffffffdfeffdbfffffffea7ffe63fbfffdbffffff7fee7effbdffffa0000098000a000041624074210024622104801c4000051c0c060910f00080001804208000000000201000400000001180019c04000240000008011810042000020000098000a000041624074210024622104801c4000051c0c060910f00000001804008000000000001002400000001580019c0400024000000801101004200005c13a09ff7ffffccdac03ff7b10f7ff63bf7fe745afe3da1fb803e7f7af70fe906a43d6be387fbe5f2fed3407fdde775beff1f7bff02dd4ffa7811001ff6fcfc60000000000f1f00f100000038000000000000000000040000000000000000000000000000783cc000003c401000000000000000000018030000051800000000074407f00037f01f180000000010000000000b0f30000001f878038c03800583cc000000000000000001c40200080005e078801e01c4010000000000000000d040000000000000000000000000038c003f0f0071800000f30000000000000000000000007880000bc078800000c00000000000000000000000000014000480a000000000000000000000000000000000000003f1e003000000000e00f078080000000000000000000000000000000080000178002000000001e0000602000000000000000000000000000000038000904000000205900000000000000000000000061ff7001db3c00400000764c007e000000000000000000000000000e57c01fb80000001ee700e00000000000000000000000365801c0000001e0c0000000000000fc8e7000e462000001d1c000e0000000000000003a9c001980000000640000000000000000000001d00060000008000000000000000000c8200002044000000002180001000000000000000000000c10000800000000000000000000000000000000000000000000800000000000001d8c000218000002a00c000000000000000b000600000001000080000000000000000000000000000000000002f0f0000608000000030015800000000000004a0340000003000000000000000000030000800000000000000000000000000000000078f801e30000001c601b800000000000b079800001e603000000000000000000000000000000003c1e6000001e20080000000000007100400000c6000000000180a2000d000000000000000000000000000000100e00f80070c000000000f81fe0001807ef8878001f801f81fc000c0ffffffc3ffffe0000000000000000000000000000020003c03c001f801c0fe00000001ffdf000000780fff003e007fc7e000000fffe000000000000000000000000000000000001003f07bf800f801fc3f0001007fff0001f83ffe00fe3fff8001ff807fffffffffffffffffffffffffff7f8ff83ffc79fffffffff83f00ffff3fc083bc3fff03ff03f01fff9f8000001e00000fffffffffffffffffffffffffffffefffe1fe1fff03ff1f80ffffffff00107fffffc3f8007fe0ffc01c0ffffff8000ffffffffffffffffffffffffffffffffffff7fe07c203ff83ff01e07fff7fc0007fff03e000ff80e0003fff003fc08000fc01c1ffefc07bf9ffffff80007819fe003f0ffffffc00007fff9fe00000007f81ff80000fffcfc000000f0000000218087f8021e07fffffe007fffff7ffc000003f81ff80007fffffff80003fffffe000003df07fe00007fffffc0007fff000001fc03ff001fffefffff018fffffbfe0000018fc1ff80003fffbfe0003fff8000007fc070001fff801ff6bfff80ffff0f081fc3f300f8003fffc3f3001e7f7807e0010fc03f003fffdfffffc03f0030fc07e01fffe0007ffffffffef33bc81cefffc03f0007fc07e003e007ffffe03f0007e03fc00f8000041f003fffffffe107c0000703e007fd4003fcf8bffff00fe0477f07f0c3e000f381f001fe7fffff381f0000781f801fc0001fc7ffffffc01fc0000f0fe60ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa00003fff517190c140c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   by decide +kernel⟩

lemma done8 : Clear 8 :=
  closeAll m8 (separate_join a8_0.clear (separate_join a8_1.clear (separate_join a8_2.clear (separate_join a8_4.clear a8_6.clear))))

lemma cleared (h : ℕ) (hh : h < 9) : Clear h := by
  interval_cases h
  · exact done0
  · exact done1
  · exact done2
  · exact done3
  · exact done4
  · exact done5
  · exact done6
  · exact done7
  · exact done8

end DigitPartners

theorem OMA.solution : OMA.R_oeis_a292569_R1.H2 := by
  intro N _ hN
  exact DigitPartners.allInputs DigitPartners.cleared N hN
