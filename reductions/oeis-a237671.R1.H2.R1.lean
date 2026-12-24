import OMAReductions.R_oeis_a237671_R1

-- Reduction oeis-a237671.R1.H2.R1 of step oeis-a237671.R1.H2
-- Credit: @a458312

namespace OMA.R_oeis_a237671_R1_H2_R1

open OMA.S_oeis_a237671

/-!
A deep drop in digit length would generate an arbitrarily long prescribed
sequence of large blocks. Positions are counted from the units digit,
padding with zeros. A word with parameters H,E,d has length at most H+E,
units strictly greater than d and all digits in [E,H-E) equal to d.
The case d=0 thus describes a short term, without separate conventions
for a disappearing word. No assumption is made about bounded return times.

In H1, the blank columns of an unsorted sum force its two sorted
parents to be almost constant and complementary. Adding the short word
to the second parent gives a long nonzero block with a strict peak.

H2 concerns a single addition. The central value advances by addition
modulo B-1. The error allowance absorbs both ends and the effect of
resorting. In particular a sum of B-1 gives a zero block because
the units force a carry that persists across the whole middle.

H3 asks to exclude one explicit obstruction in the canonical orbit.
Only one finite horizon T per base is needed, with no bound specified
for the height. The forbidden digit pattern at time j is c times F_j
modulo B-1, with a spike above it at the units position. The same T must work for all
residues c, end errors E and sufficiently large heights at that E.
-/

/-- A deep isolated drop seeds the two initial blocks 0 and c. -/
def H1 : Prop :=
  let flat := fun B H E d x : ℕ =>
    (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
    ∀ j, E ≤ j → j+E < H → x/B^j % B = d
  ∀ B : ℕ, 36 ≤ B → ∀ i K : ℕ,
    (Nat.digits B (b B (i+3))).length ≤ K →
    4*K+7 < (Nat.digits B (b B (i+1))).length →
    4*K+7 < (Nat.digits B (b B (i+5))).length →
    ∃ H c : ℕ, (Nat.digits B (b B (i+1))).length ≤ H ∧ 0 < c ∧ c < B-1 ∧
      flat B H (2*K+3) 0 (b B (i+3)) ∧ flat B H (2*K+3) c (b B (i+4))

/-- The two blocks propagate, including at a cancellation. -/
def H2 : Prop :=
  let flat := fun B H E d x : ℕ =>
    (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
    ∀ j, E ≤ j → j+E < H → x/B^j % B = d
  ∀ B : ℕ, 2 ≤ B → ∀ H E a c x y : ℕ,
    (Nat.digits B x).Pairwise (fun i j => j ≤ i) →
    (Nat.digits B y).Pairwise (fun i j => j ≤ i) →
    2*E+1 < H → flat B H E a x → flat B H E c y →
      flat B H (3*E+2) ((a+c)%(B-1)) (sortDigits B (x+y))

/-- For one finite horizon per base the canonical orbit cannot realize
the prescribed blocks at unbounded heights with fixed end errors. -/
def H3 : Prop :=
  let flat := fun B H E d x : ℕ =>
    (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
    ∀ j, E ≤ j → j+E < H → x/B^j % B = d
  ∀ B : ℕ, 36 ≤ B → ∃ T : ℕ, 0 < T ∧ ∀ E : ℕ, ∃ R : ℕ, ∀ H ≥ R, ∀ k c : ℕ,
    0 < c → c < B-1 →
    ¬ ∀ j ≤ T, flat B H E (Nat.fib j*c%(B-1)) (b B (k+j))

/-!
The following digit lemmas are shared by the two local steps. Column
positions are zero-based. The carry lemmas use the quotient by B^i
to represent the incoming carry exactly. The counting lemmas turn a
pre-sort run into a bound on every corresponding sorted middle digit.
-/
variable {B x y z k i j K : ℕ}

lemma column_get (hb : 2 ≤ B) (x i : ℕ) :
    x / B^i % B = ((Nat.digits B x)[i]?).getD 0 := by
  induction i generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_def' hb (by omega : 0 < x)]
    simp
  | succ i ih =>
    by_cases h : x = 0
    · simp [h]
    rw [Nat.digits_def' hb (by omega : 0 < x), pow_succ', ← Nat.div_div_eq_div_mul, ih]
    rfl

lemma columns_mono (hb : 2 ≤ B) (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a)) :
    Antitone (fun j => x / B^j % B) := by
  intro i j hij
  change x / B^j % B ≤ x / B^i % B
  rw [column_get hb, column_get hb]
  by_cases hj : j < (Nat.digits B x).length
  · have hi := hij.trans_lt hj
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi]
    rcases eq_or_lt_of_le hij with rfl|lt
    · exact le_rfl
    exact List.pairwise_iff_getElem.mp hs i j hi hj lt
  rw [List.getElem?_eq_none (by omega : (Nat.digits B x).length ≤ j)]
  exact Nat.zero_le _

lemma inside_pos (hb : 2 ≤ B) (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hi : i < (Nat.digits B x).length) : 0 < x / B^i % B := by
  have hn : x ≠ 0 := by rintro rfl; simp at hi
  rw [column_get hb, List.getElem?_eq_getElem hi]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero B hn))
    (hs.rel_getLast (List.getElem_mem hi))

lemma outside_zero (hb : 2 ≤ B) (hi : (Nat.digits B x).length ≤ i) :
    x / B^i % B = 0 := by rw [column_get hb, List.getElem?_eq_none hi]; rfl

-- Sorting and padding as in the proof of sorted_digits in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343430 (@EugeneDraitsev)
lemma sorted_positive (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a)) :
    ∀ a ∈ Nat.digits B x, 0 < a := by
  intro a ha
  have hn : x ≠ 0 := by rintro rfl; simp at ha
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero B hn))
    (hs.rel_getLast ha)

lemma info (hb : 2 ≤ B) (x : ℕ) :
    (Nat.digits B (sortDigits B x)).Pairwise (fun a b => b ≤ a) ∧
    (Nat.digits B (sortDigits B x)).Perm ((Nat.digits B x).filter (· != 0)) := by
  let ds := (Nat.digits B x).insertionSort (fun a b : ℕ => b ≤ a)
  have hp : ds.Perm (Nat.digits B x) := List.perm_insertionSort _ _
  have hs : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hd : ∀ d ∈ ds, d < B := fun d h => Nat.digits_lt_base hb (hp.mem_iff.mp h)
  have he : Nat.digitsAppend B ds.length (sortDigits B x) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hb ds.length).1 ⟨rfl, hd⟩
  have hf := hp.filter (· != 0)
  rw [← he, Nat.digitsAppend] at hs hf
  have ord := (List.pairwise_append.mp hs).1
  have all : (Nat.digits B (sortDigits B x)).filter (· != 0) = Nat.digits B (sortDigits B x) :=
    List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr (sorted_positive ord _ ha).ne'
  exact ⟨ord,by simpa [List.filter_replicate,all] using hf⟩

lemma sorted_term (hb : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B k)).Pairwise (fun a b => b ≤ a) := by
  match k with
  | 0 => simp [b]
  | 1 => simp [b, Nat.digits_of_lt B 1 (by decide) hb]
  | _+2 => exact (info hb _).1

lemma next_carry (hb : 2 ≤ B) (h : B ≤ x/B^j % B + y/B^j % B) :
    x/B^(j+1) + y/B^(j+1) + 1 ≤ (x+y)/B^(j+1) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.add_div_eq_of_le_mod_add_mod h (by omega)]
  exact Nat.div_le_div_right Nat.div_add_div_le_add_div

lemma carry_step (hb : 2 ≤ B) (h : x / B^j + y / B^j + 1 ≤ (x+y) / B^j) :
    (x+y)/B^j = x/B^j + y/B^j + 1 := by
  rw [Nat.add_div (show 0 < B^j by positivity)] at h ⊢
  split_ifs at * <;> omega

lemma sum_rem (x y c B : ℕ) :
    (x+y+c)%B = (x%B+y%B+c)%B := by
  rw [← Nat.mod_add_mod, Nat.add_mod x y B, Nat.mod_add_mod]

/-- The arithmetic of one column, with any given incoming carry. -/
lemma move_carry (hb : 2 ≤ B) {c : ℕ} (h : (x+y)/B^i = x/B^i + y/B^i + c) :
    (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) + (x/B^i%B + y/B^i%B + c)/B := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,h]
  have e : x/B^i + y/B^i + c =
      (x/B^i%B + y/B^i%B + c) + B * (x/B^i/B + y/B^i/B) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div (x/B^i) B
    have := Nat.mod_add_div (y/B^i) B
    omega
  rw [e,Nat.add_mul_div_left _ _ (by omega : 0 < B),Nat.add_comm]

lemma carry_adv (hb : 2 ≤ B)
    (h : (x+y)/B^i = x/B^i + y/B^i + 1)
    (hs : B ≤ x/B^i%B + y/B^i%B + 1) :
    (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) + 1 := by
  have xl := Nat.mod_lt (x/B^i) (show 0 < B by omega)
  have yl := Nat.mod_lt (y/B^i) (show 0 < B by omega)
  rw [move_carry hb h]
  have e : (x/B^i%B + y/B^i%B + 1)/B = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hs) (by omega)
  rw [e]

lemma segment_filter (p : ℕ → Bool) (l : List ℕ) (u v : ℕ)
    (bound : u+v ≤ l.length)
    (keep : ∀ i, u ≤ i → i < u+v → p ((l[i]?).getD 0) = true) :
    v ≤ (l.filter p).length := by
  induction l generalizing u v with
  | nil => simp at bound;omega
  | cons a t ih =>
    rw [List.length_cons] at bound
    rw [List.filter_cons]
    cases u with
    | succ u =>
      have h := ih u v (by omega) (fun i hi hi' => keep (i+1) (by omega) (by omega))
      split
      · exact Nat.le_succ_of_le h
      exact h
    | zero =>
      cases v with
      | zero => exact Nat.zero_le _
      | succ v =>
        have ha : p a = true := keep 0 le_rfl (by omega)
        rw [if_pos ha,List.length_cons]
        exact Nat.succ_le_succ (ih 0 v (by omega) (fun i hi hi' => keep (i+1) (by omega) (by omega)))

lemma split_count (l : List ℕ) (c : ℕ) :
    l.count c + (l.filter (· != c)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = c
    · subst a
      simp only [List.count_cons_self,List.filter_cons,List.length_cons, bne_self_eq_false,
        Bool.false_eq_true, if_false]
      omega
    rw [List.count_cons_of_ne h,List.filter_cons,if_pos (bne_iff_ne.mpr h)]
    simp only [List.length_cons]
    omega

lemma many_at (hb : 2 ≤ B) {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (block : ∀ j, i ≤ j → j < i+n → x/B^j % B = c) :
    n ≤ (Nat.digits B (sortDigits B x)).count c := by
  have hd : i+n ≤ (Nat.digits B x).length := by
    by_contra! h
    have e := block (i+n-1) (by omega) (by omega)
    rw [outside_zero hb (by omega)] at e
    omega
  rw [(info hb x).2.count_eq, List.count_filter (p:=fun x : ℕ => x != 0) (a:=c) (bne_iff_ne.mpr hc.ne'),
    List.count_eq_length_filter]
  exact segment_filter _ _ i n hd fun j hj hj' =>
    beq_iff_eq.mpr ((column_get hb x j).symm.trans (block j hj hj'))

lemma restore_at (hb : 2 ≤ B) {c n : ℕ}
    (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (many : n ≤ (Nat.digits B x).count c) (lo : (Nat.digits B x).length ≤ n+j)
    (hi : j < n) :
    x/B^j % B = c := by
  let l := Nat.digits B x
  have le : n ≤ l.length := many.trans List.count_le_length
  have split := split_count l c
  have mono := columns_mono hb hs
  change n ≤ l.count c at many
  change l.length ≤ n+j at lo
  rcases lt_trichotomy (x/B^j % B) c with lt|eq|gt
  · have portion := segment_filter (· != c) l j (l.length-j) (by omega) (by
      intro i hi _
      rw [← column_get hb x i]
      exact bne_iff_ne.mpr ((mono hi).trans_lt lt).ne)
    omega
  · exact eq
  have portion := segment_filter (· != c) l 0 (j+1) (by omega) (by
    intro i _ hi
    rw [← column_get hb x i]
    exact bne_iff_ne.mpr (gt.trans_le (mono (by omega : i ≤ j))).ne')
  omega

lemma peak_dom (hb : 2 ≤ B) (x j : ℕ) :
    x / B^j % B ≤ sortDigits B x % B := by
  by_cases e : x / B^j % B = 0
  · rw [e];omega
  have inside : j < (Nat.digits B x).length :=
    lt_of_not_ge fun h => e (outside_zero hb h)
  have mem : x/B^j % B ∈ Nat.digits B x := by
    rw [column_get hb, List.getElem?_eq_getElem inside]
    exact List.getElem_mem inside
  have belongs := (info hb x).2.mem_iff.mpr (List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp belongs
  have le : sortDigits B x / B^i % B ≤ sortDigits B x / B^0 % B :=
    columns_mono hb (info hb x).1 (Nat.zero_le i)
  rw [column_get hb _ i,List.getElem?_eq_getElem hi,he] at le
  simpa using le

lemma total_width (hb : 2 ≤ B) (hx : (Nat.digits B x).length ≤ k)
    (hy : (Nat.digits B y).length ≤ k) :
    (Nat.digits B (x+y)).length ≤ k+1 := by
  have l : x < B^k :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) hx)
  have r : y < B^k :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) hy)
  have e : x+y < B^(k+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (B^k) hb
    omega
  have he := Nat.length_digitsAppend hb (k+1) e
  rw [Nat.digitsAppend, List.length_append] at he
  exact le_of_le_of_eq (Nat.le_add_right _ _) he

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237671_R1.H2 := by
  intro seed step exclude B hB K
  have hb : 2 ≤ B := by omega
  obtain ⟨T,_,out⟩ := exclude B hB
  let D := fun j : ℕ => 3^j*(2*K+4)-1
  obtain ⟨R,ban⟩ := out (D T)
  refine ⟨max R (max (4*K+7) (2*(3^T*(2*K+4)))),0,?_⟩
  intro i _ short
  by_contra! h
  obtain ⟨H,c,le,hc,small,zero,one⟩ := seed B hB i K short (by omega) (by omega)
  let k := i+3
  let f := fun j : ℕ => Nat.fib j*c%(B-1)
  let flat := fun B H E d x : ℕ =>
    (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
    ∀ j, E ≤ j → j+E < H → x/B^j % B = d
  have relax {E L d x : ℕ} (q : flat B H E d x) (le : E ≤ L) : flat B H L d x :=
    ⟨q.1.trans (Nat.add_le_add_left le _),q.2.1,fun j lj hj =>
      q.2.2 j (by omega) (by omega)⟩
  have mono {j : ℕ} (hj : j ≤ T) : D j ≤ D T :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hj)) 1
  have both : ∀ j ≤ T,
      flat B H (D j) (f j) (b B (k+j)) ∧
      flat B H (D j) (f (j+1)) (b B (k+j+1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : D 0 = 2*K+3 := by simp [D]
      rw [e]
      have a : f 0 = 0 := by simp [f]
      have b' : f 1 = c := by simp [f,Nat.mod_eq_of_lt small]
      rw [a,b']
      exact ⟨zero,one⟩
    | succ j ih =>
      intro hj
      obtain ⟨u,v⟩ := ih (by omega)
      have pos : 0 < 3^j*(2*K+4) := by positivity
      have e : D (j+1) = 3*D j+2 := by
        unfold D
        rw [pow_succ',Nat.mul_assoc]
        omega
      have wide : 2*D j+1 < H := by
        have hle := mono (j:=j) (by omega)
        unfold D at hle ⊢
        omega
      refine ⟨relax v (by omega),?_⟩
      have hn := step B hb H (D j) (f j) (f (j+1)) _ _
        (sorted_term hb (k+j)) (sorted_term hb (k+j+1)) wide u v
      have update : (f j+f (j+1))%(B-1) = f (j+2) := by
        unfold f
        rw [Nat.fib_add_two,Nat.add_mul,← Nat.add_mod]
      have sum : sortDigits B (b B (k+j) + b B (k+j+1)) = b B (k+j+2) := by
        rw [Nat.add_comm (b B (k+j))]
        rfl
      rw [← e,update,sum] at hn
      exact hn
  exact ban H (by omega) k c hc small (fun j hj => relax (both j hj).1 (mono hj))

end OMA.R_oeis_a237671_R1_H2_R1
