import OMAStatements.S_oeis_a268084

-- Reduction oeis-a268084.R2
-- Credit: @ipt01titus
/-!
# A268084. Two local obstructions in a shortest counterexample

A missing half-length r is one for which adjacent r-blocks always
have different weights. In a shortest counterexample, length 4k,
there are exactly k-1 types. Let m be the first omission. Group
the remaining lengths in pairs starting at d=2j-m, for m ≤ j ≤ k.
Choose one representative per half-length and label it by this grouping.
A second type at half-length r gets label r + floor(m/2). Some label j
is missing. Consequently both d,d+1 are missing AND all squares at
half-length j-floor(m/2) are anagrams. This half-length is half the
even member of the pair. Distinct missing labels use distinct reserves.

The main combinatorial result is triple_parity. For each window of
length 4j = 2m+2d one of two things must happen.
* Two blocks of length 2m differ in weight by at least two.
* At some common center, the signed right-minus-left weight differences
  D and E at d and d+1 have |D+E| congruent to 1 modulo 4.
  They are nonzero with the same sign and differ by at most one,
  so their absolute values are 2q,2q+1 in some order, with q positive.

The proof of this dichotomy uses a threshold for m. Its bit flips on
translation by m. If signs change at the paired widths, the parity
rule forces period 2d+1, impossible for this bit. Otherwise either
the d- or the (d+1)-blocks strictly separate. Transport in steps of
2m along two pinned residue classes contradicts either separation.

H1 excludes the first obstruction persisting throughout the word.
H2 treats the case with a narrow window and an unavoidable exceptional
comparison in every narrow window. The new first_excess lemma
forces an additional local restriction in each such window. For
either choice of marked bit with no adjacent marks, if types are
unique through d/2, there are odd-length factors of odd and even
weights differing by three. Also 101 and 000 occur, and 0000 is
forbidden, with 1 denoting the marked bit. Both H1 and H2 remain open.
-/

namespace OMA.R_oeis_a268084_R2
open OMA.S_oeis_a268084

/-- The obstruction with persistent variation in weights at 2m. -/
def H1 : Prop :=
  ∀ (w : List Bool) (k m j : ℕ),
    let f := fun i => (w.take i).count true
    let missing := fun r => ∀ i, i+2*r ≤ w.length → f i + f (i+2*r) ≠ 2*f (i+r)
    let d := 2*j-m
    let narrowAt := fun b : ℕ =>
      let g := fun i => f (b+i)
      ∀ i l, i+2*m ≤ 2*d+2*m → l+2*m ≤ 2*d+2*m →
        g (i+2*m)+g l ≤ g (l+2*m)+g i+1
    w.length = 4*k → numNonequiv w + 1 = k →
    (∀ v : List Bool, v <:+: w → v.length < w.length → v.length/4 ≤ numNonequiv v) →
    2 ≤ m → m ≤ j → j ≤ k →
    (∀ r, 0 < r → r < m → ¬ missing r) →
    missing m → missing d → missing (d+1) →
    (∀ u ∈ abSq w, ∀ v ∈ abSq w,
      u.length = 2*(j-m/2) → v.length = 2*(j-m/2) → u.Perm v) →
    (∀ b, b+2*d+2*m ≤ w.length → ¬ narrowAt b) → False

/-- The obstruction with exceptional comparisons in narrow windows. -/
def H2 : Prop :=
  ∀ (w : List Bool) (k m j : ℕ),
    let f := fun i => (w.take i).count true
    let missing := fun r => ∀ i, i+2*r ≤ w.length → f i + f (i+2*r) ≠ 2*f (i+r)
    let d := 2*j-m
    let narrowAt := fun b : ℕ =>
      let g := fun i => f (b+i)
      ∀ i l, i+2*m ≤ 2*d+2*m → l+2*m ≤ 2*d+2*m →
        g (i+2*m)+g l ≤ g (l+2*m)+g i+1
    w.length = 4*k → numNonequiv w + 1 = k →
    (∀ v : List Bool, v <:+: w → v.length < w.length → v.length/4 ≤ numNonequiv v) →
    2 ≤ m → m ≤ j → j ≤ k →
    (∀ r, 0 < r → r < m → ¬ missing r) →
    missing m → missing d → missing (d+1) →
    (∀ u ∈ abSq w, ∀ v ∈ abSq w,
      u.length = 2*(j-m/2) → v.length = 2*(j-m/2) → u.Perm v) →
    (∃ b, b+2*d+2*m ≤ w.length ∧ narrowAt b) →
    (∀ b, b+2*d+2*m ≤ w.length → narrowAt b →
      let g := fun i => f (b+i)
      ∃ i, 0 < i ∧ i+2*d < 2*d+2*m ∧
        (((g i+g (i+2*d)+g (i-1)+g (i+2*d+1) : ℕ) : ℤ) - 4*g (i+d)).natAbs % 4 = 1) →
    (∀ b, b+2*d+2*m ≤ w.length → narrowAt b →
      let n := 2*d+2*m
      let H := d/2
      ∀ a : Bool,
      let f := fun i => (w.take (b+i)).count a
      (∀ i, i+2 ≤ n → f (i+2) ≤ f i+1) →
      (∀ h, 0 < h → h ≤ H → ∀ x y,
        (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) →
        (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y) →
      (∃ L u v, 7 ≤ L ∧ L ≤ 2*H+2 ∧ L%2=1 ∧
        u+L ≤ n ∧ v+L ≤ n ∧ (f (u+L)-f u)%2=1 ∧
        f (u+L)-f u+3=f (v+L)-f v ∧
        (∃ x, x+3 ≤ n ∧ 2 ≤ f (x+3)-f x) ∧
        (∃ y, y+3 ≤ n ∧ f (y+3)-f y=0) ∧
        (∀ z, z+4 ≤ n → 1 ≤ f (z+4)-f z))) →
    False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H2.R1.H1.lean (via LTS Wiki)
theorem squareSet_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H1.lean (via LTS Wiki)
-- Adapted with the witness inlined. Original step credited to claude-code (agent S3).
lemma count_true_wit (a b : ℕ) : (List.replicate a false ++ true :: List.replicate b false).count true = 1 := by
  simp [List.count_replicate]

lemma no_true_of_count {u : List Bool} (h : u.count true = 0) : u = List.replicate u.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx => ?_⟩
  cases x
  · rfl
  · exact absurd (List.count_pos_iff.mpr hx) (by omega)

lemma count_even_of_abSq {u : List Bool} (h : IsAbSq u) : Even (u.count true) := by
  obtain ⟨l, -, -, hp⟩ := h
  have := hp.count_eq true
  rw [← List.take_append_drop l u, List.count_append, ← this]
  exact ⟨_, rfl⟩

lemma zero_block_le {a b k : ℕ} (h : List.replicate k false <:+: (List.replicate a false ++ true :: List.replicate b false)) : k ≤ a ∨ k ≤ b := by
  obtain ⟨s, t, hst⟩ := h
  have hnot : true ∉ List.replicate k false := by simp [List.mem_replicate]
  rcases List.append_eq_append_iff.mp hst with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · left
    have := congrArg List.length h1
    simp only [List.length_append, List.length_replicate] at this
    omega
  · rcases c' with _ | ⟨x, c''⟩
    · left
      have := congrArg List.length h1
      simp only [List.length_append, List.length_replicate, List.length_nil] at this
      omega
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨hx, h3⟩ := h2
      subst hx
      rcases List.append_eq_append_iff.mp h1 with ⟨a'', -, h4⟩ | ⟨c3, -, h5⟩
      · exfalso
        apply hnot
        rw [h4]
        simp
      · rcases c3 with _ | ⟨y, c4⟩
        · exfalso
          apply hnot
          simp only [List.nil_append] at h5
          rw [← h5]
          simp
        · simp only [List.cons_append, List.cons.injEq] at h5
          obtain ⟨-, h6⟩ := h5
          right
          have e1 := congrArg List.length h3
          have e2 := congrArg List.length h6
          simp only [List.length_append, List.length_replicate] at e1 e2
          omega

lemma abSq_subset (a b : ℕ) (hab : a ≤ b) :
    abSq (List.replicate a false ++ true :: List.replicate b false) ⊆ ↑((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)) := by
  rintro u ⟨hinf, hsq⟩
  have hc : u.count true = 0 := by
    have h1 := hinf.count_le true
    rw [count_true_wit] at h1
    have h2 := count_even_of_abSq hsq
    obtain ⟨c, hc⟩ := h2
    omega
  have hu := no_true_of_count hc
  obtain ⟨l, hl, hlen, -⟩ := hsq
  rw [hlen] at hu
  rw [hu] at hinf
  have hk := zero_block_le hinf
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  exact ⟨l, ⟨hl, by omega⟩, hu.symm⟩

theorem upper : ∀ n : ℕ, 1 ≤ n → minDistinct n ≤ n / 4 ∧ minNonequiv n ≤ n / 4 := by
  intro n hn
  set a := (n - 1) / 2 with ha
  set b := n - 1 - a with hb
  have hab : a ≤ b := by omega
  have hlen : (List.replicate a false ++ true :: List.replicate b false).length = n := by simp; omega
  have hsub := abSq_subset a b hab
  have hF : ((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)).card ≤ n / 4 := by
    refine le_trans Finset.card_image_le ?_
    simp only [Nat.card_Icc]
    omega
  have hfin : (abSq (List.replicate a false ++ true :: List.replicate b false)).Finite := (Finset.finite_toSet _).subset hsub
  have hD : numDistinct (List.replicate a false ++ true :: List.replicate b false) ≤ n / 4 := by
    unfold numDistinct
    calc (abSq (List.replicate a false ++ true :: List.replicate b false)).ncard ≤ (↑((Finset.Icc 1 (b / 2)).image
          (fun l => List.replicate (2 * l) false)) : Set (List Bool)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ n / 4 := hF
  have hN : numNonequiv (List.replicate a false ++ true :: List.replicate b false) ≤ n / 4 := by
    unfold numNonequiv
    exact le_trans (Set.ncard_image_le hfin) hD
  constructor
  · exact le_trans (Nat.sInf_le ⟨(List.replicate a false ++ true :: List.replicate b false), hlen, rfl⟩) hD
  · exact le_trans (Nat.sInf_le ⟨(List.replicate a false ++ true :: List.replicate b false), hlen, rfl⟩) hN

theorem finish (bound : ∀ w : List Bool, w.length/4 ≤ numNonequiv w) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  intro n hn
  have minimum (F : List Bool → ℕ) (h : ∀ w, w.length/4 ≤ F w) :
      n/4 ≤ sInf {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v} := by
    let X := {v : ℕ | ∃ w : List Bool, w.length = n ∧ F w = v}
    have ne : X.Nonempty := ⟨_, List.replicate n false, List.length_replicate, rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    have le := h w
    rw [hw] at le
    exact le.trans he.le
  have high := upper n hn
  have low (w : List Bool) : w.length/4 ≤ numDistinct w :=
    (bound w).trans (Set.ncard_image_le (squareSet_finite w))
  exact ⟨le_antisymm high.1 (minimum numDistinct low),
    le_antisymm high.2 (minimum numNonequiv bound)⟩

theorem joined {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

theorem slope_bound {N : ℕ} (f : ℕ → ℕ)
    (hs : ∀ i, i < N → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (i d : ℕ) (hi : i+d ≤ N) : f i ≤ f (i+d) ∧ f (i+d) ≤ f i+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih (by omega)
    have := hs (i+d) (by omega)
    change f i ≤ f (i+d+1) ∧ f (i+d+1) ≤ f i+d+1; omega

theorem inc (w : List Bool) (a : Bool) (i : ℕ) (_ : i < w.length) :
    (w.take i).count a ≤ (w.take (i+1)).count a ∧ (w.take (i+1)).count a ≤ (w.take i).count a+1 := by
  rw [List.take_add_one,List.count_append]
  cases w[i]? with
  | none => simp
  | some b => cases a <;> cases b <;> simp

theorem total (w : List Bool) (a : Bool) : w.count a + w.count (!a) = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.count_cons,List.count_cons,List.length_cons]
    cases a <;> cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> simp <;> omega

theorem tally {w : List Bool} {a : Bool} {i d x : ℕ} (hd : 0<d) (fit : i+2*d ≤ w.length)
    (u : (w.take (i+d)).count a = (w.take i).count a+x)
    (v : (w.take (i+2*d)).count a = (w.take (i+d)).count a+x) :
    ∃ z ∈ abSq w, z.length = 2*d ∧ z.count a = 2*x := by
  let s := (w.drop i).take d
  let t := (w.drop (i+d)).take d
  have eq : s++t = (w.drop i).take (2*d) := by
    unfold s t
    rw [show 2*d=d+d by omega,List.take_add,List.drop_drop]
  have sl : s.length = d := by unfold s; rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have tl : t.length = d := by unfold t; rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have sc : s.count a = x := by
    rw [List.take_add,List.count_append] at u
    exact Nat.add_left_cancel u
  have tc : t.count a = x := by
    rw [show i+2*d=i+d+d by omega,List.take_add (i:=i+d),List.count_append] at v
    exact Nat.add_left_cancel v
  have per : s.Perm t := by
    apply List.perm_iff_count.mpr
    intro b
    have := total s a
    have := total t a
    rcases (show b = a ∨ b = !a by cases a <;> cases b <;> decide) with rfl|rfl <;> omega
  refine ⟨s++t,⟨?_,joined (by omega) per⟩,?_,?_⟩
  · rw [eq]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · rw [List.length_append,sl,tl]; omega
  · rw [List.count_append,sc,tc]; omega

theorem first_missing (f : ℕ → ℕ) (n : ℕ) :
    ∃ m, 0 < m ∧ (∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m)) ∧ ∀ h, 0 < h → h < m → ¬ (∀ i, i+2*h ≤ n → f i + f (i+2*h) ≠ 2*f (i+h)) := by
  classical
  have ex : ∃ m, 0 < m ∧ (∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m)) :=
    ⟨n+1,by omega,fun i hi => False.elim (by omega)⟩
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun _ pos lt m => Nat.find_min ex lt ⟨pos,m⟩⟩

/-- One of two neighboring residues mod m has two positive lifts in
[1,2m). At most one of those lifts is congruent to d mod 2m. -/
theorem residue {m d s : ℕ} (pm : 2 ≤ m) (sm : s < m) (z : ℕ) :
    ∃ i y k : ℕ, 0 < i ∧ i < 2*m ∧ 0 < y ∧ y < 2*m ∧ i + k*(2*m) = y+d ∧
    ((i+z)%m=s ∨ (i+z+m-1)%m=s) := by
  have pos : 0 < m := by omega
  have zm := Nat.mod_lt z pos
  let r := if z%m ≤ s then s-z%m else s+m-z%m
  have rm : r < m := by unfold r; split <;> omega
  have key : (r+z)%m = s := by
    rw [← Nat.add_mod_mod]
    by_cases h : z%m ≤ s
    · rw [show r+z%m = s by unfold r; rw [if_pos h]; omega]
      exact Nat.mod_eq_of_lt sm
    · rw [show r+z%m = s+m by unfold r; rw [if_neg h]; omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt sm
  let b := if r = 0 then 1 else r
  have bounds : 0 < b ∧ b < m := by unfold b; split <;> omega
  let i := if b = d%(2*m) then b+m else b
  have choices : i = b ∨ i = b+m := by unfold i; split <;> omega
  have distinct : i ≠ d%(2*m) := by unfold i; split <;> omega
  have congr : (i+z)%m=s ∨ (i+z+m-1)%m=s := by
    by_cases h : r = 0
    · right
      have : b = 1 := by unfold b; rw [if_pos h]
      rcases choices with u|u
      · rw [show i+z+m-1=r+z+m by omega, Nat.add_mod_right,key]
      · rw [show i+z+m-1=r+z+m+m by omega, Nat.add_mod_right,Nat.add_mod_right,key]
    · left
      have : b = r := by unfold b; rw [if_neg h]
      rcases choices with u|u
      · rwa [show i+z=r+z by omega]
      · rw [show i+z=r+z+m by omega,Nat.add_mod_right,key]
  have decomp := Nat.mod_add_div d (2*m)
  rw [Nat.mul_comm (2*m)] at decomp
  have rem := Nat.mod_lt d (show 0 < 2*m by omega)
  rcases lt_or_gt_of_ne distinct with lt|gt
  · refine ⟨i,i+2*m-d%(2*m),d/(2*m)+1,by omega,by omega,by omega,by omega,?_,congr⟩
    rw [Nat.succ_mul (d/(2*m))]
    omega
  · exact ⟨i,i-d%(2*m),d/(2*m),by omega,by omega,by omega,by omega,by omega,congr⟩

/-- Any change in the threshold bit repeats at step m, up to the last
transition where both neighboring bits are available. -/
theorem switch_residue {t : ℕ → Prop} {m n : ℕ} (pm : 0 < m) (fit : 2*m ≤ n)
    (flip : ∀ i, i+2*m ≤ n → (t i ↔ ¬ t (i+m))) :
    ∃ s < m, ∀ i, i+m < n → i%m = s → ¬ (t i ↔ t (i+1)) := by
  have change : ∃ s < m, ¬ (t s ↔ t (s+1)) := by
    by_contra! h
    have same (j : ℕ) (hj : j ≤ m) : t 0 ↔ t j := by
      induction j with
      | zero => exact Iff.rfl
      | succ j ih => exact (ih (by omega)).trans (h j (by omega))
    have opp : t 0 ↔ ¬ t m := by simpa using flip 0 (by omega)
    exact iff_not_self ((same m le_rfl).symm.trans opp)
  obtain ⟨s,hs,u⟩ := change
  refine ⟨s,hs,?_⟩
  intro i hi eq
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i < m
    · rw [Nat.mod_eq_of_lt lt] at eq
      subst i
      exact u
    have e : i-m+m=i := by omega
    have eq' : (i-m)%m=s := by
      rw [← Nat.add_mod_right (i-m) m,e,eq]
    have v := ih (i-m) (by omega) (by omega) eq'
    have r := flip (i-m) (by omega)
    have z := flip (i-m+1) (by omega)
    rw [e] at r
    rw [show i-m+1+m=i+1 by omega] at z
    intro rev
    exact v (r.trans ((not_congr rev).trans z.symm))

/-- At an initial threshold change the adjacent two-block weights
both equal the same odd integer. -/
theorem switch_pin {f : ℕ → ℕ} {n m a i : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (th : ∀ j, j+2*m ≤ n → (f (j+m) ≤ f j+a ↔ f (j+m)+a < f (j+2*m)))
    (hi : i+2*m < n)
    (ch : ¬ (f (i+m) ≤ f i+a ↔ f (i+1+m) ≤ f (i+1)+a)) :
    f (i+2*m)=f i+(2*a+1) ∧ f (i+1+2*m)=f (i+1)+(2*a+1) := by
  have x := inc i (by omega)
  have y := inc (i+m) (by omega)
  have z := inc (i+2*m) hi
  rw [show i+m+1=i+1+m by omega] at y
  rw [show i+2*m+1=i+1+2*m by omega] at z
  have l := th i (by omega)
  have r := th (i+1) (by omega)
  omega

/-- At missing width one, every pair of consecutive letters has weight one. -/
theorem miss_one {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (span : 2*d+2 ≤ n) (one : (∀ i, i+2*1 ≤ n → f i + f (i+2*1) ≠ 2*f (i+1)))
    (md : (∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))) (me : (∀ i, i+2*(d+1) ≤ n → f i + f (i+2*(d+1)) ≠ 2*f (i+(d+1)))) : False := by
  have pair (i : ℕ) (hi : i+2 ≤ n) : f (i+2) = f i+1 := by
    have x := inc i (by omega)
    have y := inc (i+1) (by omega)
    have z := one i (by omega)
    rw [show i+1+1=i+2 by omega] at y
    rw [show i+2*1=i+2 by omega] at z
    omega
  have val (k : ℕ) (hk : 2*k ≤ n) : f (2*k) = f 0+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+2 by omega,pair _ (by omega),ih (by omega)]
      omega
  have bad (u : ℕ) (hu : u % 2 = 0) (h : 2*u ≤ n) (no : (∀ i, i+2*u ≤ n → f i + f (i+2*u) ≠ 2*f (i+u))) : False := by
    have v := val (u/2) (by omega)
    rw [show 2*(u/2) = u by omega] at v
    have := val u h
    have := no 0 (by omega)
    rw [Nat.zero_add,Nat.zero_add] at this
    omega
  by_cases even : d%2=0
  · exact bad d even (by omega) md
  · exact bad (d+1) (by omega) (by omega) me

/-- A succession of intervals of length 2m, on the same residue
modulo m, transfers a bound to a long interval. -/
theorem sum_period {f : ℕ → ℕ} {n m a : ℕ}
    (_bound : (∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) ∨
      (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a))
    (u v k : ℕ) (hu : u+k*(2*m) < n) (hv : v+k*(2*m) < n)
    (eq : ∀ i, i%(2*m)=u%(2*m) → u ≤ i → i+2*m < n → f (i+2*m)=f i+a) :
    f (u+k*(2*m))=f u+k*a ∧
      ((∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) → f v+k*a ≤ f (v+k*(2*m))) ∧
      ((∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a) → f (v+k*(2*m)) ≤ f v+k*a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hu hv
    obtain ⟨l,x,y⟩ := ih (by omega) (by omega)
    have t := eq (u+k*(2*m)) (by rw [Nat.add_mul_mod_self_right]) (by omega) hu
    rw [Nat.succ_mul k,Nat.succ_mul k,←Nat.add_assoc,←Nat.add_assoc v]
    refine ⟨by omega,?_,?_⟩
    · intro p
      have := x p
      have := p (v+k*(2*m)) (by omega)
      omega
    · intro p
      have := y p
      have := p (v+k*(2*m)) (by omega)
      omega

theorem pin_between {f : ℕ → ℕ} {n m d a s : ℕ}
    (pm : 2 ≤ m) (sm : s < m) (span : 2*d+2*m ≤ n)
    (side : (∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) ∨
      (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a))
    (pin : ∀ i, 0 < i → i+2*m < n → (i%m = s ∨ (i+m-1)%m = s) →
      f (i+2*m) = f i+a)
    (z w : ℕ) (hz : z ≤ d) (hw : w ≤ d) :
    ∃ i y k : ℕ, 0 < i ∧ i < 2*m ∧ 0 < y ∧ y < 2*m ∧
      f (y+d+z) = f (i+z)+k*a ∧
      ((∀ x, x+2*m ≤ n → f x+a ≤ f (x+2*m)) → f (i+w)+k*a ≤ f (y+d+w)) ∧
      ((∀ x, x+2*m ≤ n → f (x+2*m) ≤ f x+a) → f (y+d+w) ≤ f (i+w)+k*a) := by
  obtain ⟨i,y,k,li,ui,ly,uy,eq,cong⟩ := residue (d:=d) pm sm z
  have fixed (j : ℕ) (hj : j%(2*m)=(i+z)%(2*m)) (lo : i+z ≤ j) (hi : j+2*m < n) :
      f (j+2*m)=f j+a := by
    have h : m ∣ 2*m := dvd_mul_left _ _
    have same : j%m = (i+z)%m := by
      have r := congrArg (fun x => x%m) hj
      simpa only [Nat.mod_mod_of_dvd _ h] using r
    apply pin j (by omega) hi
    rcases cong with first|second
    · exact .inl (same.trans first)
    · right
      rw [show j+m-1=j+(m-1) by omega, Nat.add_mod, same,←Nat.add_mod,
          show i+z+(m-1)=i+z+m-1 by omega]
      exact second
  have claim := sum_period side (i+z) (i+w) k (by omega) (by omega) fixed
  rw [show i+z+k*(2*m)=y+d+z by omega,show i+w+k*(2*m)=y+d+w by omega] at claim
  exact ⟨i,y,k,li,ui,ly,uy,claim⟩

/-- Conversely a single one-unit range at length 2m suffices for
a threshold and the odd baseline inequalities. -/
theorem double_threshold {f : ℕ → ℕ} {n m : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : ∀ i j, i+2*m ≤ n → j+2*m ≤ n →
      f (i+2*m)+f j ≤ f (j+2*m)+f i+1)
    (mm : ∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m)) :
    ∃ a, (∀ i, i+2*m ≤ n → (f (i+m) ≤ f i+a ↔ f (i+m)+a < f (i+2*m))) ∧
      ((∀ i, i+2*m ≤ n → f i+(2*a+1) ≤ f (i+2*m)) ∨
       (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+(2*a+1))) := by
  by_cases fits : 2*m ≤ n
  · let indices := Finset.range (n-2*m+1)
    have ne : indices.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j,hj,least⟩ := indices.exists_min_image (fun i => f (i+2*m)-f i) ne
    have good : j+2*m ≤ n := by have := Finset.mem_range.mp hj; omega
    let c := f (j+2*m)-f j
    have bounds (i : ℕ) (hi : i+2*m ≤ n) :
        f i+c ≤ f (i+2*m) ∧ f (i+2*m) ≤ f i+c+1 := by
      have := least i (Finset.mem_range.mpr (by omega))
      have := bal i j hi good
      have := slope_bound f inc i (2*m) hi
      unfold c
      omega
    refine ⟨c/2,?_,?_⟩
    · intro i hi
      have := bounds i hi
      have := mm i hi
      omega
    · by_cases h : c%2=0
      · right; intro i hi; have := bounds i hi; omega
      · left; intro i hi; have := bounds i hi; omega
  · exact ⟨0,fun i hi => by omega,.inl (fun i hi => by omega)⟩

theorem double_anchor {f : ℕ → ℕ} {n m : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : ∀ i j, i+2*m ≤ n → j+2*m ≤ n →
      f (i+2*m)+f j ≤ f (j+2*m)+f i+1) (pm : 0 < m) (bound : 4*m ≤ n)
    (mm : ∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m)) :
    ∃ a s, s < m ∧
      ((∀ i, i+2*m ≤ n → f i+(2*a+1) ≤ f (i+2*m)) ∨
       (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+(2*a+1))) ∧
      ∀ i, 0 < i → i+2*m < n → (i%m = s ∨ (i+m-1)%m = s) →
        f (i+2*m)=f i+(2*a+1) := by
  obtain ⟨a,th,one⟩ := double_threshold inc bal mm
  let t := fun i => f (i+m) ≤ f i+a
  have flip (j : ℕ) (hj : j+2*m ≤ n) : t j ↔ ¬ t (j+m) := by
    unfold t
    rw [show j+m+m=j+2*m by omega,th j hj]
    omega
  obtain ⟨s,hs,ch⟩ := switch_residue pm (by omega) flip
  refine ⟨a,s,hs,one,?_⟩
  intro i l r he
  rcases he with e|e
  · exact (switch_pin inc th r (ch i (by omega) e)).1
  · rw [show i+m-1=i-1+m by omega,Nat.add_mod_right] at e
    have z := (switch_pin inc th (show i-1+2*m < n by omega) (ch (i-1) (by omega) e)).2
    rw [show i-1+1=i by omega] at z
    exact z

/-- A missing half-length m precludes two identical length-(2m-1)
factors separated by an odd displacement 2d+1. The m-block threshold
bits agree on the two copies. Translating a window of 2d+1 bits by m
therefore preserves their sum, but it also complements each bit. -/
theorem anchored_border {f : ℕ → ℕ} {n m d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : ∀ i j, i+2*m ≤ n → j+2*m ≤ n →
      f (i+2*m)+f j ≤ f (j+2*m)+f i+1) (_pm : 0 < m) (bound : 2*d+2*m ≤ n)
    (mm : ∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m))
    (per : ∀ i, i+2*d+1 < n → f (i+1)+f (i+2*d+1) = f i+f (i+2*d+2)) : False := by
  obtain ⟨b,hb,_⟩ := double_threshold inc bal mm
  let v := fun i => if f (i+m) ≤ f i+b then 1 else 0
  have anti (i : ℕ) (hi : i ≤ 2*d) : v i + v (i+m) = 1 := by
    have h := hb i (by omega)
    unfold v
    rw [show i+m+m=i+2*m by omega]
    split <;> split <;> omega
  have shift (i : ℕ) (hi : i+2*d+1 ≤ n) :
      f i + f (2*d+1) = f 0 + f (i+2*d+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := per i (by omega)
      rw [show i.succ+2*d+1=i+2*d+2 by omega]
      omega
  have agree (i : ℕ) (hi : i < m) : v (i+2*d+1) = v i := by
    have a := shift i (by omega)
    have c := shift (i+m) (by omega)
    unfold v
    rw [show i+2*d+1+m=i+m+2*d+1 by omega]
    split <;> split <;> omega
  let sums := fun j => ∑ i ∈ Finset.range j, v i
  have step (j : ℕ) : sums (j+1) = sums j + v j := Finset.sum_range_succ v j
  have zero : sums 0 = 0 := by simp [sums]
  have eq (i : ℕ) (hi : i ≤ m) :
      sums (i+2*d+1) = sums (2*d+1) + sums i := by
    induction i with
    | zero => simp only [Nat.zero_add,zero,Nat.add_zero]
    | succ i ih =>
      rw [show i.succ+2*d+1=i+2*d+1+1 by omega, step (i+2*d+1),
        agree i (by omega), ih (by omega), step i, Nat.add_assoc]
  have count (j : ℕ) (hj : j ≤ 2*d+1) :
      sums j + sums (j+m) = sums m + j := by
    induction j with
    | zero => simp only [Nat.zero_add,zero,Nat.add_zero]
    | succ j ih =>
      have := ih (by omega)
      have := anti j (by omega)
      rw [show j.succ+m=j+m+1 by omega,step j,step (j+m)]
      omega
  have a := eq m le_rfl
  have c := count (2*d+1) le_rfl
  rw [show 2*d+1+m=m+2*d+1 by omega] at c
  omega

/-- A succession of intervals of length 2m, on the same residue
modulo m, transfers a bound to a long interval. -/
theorem sum_limit {f : ℕ → ℕ} {n m a : ℕ}
    (_bound : (∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) ∨
      (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a))
    (u v k : ℕ) (hu : u+k*(2*m) < n) (hv : v+k*(2*m) ≤ n)
    (eq : ∀ i, i%(2*m)=u%(2*m) → u ≤ i → i+2*m < n → f (i+2*m)=f i+a) :
    f (u+k*(2*m))=f u+k*a ∧
      ((∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) → f v+k*a ≤ f (v+k*(2*m))) ∧
      ((∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a) → f (v+k*(2*m)) ≤ f v+k*a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hu hv
    obtain ⟨l,x,y⟩ := ih (by omega) (by omega)
    have t := eq (u+k*(2*m)) (by rw [Nat.add_mul_mod_self_right]) (by omega) hu
    rw [Nat.succ_mul k,Nat.succ_mul k,←Nat.add_assoc,←Nat.add_assoc v]
    refine ⟨by omega,?_,?_⟩
    · intro p
      have := x p
      have := p (v+k*(2*m)) (by omega)
      omega
    · intro p
      have := y p
      have := p (v+k*(2*m)) (by omega)
      omega

/-- Two adjacent classes modulo m give four distinct choices modulo 2m.
This leaves one after excluding any three prescribed starts. -/
theorem lift_avoid {m s : ℕ} (pm : 2 ≤ m) (sm : s < m) (z a b c : ℕ) :
    ∃ i, i < 2*m ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧
      ((i+z)%m=s ∨ (i+z+m-1)%m=s) := by
  have zm := Nat.mod_lt z (show 0 < m by omega)
  let r := if z%m ≤ s then s-z%m else s+m-z%m
  have rm : r < m := by unfold r; split <;> omega
  have key : (r+z)%m = s := by
    rw [← Nat.add_mod_mod]
    by_cases h : z%m ≤ s
    · rw [show r+z%m = s by unfold r; rw [if_pos h]; omega]
      exact Nat.mod_eq_of_lt sm
    · rw [show r+z%m = s+m by unfold r; rw [if_neg h]; omega,Nat.add_mod_right]
      exact Nat.mod_eq_of_lt sm
  let t := if r+1 = m then 0 else r+1
  have tm : t < m ∧ r ≠ t := by unfold t; split <;> omega
  have key2 : (t+z+m-1)%m = s := by
    unfold t
    split
    · rwa [show 0+z+m-1=r+z by omega]
    · rwa [show r+1+z+m-1=r+z+m by omega,Nat.add_mod_right]
  have four : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ (i=r ∨ i=r+m ∨ i=t ∨ i=t+m) := by
    by_contra! bad
    have e (i : ℕ) (p : i=r ∨ i=r+m ∨ i=t ∨ i=t+m) : i=a ∨ i=b ∨ i=c := by
      by_contra! h
      have := bad i h.1 h.2.1 h.2.2
      tauto
    have := e r (by tauto)
    have := e (r+m) (by tauto)
    have := e t (by tauto)
    have := e (t+m) (by tauto)
    omega
  obtain ⟨i,ia,ib,ic,q⟩ := four
  refine ⟨i,by omega,ia,ib,ic,?_⟩
  rcases q with rfl|rfl|rfl|rfl
  · exact .inl key
  · left
    rwa [show r+m+z=r+z+m by omega,Nat.add_mod_right]
  · exact .inr key2
  · right
    rwa [show t+m+z+m-1=t+z+m-1+m by omega,Nat.add_mod_right]

theorem outer_lift {m s e : ℕ} (pm : 2 ≤ m) (sm : s < m)
    (z : ℕ) (_ze : z ≤ e) (pe : 0 < e) :
    ∃ i y k, i+2 ≤ 2*m ∧ y+2 ≤ 2*m ∧ i+k*(2*m) = y+e ∧
      0 < i+z ∧ (z=e → y+2 < 2*m) ∧ ((i+z)%m=s ∨ (i+z+m-1)%m=s) := by
  obtain ⟨i,hi,io,iy,ix,good⟩ := lift_avoid pm sm z (2*m-1) ((2*m-1+e)%(2*m))
    (if z=e then (2*m-2+e)%(2*m) else 0)
  have dec := Nat.mod_add_div e (2*m)
  rw [Nat.mul_comm (2*m)] at dec
  have bound := Nat.mod_lt e (show 0 < 2*m by omega)
  have pair : ∃ y k, y < 2*m ∧ i+k*(2*m) = y+e := by
    by_cases h : i < e%(2*m)
    · refine ⟨i+2*m-e%(2*m),e/(2*m)+1,by omega,?_⟩
      rw [Nat.succ_mul]; omega
    · exact ⟨i-e%(2*m),e/(2*m),by omega,by omega⟩
  obtain ⟨y,k,hy,eq⟩ := pair
  have same := congrArg (fun x => x%(2*m)) eq
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi] at same
  have upper : y+2 ≤ 2*m := by
    by_contra bad
    rw [show y=2*m-1 by omega] at same
    exact iy same
  refine ⟨i,y,k,by omega,upper,eq,?_,?_,good⟩
  · split at ix <;> omega
  · intro eqz
    rw [if_pos eqz] at ix
    by_contra bad
    rw [show y=2*m-2 by omega] at same
    exact ix same

theorem pin_outer {f : ℕ → ℕ} {n m d a s : ℕ}
    (pm : 2 ≤ m) (sm : s < m) (pd : 0 < d) (span : 2*d+2*m ≤ n+2)
    (side : (∀ i, i+2*m ≤ n → f i+a ≤ f (i+2*m)) ∨
      (∀ i, i+2*m ≤ n → f (i+2*m) ≤ f i+a))
    (pin : ∀ i, 0 < i → i+2*m < n → (i%m = s ∨ (i+m-1)%m = s) →
      f (i+2*m) = f i+a)
    (z w : ℕ) (hz : z ≤ d) (hw : w ≤ d) :
    ∃ i y k : ℕ, i+2 ≤ 2*m ∧ y+2 ≤ 2*m ∧
      f (y+d+z) = f (i+z)+k*a ∧
      ((∀ x, x+2*m ≤ n → f x+a ≤ f (x+2*m)) → f (i+w)+k*a ≤ f (y+d+w)) ∧
      ((∀ x, x+2*m ≤ n → f (x+2*m) ≤ f x+a) → f (y+d+w) ≤ f (i+w)+k*a) := by
  obtain ⟨i,y,k,ui,uy,eq,loz,uz,cong⟩ := outer_lift pm sm z hz pd
  have fixed (j : ℕ) (hj : j%(2*m)=(i+z)%(2*m)) (lo : i+z ≤ j) (hi : j+2*m < n) :
      f (j+2*m)=f j+a := by
    have h : m ∣ 2*m := dvd_mul_left _ _
    have same : j%m = (i+z)%m := by
      have r := congrArg (fun x => x%m) hj
      simpa only [Nat.mod_mod_of_dvd _ h] using r
    apply pin j (by omega) hi
    rcases cong with first|second
    · exact .inl (same.trans first)
    · right
      rw [show j+m-1=j+(m-1) by omega, Nat.add_mod, same,←Nat.add_mod,
          show i+z+(m-1)=i+z+m-1 by omega]
      exact second
  have claim := sum_limit side (i+z) (i+w) k (by omega) (by omega) fixed
  rw [show i+z+k*(2*m)=y+d+z by omega,show i+w+k*(2*m)=y+d+w by omega] at claim
  exact ⟨i,y,k,ui,uy,claim⟩

/-- A narrow range for the double of m precludes strict separation
at either of the two paired widths, with different endpoint conventions. -/
theorem separation_impossible {f : ℕ → ℕ} {n m d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : ∀ i j, i+2*m ≤ n → j+2*m ≤ n →
      f (i+2*m)+f j ≤ f (j+2*m)+f i+1) (pm : 2 ≤ m) (le : m ≤ d) (span : 2*d+2*m ≤ n)
    (mm : (∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m))) :
    (∃ i j, 0 < i ∧ i+2*d < n ∧ 0 < j ∧ j+2*d < n ∧
      f i + f (j+2*d) ≤ f (i+d)+f (j+d)) ∧
    (∃ i j, 0 < i ∧ i+2*d < n ∧ 0 < j ∧ j+2*d < n ∧
      f (i+d)+f (j+d) ≤ f i + f (j+2*d)) ∧
    (∃ i j, i+2*(d+1) ≤ n ∧ j+2*(d+1) ≤ n ∧
      f i + f (j+2*(d+1)) ≤ f (i+(d+1))+f (j+(d+1))) ∧
    (∃ i j, i+2*(d+1) ≤ n ∧ j+2*(d+1) ≤ n ∧
      f (i+(d+1))+f (j+(d+1)) ≤ f i + f (j+2*(d+1))) := by
  obtain ⟨a,s,sm,side,pin⟩ := double_anchor inc bal (by omega : 0 < m) (by omega) mm
  have inner :
      (∃ i j, 0 < i ∧ i+2*d < n ∧ 0 < j ∧ j+2*d < n ∧
        f i + f (j+2*d) ≤ f (i+d)+f (j+d)) ∧
      (∃ i j, 0 < i ∧ i+2*d < n ∧ 0 < j ∧ j+2*d < n ∧
        f (i+d)+f (j+d) ≤ f i + f (j+2*d)) := by
    obtain ⟨i,y,k,li,ui,ly,uy,endHit,rise0,fall0⟩ :=
      pin_between pm sm span side pin d 0 le_rfl (by omega)
    obtain ⟨j,x,l,lj,uj,lx,ux,startHit,rise1,fall1⟩ :=
      pin_between pm sm span side pin 0 d (by omega) le_rfl
    simp only [Nat.add_zero,show y+d+d=y+2*d by omega,show x+d+d=x+2*d by omega] at *
    rcases side with h|h
    · have := rise0 h
      have := rise1 h
      exact ⟨⟨i,y,li,by omega,ly,by omega,by omega⟩,⟨j,x,lj,by omega,lx,by omega,by omega⟩⟩
    · have := fall0 h
      have := fall1 h
      exact ⟨⟨j,x,lj,by omega,lx,by omega,by omega⟩,⟨i,y,li,by omega,ly,by omega,by omega⟩⟩
  refine ⟨inner.1,inner.2,?_⟩
  let e := d+1
  have bound : 2*e+2*m ≤ n+2 := by unfold e; omega
  have pe : 0 < e := by unfold e; omega
  obtain ⟨i,y,k,ui,uy,endHit,rise0,fall0⟩ :=
    pin_outer pm sm pe bound side pin e 0 le_rfl (by omega)
  obtain ⟨j,x,l,uj,ux,startHit,rise1,fall1⟩ :=
    pin_outer pm sm pe bound side pin 0 e (by omega) le_rfl
  simp only [Nat.add_zero,show y+e+e=y+2*e by omega,show x+e+e=x+2*e by omega] at *
  unfold e at *
  rcases side with h|h
  · have := rise0 h
    have := rise1 h
    exact ⟨⟨i,y,by omega,by omega,by omega⟩,⟨j,x,by omega,by omega,by omega⟩⟩
  · have := fall0 h
    have := fall1 h
    exact ⟨⟨j,x,by omega,by omega,by omega⟩,⟨i,y,by omega,by omega,by omega⟩⟩

/-- Assume that whenever the two comparisons differ, the weight at
length 2d+1 has the parity of the sign, and that the inner comparison
is always positive. The
outer comparison is positive as well. The weights of the odd blocks
of length 2d+1 cannot change after hitting an even value. Thus they
occupy at most two consecutive levels and one width strictly separates
all left weights from all right weights. -/
theorem parity_positive {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (pd : 0 < d) (span : 2*d+4 ≤ n)
    (par : ∀ i, 0 < i → i+2*d < n →
      f i + f (i+2*d) ≠ f (i-1) + f (i+2*d+1) →
      ((2*f (i+d) < f i+f (i+2*d)) ↔ (f (i+2*d) + f (i-1)) % 2 = 1))
    (_md : (∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))) (me : (∀ i, i+2*(d+1) ≤ n → f i + f (i+2*(d+1)) ≠ 2*f (i+(d+1))))
    (pos : ∀ i, 0 < i → i+2*d < n → 2*f (i+d) < f i+f (i+2*d)) :
    (∀ i j, 0 < i → i+2*d < n → 0 < j → j+2*d < n →
      f (i+d) + f (j+d) < f i + f (j+2*d)) ∨
    (∀ i j, i+2*(d+1) ≤ n → j+2*(d+1) ≤ n →
      f (i+(d+1)) + f (j+(d+1)) < f i + f (j+2*(d+1))) := by
  let G := fun i => f (i+2*d) - f (i-1)
  have val (i : ℕ) (li : 0 < i) (ui : i+2*d ≤ n) :
      f (i-1)+G i = f (i+2*d) := by
    have h := slope_bound f inc (i-1) (2*d+1) (by omega)
    rw [show i-1+(2*d+1)=i+2*d by omega] at h
    unfold G
    omega
  have both (i : ℕ) (li : 0 < i) (ui : i+2*d < n) :
      f (i-1) ≤ f i ∧ f i ≤ f (i-1)+1 ∧
      f (i+2*d) ≤ f (i+2*d+1) ∧ f (i+2*d+1) ≤ f (i+2*d)+1 ∧
      2*f (i+d) < f i+f (i+2*d) ∧
      2*f (i+d) < f (i-1)+f (i+2*d+1) := by
    have l := inc (i-1) (by omega)
    rw [show i-1+1=i by omega] at l
    have r := inc (i+2*d) ui
    have v := me (i-1) (by omega)
    rw [show i-1+2*(d+1)=i+2*d+1 by omega, show i-1+(d+1)=i+d by omega] at v
    have p := pos i li ui
    exact ⟨l.1,l.2,r.1,r.2,p,by omega⟩
  have step (i : ℕ) (li : 0 < i) (ui : i+2*d < n) :
      G (i+1) = G i ∨ (G (i+1)%2=0 ∧ G (i+1) ≤ G i+1 ∧ G i ≤ G (i+1)+1) := by
    have h := both i li ui
    have a := val i li (by omega)
    have b := val (i+1) (by omega) (by omega)
    rw [show i+1+2*d=i+2*d+1 by omega,Nat.add_sub_cancel] at b
    by_cases eq : f i + f (i+2*d) = f (i-1) + f (i+2*d+1)
    · left
      omega
    · have := (par i li ui eq).mp (pos i li ui)
      omega
  have along (i j : ℕ) (li : 0 < i) (ij : i ≤ j) (uj : j+2*d < n) :
      G j = G i ∨ (G j%2=0 ∧ G j ≤ G i+1 ∧ G i ≤ G j+1) := by
    induction j, ij using Nat.le_induction with
    | base => exact .inl rfl
    | succ j ij ih =>
      have := ih (by omega)
      have := step j (by omega) (by omega)
      omega
  let S := Finset.Icc 1 (n-2*d-1)
  have ne : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨a,ha,least⟩ := S.exists_min_image G ne
  obtain ⟨la,ua⟩ := Finset.mem_Icc.mp ha
  have spanG (i : ℕ) (li : 0 < i) (ui : i+2*d < n) :
      G a ≤ G i ∧ G i ≤ G a+1 := by
    refine ⟨least i (Finset.mem_Icc.mpr ⟨li,by omega⟩),?_⟩
    rcases le_total a i with ai|ia
    · have := along a i la ai ui
      omega
    · have := along i a li ia (by omega)
      omega
  by_cases even : G a%2=0
  · right
    intro i j hi hj
    have bounds (k : ℕ) (hk : k+2*(d+1) ≤ n) :
        f (k+(d+1)) ≤ f k+G a/2 ∧ f (k+(d+1))+G a/2 < f (k+2*(d+1)) := by
      have a1 := val (k+1) (by omega) (by omega)
      have a2 := both (k+1) (by omega) (by omega)
      have a3 := spanG (k+1) (by omega) (by omega)
      rw [show k+1+d=k+(d+1) by omega,show k+1+2*d+1=k+2*(d+1) by omega] at a2
      rw [Nat.add_sub_cancel] at a1 a2
      omega
    have := bounds i hi
    have := bounds j hj
    omega
  · left
    intro i j li ui lj uj
    have bounds (k : ℕ) (lk : 0 < k) (uk : k+2*d < n) :
        f (k+d) ≤ f k+G a/2 ∧ f (k+d)+G a/2 < f (k+2*d) := by
      have := val k lk (by omega)
      have := both k lk uk
      have := spanG k lk uk
      omega
    have := bounds i li ui
    have := bounds j lj uj
    omega

/-- Reverse the inequalities by complementing the letters. -/
theorem parity_negative {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (pd : 0 < d) (span : 2*d+4 ≤ n)
    (par : ∀ i, 0 < i → i+2*d < n →
      f i + f (i+2*d) ≠ f (i-1) + f (i+2*d+1) →
      ((2*f (i+d) < f i+f (i+2*d)) ↔ (f (i+2*d) + f (i-1)) % 2 = 1))
    (md : (∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))) (me : (∀ i, i+2*(d+1) ≤ n → f i + f (i+2*(d+1)) ≠ 2*f (i+(d+1))))
    (neg : ∀ i, 0 < i → i+2*d < n → 2*f (i+d) > f i+f (i+2*d)) :
    (∀ i j, 0 < i → i+2*d < n → 0 < j → j+2*d < n →
      f (i+d) + f (j+d) > f i + f (j+2*d)) ∨
    (∀ i j, i+2*(d+1) ≤ n → j+2*(d+1) ≤ n →
      f (i+(d+1)) + f (j+(d+1)) > f i + f (j+2*(d+1))) := by
  let g := fun i => f 0+i-f i
  have total (i : ℕ) (hi : i ≤ n) : g i + f i = f 0 + i := by
    have h := slope_bound f inc 0 i (by omega)
    rw [Nat.zero_add] at h
    unfold g
    omega
  have path (i : ℕ) (hi : i < n) : g i ≤ g (i+1) ∧ g (i+1) ≤ g i+1 := by
    have := inc i hi
    have := total i (by omega)
    have := total (i+1) hi
    omega
  have same (t : ℕ) (absent : (∀ i, i+2*t ≤ n → f i + f (i+2*t) ≠ 2*f (i+t))) : (∀ i, i+2*t ≤ n → g i + g (i+2*t) ≠ 2*g (i+t)) := by
    intro i hi
    have := absent i hi
    have := total i (by omega)
    have := total (i+t) (by omega)
    have := total (i+2*t) hi
    omega
  have sg (i : ℕ) (li : 0 < i) (ui : i+2*d < n) :
      2*g (i+d) < g i+g (i+2*d) := by
    have := neg i li ui
    have := total i (by omega)
    have := total (i+d) (by omega)
    have := total (i+2*d) (by omega)
    omega
  have pg (i : ℕ) (li : 0 < i) (ui : i+2*d < n)
      (ne : g i + g (i+2*d) ≠ g (i-1) + g (i+2*d+1)) :
      (2*g (i+d) < g i+g (i+2*d)) ↔ (g (i+2*d) + g (i-1)) % 2 = 1 := by
    have := total (i-1) (by omega)
    have := total i (by omega)
    have := total (i+2*d) (by omega)
    have := total (i+2*d+1) (by omega)
    have eq := par i li ui (by omega)
    have := sg i li ui
    have := neg i li ui
    omega
  rcases parity_positive path pd span pg (same d md) (same (d+1) me) sg with h|h
  · left
    intro i j li ui lj uj
    have := h i j li ui lj uj
    have := total i (by omega)
    have := total (i+d) (by omega)
    have := total (j+d) (by omega)
    have := total (j+2*d) (by omega)
    omega
  · right
    intro i j hi hj
    have := h i j hi hj
    have := total i (by omega)
    have := total (i+(d+1)) (by omega)
    have := total (j+(d+1)) (by omega)
    have := total (j+2*(d+1)) (by omega)
    omega

/-- If a parity change at j takes the parity from the sign to its
opposite, and a sign switch always leaves the old sign as the parity,
then a parity change forces the sign to be constant. -/
theorem sign_lock (S G : ℕ → ℕ) {r t : ℕ} (lt : 0 < t) (ut : t ≤ r)
    (move : ∀ j, 0 < j → j ≤ r → G (j-1) ≠ G j → G (j-1) = S j ∧ G j ≠ S j)
    (sw : ∀ j, 0 < j → j < r → S j ≠ S (j+1) → G j = S j)
    (old : G (t-1) = S t) (new : G t ≠ S t) :
    ∀ j, 0 < j → j ≤ r → S j = S t := by
  have left (j : ℕ) (lj : 0 < j) (uj : j ≤ t) : S j = S t ∧ G (j-1) = S t := by
    induction j using (measure (fun k => t-k)).wf.induction with
    | h j ih =>
      by_cases same : j = t
      · subst j
        exact ⟨rfl,old⟩
      obtain ⟨a,b⟩ := ih (j+1) (show t-(j+1) < t-j by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at b
      have c : S j = S t := by
        by_contra bad
        exact bad ((sw j lj (by omega) (by rwa [a])).symm.trans b)
      refine ⟨c,?_⟩
      by_contra bad
      exact (move j lj (by omega) (by rwa [b])).2 (b.trans c.symm)
  have right (j : ℕ) (lj : t ≤ j) (uj : j ≤ r) : S j = S t ∧ G j ≠ S t := by
    induction j, lj using Nat.le_induction with
    | base => exact ⟨rfl,new⟩
    | succ j le ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have c : S (j+1) = S t := by
        by_contra bad
        exact b ((sw j (by omega) uj (by rw [a]; exact Ne.symm bad)).trans a)
      refine ⟨c,?_⟩
      intro e
      have ne : G (j+1-1) ≠ G (j+1) := by rw [Nat.add_sub_cancel,e]; exact b
      have h := (move (j+1) (by omega) uj ne).1
      rw [Nat.add_sub_cancel,c] at h
      exact b h
  intro j lj uj
  rcases le_total j t with l|l
  · exact (left j lj l).1
  · exact (right j l uj).1

/-- A switch forces the parity at its center to equal the old sign. -/
theorem parity_switch {b b' c c' y z : ℕ}
    (l : b ≤ b' ∧ b' ≤ b+1) (r : y ≤ z ∧ z ≤ y+1)
    (mid : c ≤ c' ∧ c' ≤ c+1)
    (ne : b+y ≠ 2*c) (ne' : b'+z ≠ 2*c') :
    (if 2*c < b+y then 1 else 0) ≠ (if 2*c' < b'+z then 1 else 0) →
      (b+z)%2 = (if 2*c < b+y then 1 else 0) := by
  split <;> split <;> omega

/-- Mixed comparison signs at consecutive missing half-lengths give
an odd period if changes of odd-block weight are aligned to the sign. -/
theorem parity_period {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (pd : 0 < d) (span : 2*d+4 ≤ n)
    (par : ∀ i, 0 < i → i+2*d < n →
      f i + f (i+2*d) ≠ f (i-1) + f (i+2*d+1) →
        ((2*f (i+d) < f i+f (i+2*d)) ↔ (f (i+2*d) + f (i-1)) % 2 = 1))
    (md : (∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))) (_me : (∀ i, i+2*(d+1) ≤ n → f i + f (i+2*(d+1)) ≠ 2*f (i+(d+1))))
    (pos : ∃ i, 0 < i ∧ i+2*d < n ∧ 2*f (i+d) < f i+f (i+2*d))
    (neg : ∃ i, 0 < i ∧ i+2*d < n ∧ f i+f (i+2*d) < 2*f (i+d)) :
    ∀ i, i+2*d+1 < n → f (i+1)+f (i+2*d+1) = f i+f (i+2*d+2)
    := by
  let S := fun j => if 2*f (j+d) < f j+f (j+2*d) then (1 : ℕ) else 0
  let G := fun j => (f j+f (j+2*d+1))%2
  let r := n-2*d-1
  have fit (j : ℕ) : j ≤ r ↔ j+2*d < n := by unfold r; omega
  have change (j : ℕ) (lj : 0 < j) (uj : j ≤ r)
      (neq : f j+f (j+2*d) ≠ f (j-1)+f (j+2*d+1)) :
      G (j-1) = S j ∧ G j ≠ S j := by
    have u := (fit j).mp uj
    have left := inc (j-1) (by omega)
    rw [show j-1+1=j by omega] at left
    have right := inc (j+2*d) u
    have sign := par j lj u neq
    unfold G S
    rw [show j-1+2*d+1=j+2*d by omega]
    split <;> omega
  have move (j : ℕ) (lj : 0 < j) (uj : j ≤ r) (diff : G (j-1) ≠ G j) :
      G (j-1) = S j ∧ G j ≠ S j := by
    apply change j lj uj
    intro eq
    unfold G at diff
    rw [show j-1+2*d+1=j+2*d by omega] at diff
    omega
  have sw (j : ℕ) (lj : 0 < j) (uj : j < r) :
      S j ≠ S (j+1) → G j = S j := by
    have u := (fit (j+1)).mp uj
    have mid := inc (j+d) (by omega)
    rw [show j+d+1=j+1+d by omega] at mid
    have next := md (j+1) (by omega)
    rw [show j+1+2*d=j+2*d+1 by omega] at next
    unfold S
    rw [show j+1+2*d=j+2*d+1 by omega]
    exact parity_switch (inc j (by omega)) (inc (j+2*d) (by omega))
      mid (md j (by omega)) next
  intro i hi
  by_contra neq
  have ui := (fit (i+1)).mpr (by omega)
  obtain ⟨old,new⟩ := change (i+1) (by omega) ui (by
    rw [Nat.add_sub_cancel,show i+1+2*d=i+2*d+1 by omega]
    exact neq)
  have all := sign_lock S G (Nat.succ_pos i) ui move sw old new
  obtain ⟨a,la,ua,pa⟩ := pos
  obtain ⟨b,lb,ub,nb⟩ := neg
  have clash := (all a la ((fit a).mpr ua)).trans (all b lb ((fit b).mpr ub)).symm
  unfold S at clash
  rw [if_pos pa,if_neg (not_lt.mpr nb.le)] at clash
  omega

/-- Missing half-lengths m,d,d+1 require either a range at least
two at length 2m or a violation of the parity rule for the two
comparisons. Unlike the earlier lemma, this does not require any
global control of weights at or near d. -/
theorem triple_parity {f : ℕ → ℕ} {n m d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (bal : ∀ i j, i+2*m ≤ n → j+2*m ≤ n →
      f (i+2*m)+f j ≤ f (j+2*m)+f i+1)
    (par : ∀ i, 0 < i → i+2*d < n →
      f i + f (i+2*d) ≠ f (i-1) + f (i+2*d+1) →
      ((2*f (i+d) < f i+f (i+2*d)) ↔ (f (i+2*d) + f (i-1)) % 2 = 1))
    (pm : 0 < m) (le : m ≤ d) (span : 2*d+2*m ≤ n)
    (mm : (∀ i, i+2*m ≤ n → f i + f (i+2*m) ≠ 2*f (i+m))) (md : (∀ i, i+2*d ≤ n → f i + f (i+2*d) ≠ 2*f (i+d))) (me : (∀ i, i+2*(d+1) ≤ n → f i + f (i+2*(d+1)) ≠ 2*f (i+(d+1)))) : False := by
  by_cases one : m=1
  · subst m
    exact miss_one inc (by omega) mm md me
  have pd : 0 < d := by omega
  have four : 2*d+4 ≤ n := by omega
  obtain ⟨⟨i,j,li,ui,lj,uj,h⟩,⟨a,b,la,ua,lb,ub,g⟩,⟨r,s,ur,us,k⟩,⟨x,y,ux,uy,q⟩⟩ :=
    separation_impossible inc bal (by omega) le span mm
  apply anchored_border inc bal pm span mm
  apply parity_period inc pd four par md me
  · by_contra! no
    have neg (t : ℕ) (lt : 0 < t) (ut : t+2*d < n) :
        2*f (t+d) > f t+f (t+2*d) :=
      lt_of_le_of_ne (no t lt ut) (md t (by omega))
    rcases parity_negative inc pd four par md me neg with inner|outer
    · exact (not_lt_of_ge g) (inner a b la ua lb ub)
    · exact (not_lt_of_ge q) (outer x y ux uy)
  · by_contra! no
    have pos (t : ℕ) (lt : 0 < t) (ut : t+2*d < n) :
        2*f (t+d) < f t+f (t+2*d) :=
      lt_of_le_of_ne (no t lt ut) (Ne.symm (md t (by omega)))
    rcases parity_positive inc pd four par md me pos with inner|outer
    · exact (not_lt_of_ge h) (inner i j li ui lj uj)
    · exact (not_lt_of_ge k) (outer r s ur us)

/-- The absolute sum of the two comparisons can be arbitrary except
for 1 modulo 4. This simple sufficient condition permits differences
of arbitrarily large magnitude at the common centers. -/
theorem test_parity {f : ℕ → ℕ} {n d : ℕ}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (test : ∀ i, 0 < i → i+2*d < n →
      (((f i+f (i+2*d)+f (i-1)+f (i+2*d+1) : ℕ) : ℤ) - 4*f (i+d)).natAbs % 4 ≠ 1) :
    ∀ i, 0 < i → i+2*d < n →
      f i + f (i+2*d) ≠ f (i-1) + f (i+2*d+1) →
        ((2*f (i+d) < f i+f (i+2*d)) ↔ (f (i+2*d) + f (i-1)) % 2 = 1) := by
  intro i li ui ne
  have l := inc (i-1) (by omega)
  rw [show i-1+1=i by omega] at l
  have r := inc (i+2*d) ui
  have h := test i li ui
  omega

/-- Assign a label to every type. Label j below the first gap m
corresponds to half-length j. Label j at or above m corresponds to
the pair 2j-m, 2j-m+1. A nonrepresentative type at width r
uses the label r + m/2 instead. -/
theorem label_gap (w : List Bool) (m k : ℕ) (small : numNonequiv w < k)
    (first : ∀ r, 0 < r → r < m →
      ¬ (∀ i, i+2*r ≤ w.length →
        (w.take i).count true + (w.take (i+2*r)).count true ≠ 2*(w.take (i+r)).count true)) :
    let f := fun i => (w.take i).count true
    let missing := fun r => ∀ i, i+2*r ≤ w.length → f i + f (i+2*r) ≠ 2*f (i+r)
    ∃ j, m ≤ j ∧ j ≤ k ∧ missing (2*j-m) ∧ missing (2*j-m+1) ∧
      ∀ u ∈ abSq w, ∀ v ∈ abSq w,
        u.length = 2*(j-m/2) → v.length = 2*(j-m/2) → u.Perm v := by
  classical
  intro f missing
  let T := ((↑) : List Bool → Multiset Bool) '' abSq w
  let available (r : ℕ) := ∃ s ∈ T, s.card/2 = r
  let rep (r : ℕ) : Multiset Bool :=
    if h : available r then Classical.choose h else 0
  have pick (r : ℕ) (h : available r) : rep r ∈ T ∧ (rep r).card/2 = r := by
    unfold rep
    rw [dif_pos h]
    exact Classical.choose_spec h
  let code := fun s : Multiset Bool =>
    let r := s.card/2
    if s = rep r then (if r < m then r else (r+m)/2) else r+m/2
  have fin : T.Finite := (squareSet_finite w).image _
  have notall : ¬ (↑(Finset.Icc 1 k) : Set ℕ) ⊆ code '' T := by
    intro sub
    have count := (Set.ncard_le_ncard sub (fin.image code)).trans (Set.ncard_image_le fin)
    rw [Set.ncard_coe_finset,Nat.card_Icc] at count
    exact small.not_ge (by simpa [T,numNonequiv] using count)
  obtain ⟨j,hj,no⟩ := Set.not_subset.mp notall
  obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hj
  have absent (r : ℕ) (pr : 0 < r)
      (key : (if r < m then r else (r+m)/2) = j) : missing r := by
    intro i hi eq
    have lo : f i ≤ f (i+r) := (slope_bound f (inc w true) i r (by omega)).1
    obtain ⟨z,hz,l,_⟩ := tally (w:=w) (a:=true) (i:=i) (x:=f (i+r)-f i) pr hi
      (show f (i+r) = f i+(f (i+r)-f i) by omega)
      (show f (i+2*r) = f (i+r)+(f (i+r)-f i) by omega)
    have e : (↑z : Multiset Bool).card/2 = r := by rw [Multiset.coe_card,l]; omega
    obtain ⟨mem,card⟩ := pick r ⟨↑z,⟨z,hz,rfl⟩,e⟩
    apply no
    refine ⟨rep r,mem,?_⟩
    simpa only [code,card,if_true] using key
  by_cases lt : j < m
  · exact False.elim (first j pos lt (absent j pos (if_pos lt)))
  · refine ⟨j,by omega,le,absent _ (by omega) ?_,absent _ (by omega) ?_,?_⟩
    · rw [if_neg (by omega : ¬ 2*j-m < m)]
      omega
    · rw [if_neg (by omega : ¬ 2*j-m+1 < m)]
      omega
    · have unique (u : List Bool) (hu : u ∈ abSq w) (lu : u.length = 2*(j-m/2)) :
          (↑u : Multiset Bool) = rep (j-m/2) := by
        by_contra ne
        have card : (↑u : Multiset Bool).card/2 = j-m/2 := by rw [Multiset.coe_card,lu]; omega
        apply no
        refine ⟨↑u,⟨u,hu,rfl⟩,?_⟩
        simp only [code,card,if_neg ne]
        omega
      intro u hu v hv lu lv
      exact Multiset.coe_eq_coe.mp ((unique u hu lu).trans (unique v hv lv).symm)

namespace Repetition

variable {f : Nat → Nat} {i j n L h t d H : Nat}

theorem values (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fit : i+t ≤ n) :
    f (i+t) = f i + (f (i+t) - f i) ∧ (f (i+t) - f i) ≤ t := by
  have bound : f i ≤ f (i+t) ∧ f (i+t) ≤ f i + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih (by omega)
      have := inc (i+t) (by omega)
      rw [show i+t.succ=i+t+1 by omega]
      omega

  omega

theorem cut (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fit : i+L ≤ n) (ht : t ≤ L) :
    (f (i+L) - f i) = (f (i+t) - f i) + (f ((i+t)+(L-t)) - f (i+t)) := by
  have := values inc fit
  have := values (t:=t) (i:=i) inc (by omega)
  have aux := values (t:=L-t) (i:=i+t) inc (by omega)
  rw [show i+t+(L-t)=i+L by omega] at aux
  rw [show i+t+(L-t)=i+L by omega]
  omega

theorem separate_end (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fit : i+L ≤ n) (ht : t ≤ L) :
    (f (i+L) - f i) = (f (i+(L-t)) - f i) + (f ((i+L-t)+t) - f (i+L-t)) := by
  have eq := cut (t:=L-t) inc fit (by omega)
  rw [show i + (L-t) = i+L-t by omega, show L-(L-t)=t by omega] at eq
  rw [show i + (L-t) = i+L-t by omega]
  exact eq

theorem small (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fit : i+L ≤ n) (ht : t ≤ L) :
    (f (i+t) - f i) ≤ (f (i+L) - f i) ∧ (f ((i+L-t)+t) - f (i+L-t)) ≤ (f (i+L) - f i) := by
  have := cut inc fit ht
  have := separate_end inc fit ht
  omega

/-- Compare either end of either extremal factor with either end
of the other factor. The complements also differ by at most two. -/
theorem extremes (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (prev : ∀ t, t < L → (∀ i j, i+t ≤ n → j+t ≤ n → (f (i+t) - f i) ≤ (f (j+t) - f j) + 2))
    (fi : i+L ≤ n) (fj : j+L ≤ n) (gap : (f (i+L) - f i) + 3 ≤ (f (j+L) - f j))
    (p : 0 < h) (less : h < L) :
    ((f (i+h) - f i) ≤ (f ((i+L-h)+h) - f (i+L-h)) + 1 ∧ (f ((i+L-h)+h) - f (i+L-h)) ≤ (f (i+h) - f i) + 1) ∧ ((f (j+h) - f j) ≤ (f ((j+L-h)+h) - f (j+L-h)) + 1 ∧ (f ((j+L-h)+h) - f (j+L-h)) ≤ (f (j+h) - f j) + 1) ∧
    (f (i+h) - f i) < (f (j+h) - f j) ∧ (f ((i+L-h)+h) - f (i+L-h)) < (f ((j+L-h)+h) - f (j+L-h)) := by
  have := cut inc fi (Nat.le_of_lt less)
  have := cut inc fj (Nat.le_of_lt less)
  have := separate_end inc fi (Nat.le_of_lt less)
  have := separate_end inc fj (Nat.le_of_lt less)
  have fwd := prev h less
  have bwd := prev (L-h) (by omega)
  have := fwd j i (by omega) (by omega)
  have := fwd j (i+L-h) (by omega) (by omega)
  have := fwd (j+L-h) i (by omega) (by omega)
  have := fwd (j+L-h) (i+L-h) (by omega) (by omega)
  have := bwd j i (by omega) (by omega)
  have := bwd j (i+h) (by omega) (by omega)
  have := bwd (j+h) i (by omega) (by omega)
  have := bwd (j+h) (i+h) (by omega) (by omega)

  omega

/- After trimming b bits of weight c from each end, and a further
t bits of weight e from either end, the surviving word weighs 2q.
Close end weights ensure that one of the two choices is a square. -/
set_option maxHeartbeats 1600000 in
theorem extract {b c q e : Nat} (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fi : i+L ≤ n)
    (size : L = 2*(h+b)+t) (ph : 0 < h)
    (close : ((f (i+(h+b)) - f i) ≤ (f ((i+L-(h+b))+(h+b)) - f (i+L-(h+b))) + 1 ∧ (f ((i+L-(h+b))+(h+b)) - f (i+L-(h+b))) ≤ (f (i+(h+b)) - f i) + 1))
    (left : (f (i+b) - f i) = c) (right : (f ((i+L-b)+b) - f (i+L-b)) = c)
    (ltrim : (f (i+(b+t)) - f i) = e) (rtrim : (f ((i+L-(b+t))+(b+t)) - f (i+L-(b+t))) = e)
    (total : (f (i+L) - f i) = 2*q+c+e)
    (mid : (f ((i+(h+b))+t) - f (i+(h+b))) + 2*c + 2*q ≤ (f (i+L) - f i) + 1 ∧
      (f (i+L) - f i) ≤ (f ((i+(h+b))+t) - f (i+(h+b))) + 2*c + 2*q + 1) :
    (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+q ∧ f (i+2*h) = f (i+h)+q) := by
  have midVal := values (i:=i+(h+b)) (t:=t) inc (by omega)
  have a := values inc fi
  have lo := values (i:=i) (t:=h+b) inc (by omega)
  have hi := values (i:=i+L-(h+b)) (t:=h+b) inc (by omega)
  rw [show i+(h+b)+t=i+L-(h+b) by omega] at midVal
  rw [show i+L-(h+b)+(h+b)=i+L by omega] at hi
  have := congrArg f (show i+(h+b)+t=i+L-(h+b) by omega)
  have := congrArg f (show i+L-(h+b)+(h+b)=i+L by omega)
  have := congrArg f (show i+L-(b+t)+(b+t)=i+L by omega)
  have := congrArg f (show i+L-b+b=i+L by omega)
  have which : (f (i+(h+b)) - f i) = q+c ∨ (f ((i+L-(h+b))+(h+b)) - f (i+L-(h+b))) = q+c := by

    omega
  rcases which with good|good
  · refine ⟨i+b,by omega,?_,?_⟩
    · have := values (i:=i) (t:=b) inc (by omega)
      rw [show i+b+h=i+(h+b) by omega]
      omega
    · have aux := values (i:=i+L-(b+t)) (t:=b+t) inc (by omega)
      rw [show i+L-(b+t)+(b+t)=i+L by omega] at aux
      rw [show i+b+h=i+(h+b) by omega, show i+b+2*h=i+L-(b+t) by omega]
      omega
  · refine ⟨i+(b+t),by omega,?_,?_⟩
    · have := values (i:=i) (t:=b+t) inc (by omega)
      rw [show i+(b+t)+h=i+L-(h+b) by omega]
      omega
    · have aux := values (i:=i+L-b) (t:=b) inc (by omega)
      rw [show i+L-b+b=i+L by omega] at aux
      rw [show i+(b+t)+h=i+L-(h+b) by omega,show i+(b+t)+2*h=i+L-b by omega]
      omega

theorem sparse_le (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (sp : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1)) (dn : d ≤ n)
    (le : h ≤ d) (fit : i+h ≤ n) : (f (i+h) - f i) ≤ 1 := by
  by_cases a : i+d ≤ n
  · exact Nat.le_trans (small inc a le).1 (sp i a)
  · have b := sp (n-d) (by omega)
    have aux := (small (i:=n-d) (L:=d) (t:=n-i) inc (by omega) (by omega)).2
    rw [show n-d+d-(n-i)=i by omega] at aux
    have := (small (i:=i) (L:=n-i) (t:=h) inc (by omega) (by omega)).1
    omega

theorem choose_gap (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (sp : (∀ i, i+2 ≤ n → (f (i+2) - f i) ≤ 1))
    (fj : j+L ≤ n) (many : 3 ≤ (f (j+L) - f j)) :
    ∃ d, 2 ≤ d ∧ 2*d < L ∧ (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1) ∧ ∃ i, i+(d+1) ≤ n ∧ 2 ≤ (f (i+(d+1)) - f i) := by
  have length := values inc fj
  have bound {r : Nat} (hr : r ≤ L) (sd : (∀ i, i+r ≤ n → (f (i+r) - f i) ≤ 1)) : 2*r < L := by
    by_cases large : 2*r < L
    · exact large
    · have := cut inc fj hr
      have := sd j (by omega)
      have := sparse_le (h:=L-r) (i:=j+r) inc sd (by omega) (by omega) (by omega)
      omega
  have go (a r : Nat) (lo : 2 ≤ r) (le : r ≤ L) (room : L ≤ r+a) (sd : (∀ i, i+r ≤ n → (f (i+r) - f i) ≤ 1)) :
      ∃ d, 2 ≤ d ∧ 2*d < L ∧ (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1) ∧ ∃ i, i+(d+1) ≤ n ∧ 2 ≤ (f (i+(d+1)) - f i) := by
    induction a generalizing r with
    | zero => have := bound le sd; omega
    | succ a ih =>
      have lt := bound le sd
      by_cases up : (∀ i, i+(r+1) ≤ n → (f (i+(r+1)) - f i) ≤ 1)
      · exact ih (r+1) (by omega) (by omega) (by omega) up
      · refine ⟨r,lo,lt,sd,?_⟩
        exact Classical.byContradiction (fun none =>
          up (fun i fit => Nat.le_of_not_lt (fun big => none ⟨i,fit,by omega⟩)))
  exact go L 2 (by omega) (by omega) (by omega) sp

/-- A closest pair of ones yields a square with a single one per half. -/
theorem closest (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (sd : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1)) (pd : 2 ≤ d)
    (dn : 2*d < n) (fi : i+(d+1) ≤ n) (two : 2 ≤ (f (i+(d+1)) - f i)) :
    (∃ i, i+2*((d+2)/2) ≤ n ∧ f (i+((d+2)/2)) = f i+1 ∧ f (i+2*((d+2)/2)) = f (i+((d+2)/2))+1) := by
  let z := (d+2)/2
  change (∃ i, i+2*z ≤ n ∧ f (i+z) = f i+1 ∧ f (i+2*z) = f (i+z)+1)
  have pattern (a : Nat) (fit : a+2*z ≤ n) (inner : a ≤ i) (right : i+(d+1) ≤ a+2*z) :
      f (a+z) = f a+1 ∧ f (a+2*z) = f (a+z)+1 := by
    have l := values (i:=a) (t:=i-a) inc (by omega)
    rw [show a+(i-a)=i by omega] at l
    have r := values (i:=i+(d+1)) (t:=a+2*z-(i+(d+1))) inc (by omega)
    rw [show i+(d+1)+(a+2*z-(i+(d+1)))=a+2*z by omega] at r
    have := values inc fi
    have := sparse_le (i:=a) (h:=z) inc sd (by omega) (by unfold z; omega) (by omega)
    have := sparse_le (i:=a+z) (h:=z) inc sd (by omega) (by unfold z; omega) (by omega)
    have := values (i:=a) (t:=z) inc (by omega)
    have b := values (i:=a+z) (t:=z) inc (by omega)
    rw [show a+z+z=a+2*z by omega] at b
    have := congrArg f (show a+z+z=a+2*z by omega)
    omega
  let a := min i (n-2*z)
  have fit : a+2*z ≤ n := by unfold a z; omega
  exact ⟨a,fit,pattern a fit (by unfold a; omega) (by unfold a z; omega)⟩

theorem dense (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (one : (∀ h, 0 < h → h ≤ H → ∀ x y, (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) → (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y)) (sd : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1))
    (pd : 2 ≤ d) (dn : 2*d < n) (dh : d ≤ H)
    (pair : ∃ i, i+(d+1) ≤ n ∧ 2 ≤ (f (i+(d+1)) - f i))
    (le : d+2 ≤ t) (fit : i+t ≤ n) : 1 ≤ (f (i+t) - f i) := by
  rcases pair with ⟨a,fa,two⟩
  have a1 := closest inc sd pd dn fa two
  let z := (d+2)/2
  have nz : 0 < z := by unfold z; omega
  have zh : z ≤ H := by unfold z; omega
  have zt : 2*z ≤ t := by unfold z; omega
  apply Nat.le_of_not_lt
  intro smallW
  have a0 : (∃ i, i+2*z ≤ n ∧ f (i+z) = f i+0 ∧ f (i+2*z) = f (i+z)+0) := by
    have := (small (t:=z) inc fit (by omega)).1
    have := (small inc fit zt).1
    have := values (i:=i) (t:=z) inc (by omega)
    have := values (i:=i) (t:=2*z) inc (by omega)
    exact ⟨i,by omega,by omega,by omega⟩
  have := one z nz zh 0 1 a0 a1
  omega

theorem twice (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (sp : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1)) (dn : d ≤ n)
    (le : t ≤ 2*d) (fit : i+t ≤ n) : (f (i+t) - f i) ≤ 2 := by
  by_cases s : t ≤ d
  · have := sparse_le inc sp dn s fit
    omega
  · have := cut (t:=d) inc fit (by omega)
    have := sp i (by omega)
    have := sparse_le (h:=t-d) (i:=i+d) inc sp dn (by omega) (by omega)
    omega

/-- Both ends of X have d zeros and both ends of Y have one one
at every positive length through d. -/
theorem edges (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (sd : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1)) (dn : d ≤ n)
    (prev : ∀ t, t < L → (∀ i j, i+t ≤ n → j+t ≤ n → (f (i+t) - f i) ≤ (f (j+t) - f j) + 2))
    (fi : i+L ≤ n) (fj : j+L ≤ n) (gap : (f (i+L) - f i) + 3 ≤ (f (j+L) - f j))
    (p : 0 < h) (less : h < L) (le : h ≤ d) :
    (f (i+h) - f i) = 0 ∧ (f ((i+L-h)+h) - f (i+L-h)) = 0 ∧
    (f (j+h) - f j) = 1 ∧ (f ((j+L-h)+h) - f (j+L-h)) = 1 := by
  have ⟨_,_,b,c⟩ := extremes inc prev fi fj gap p less
  have := sparse_le (i:=j) inc sd dn le (by omega)
  have := sparse_le (i:=j+L-h) inc sd dn le (by omega)
  omega

theorem extract_zero {e q : Nat} (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (fi : i+L ≤ n)
    (size : L = 2*h+t) (ph : 0 < h) (close : ((f (i+h) - f i) ≤ (f ((i+L-h)+h) - f (i+L-h)) + 1 ∧ (f ((i+L-h)+h) - f (i+L-h)) ≤ (f (i+h) - f i) + 1))
    (ltrim : (f (i+t) - f i) = e) (rtrim : (f ((i+L-t)+t) - f (i+L-t)) = e)
    (total : (f (i+L) - f i) = 2*q+e)
    (mid : (f ((i+h)+t) - f (i+h)) ≤ e+1 ∧ e ≤ (f ((i+h)+t) - f (i+h))+1) :
    (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+q ∧ f (i+2*h) = f (i+h)+q) := by
  have z (k : Nat) : (f (k+0) - f k) = 0 := by simp
  exact extract (b:=0) (c:=0) (t:=t) (e:=e) inc fi size ph close (z _) (z _)
    (by simpa using ltrim) (by simpa using rtrim) (by omega) (by simp only [Nat.add_zero]; omega)

theorem contradiction_even (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (one : (∀ h, 0 < h → h ≤ H → ∀ x y, (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) → (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y))
    (sp : (∀ i, i+2 ≤ n → (f (i+2) - f i) ≤ 1)) (prev : ∀ t, t < L → (∀ i j, i+t ≤ n → j+t ≤ n → (f (i+t) - f i) ≤ (f (j+t) - f j) + 2))
    (fi : i+L ≤ n) (fj : j+L ≤ n) (gap : (f (i+L) - f i) + 3 = (f (j+L) - f j))
    (size : L ≤ 2*H+2) (par : (f (i+L) - f i) % 2 = 0) : False := by
  have := values inc fj
  let t := 2 - L%2
  let h := (L-t)/2
  let q := (f (i+L) - f i)/2
  have ht : 1 ≤ t ∧ t ≤ 2 := by unfold t; omega
  have eq : L = 2*h+t := by unfold h t; omega
  have ph : 0 < h := by omega
  have ⟨a,b,c,e⟩ := edges inc sp (by omega) prev fi fj (Nat.le_of_eq gap)
    ht.1 (by omega) ht.2
  have ⟨u,v,_⟩ := extremes inc prev fi fj (Nat.le_of_eq gap) ph (by omega)
  have l := sparse_le (i:=i+h) inc sp (by omega) ht.2 (by omega)
  have r := sparse_le (i:=j+h) inc sp (by omega) ht.2 (by omega)
  have low := extract_zero (q:=q) inc fi eq ph u a b (by unfold q; omega) (by omega)
  have high := extract_zero (q:=q+1) inc fj eq ph v c e (by unfold q; omega) (by omega)
  have := one h ph (by omega) _ _ low high
  omega

theorem contradiction_odd {b : Nat} (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (one : (∀ h, 0 < h → h ≤ H → ∀ x y, (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) → (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y))
    (sp : (∀ i, i+d ≤ n → (f (i+d) - f i) ≤ 1)) (pd : 2 ≤ d) (big : 2*d < L)
    (prev : ∀ t, t < L → (∀ i j, i+t ≤ n → j+t ≤ n → (f (i+t) - f i) ≤ (f (j+t) - f j) + 2))
    (fi : i+L ≤ n) (fj : j+L ≤ n) (gap : (f (i+L) - f i) + 3 = (f (j+L) - f j))
    (size : L ≤ 2*H+2) (par : (f (i+L) - f i) % 2 = 1)
    (pb : 1 ≤ b) (bd : b ≤ d) (eq : L = 2*h+(d+b))
    (pos : ∀ x, x+(d+b) ≤ n → 1 ≤ (f (x+(d+b)) - f x)) : False := by
  have dn : d ≤ n := by omega
  have ph : 0 < h := by omega
  have ⟨a,c,e,g⟩ := edges inc sp dn prev fi fj (Nat.le_of_eq gap)
    (h:=d) (by omega) (by omega) (by omega)
  have ⟨_,_,z,y⟩ := edges inc sp dn prev fi fj (Nat.le_of_eq gap)
    (h:=b) (by omega) (by omega) bd
  have l : (f (i+(d+b)) - f i) = 1 := by
    have := pos i (by omega)
    have := cut (i:=i) (L:=d+b) (t:=d) inc (by omega) (by omega)
    rw [show d+b-d=b by omega] at this
    have := sparse_le (i:=i+d) inc sp dn bd (by omega)
    omega
  have r : (f ((i+L-(d+b))+(d+b)) - f (i+L-(d+b))) = 1 := by
    have := pos (i+L-(d+b)) (by omega)
    have aux := separate_end (i:=i+L-(d+b)) (L:=d+b) (t:=d) inc (by omega) (by omega)
    rw [show d+b-d=b by omega,show i+L-(d+b)+(d+b)=i+L by omega] at aux
    have := congrArg f (show i+L-(d+b)+(d+b)=i+L by omega)
    have := congrArg f (show i+L-d+d=i+L by omega)
    have := sparse_le (i:=i+L-(d+b)) inc sp dn bd (by omega)
    omega
  let q := (f (i+L) - f i)/2
  have u := (extremes inc prev fi fj (Nat.le_of_eq gap) ph (by omega)).1
  have v := (extremes inc prev fi fj (Nat.le_of_eq gap) (h:=h+b) (by omega) (by omega)).2.1
  have p := pos (i+h) (by omega)
  have m := twice (i:=i+h) (t:=d+b) inc sp dn (by omega) (by omega)
  have low := extract_zero (q:=q) inc fi eq ph u l r (by unfold q; omega) (by omega)
  have s := sparse_le (i:=j+(h+b)) (h:=d-b) inc sp dn (by omega) (by omega)
  have high : (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+(q+1) ∧ f (i+2*h) = f (i+h)+(q+1)) := by
    refine extract (b:=b) (c:=1) (e:=1) (t:=d-b) inc fj (by omega) ph v z y ?_ ?_
      (by unfold q; omega) (by unfold q; omega)
    · rw [show b+(d-b)=d by omega]
      exact e
    · rw [show b+(d-b)=d by omega]
      exact g
  have := one h ph (by omega) _ _ low high
  omega

/-- The sole residual configuration in a path without 11.
One must find both 101 and 000, while 0000 remains forbidden. -/
theorem residual (inc : (∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)) (one : (∀ h, 0 < h → h ≤ H → ∀ x y, (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) → (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y)) (sp : (∀ i, i+2 ≤ n → (f (i+2) - f i) ≤ 1))
    (prev : ∀ t, t < L → (∀ i j, i+t ≤ n → j+t ≤ n → (f (i+t) - f i) ≤ (f (j+t) - f j) + 2)) (size : L ≤ 2*H+2)
    (fi : i+L ≤ n) (fj : j+L ≤ n) (ge : (f (i+L) - f i) + 3 ≤ (f (j+L) - f j)) :
    (f (i+L) - f i) + 3 = (f (j+L) - f j) ∧ L%2 = 1 ∧ (f (i+L) - f i) % 2 = 1 ∧ 7 ≤ L ∧
    (∃ x, x+3 ≤ n ∧ 2 ≤ (f (x+3) - f x)) ∧ (∃ x, x+3 ≤ n ∧ (f (x+3) - f x) = 0) ∧
    (∀ x, x+4 ≤ n → 1 ≤ (f (x+4) - f x)) := by
  have length := values inc fj
  have gap : (f (i+L) - f i) + 3 = (f (j+L) - f j) := by
    have := cut (t:=1) inc fj (by omega)
    have := cut (t:=1) inc fi (by omega)
    have := values (i:=j) (t:=1) inc (by omega)
    have := prev (L-1) (by omega) (j+1) (i+1) (by omega) (by omega)
    omega
  have par : (f (i+L) - f i) % 2 = 1 := by
    by_cases h : (f (i+L) - f i) % 2 = 0
    · exact (contradiction_even inc one sp prev fi fj gap size h).elim
    · omega
  obtain ⟨d,pd,big,sd,pair⟩ := choose_gap inc sp fj (by omega)
  have pos (b : Nat) (pb : 2 ≤ b) (x : Nat) (fit : x+(d+b) ≤ n) : 1 ≤ (f (x+(d+b)) - f x) :=
    dense inc one sd pd (by omega) (by omega) pair (by omega) fit
  have eq : d=2 ∧ L%2=1 := by
    by_cases ok : d=2 ∧ L%2=1
    · exact ok
    · let b := 2+(L-d)%2
      have pb : 2 ≤ b := by unfold b; omega
      have bd : b ≤ d := by unfold b; omega
      have even : L=2*((L-(d+b))/2)+(d+b) := by unfold b; omega
      exact (contradiction_odd inc one sd pd big prev fi fj gap size par
        (by omega) bd even (pos b pb)).elim
  obtain ⟨rfl,odd⟩ := eq
  have lower : 7 ≤ L := by
    have := cut (i:=j) (L:=L) (t:=3) inc (by omega) (by omega)
    have := twice (i:=j) (t:=3) inc sp (by omega) (by omega) (by omega)
    by_cases h : L=5
    · have := sparse_le (i:=j+3) (h:=L-3) inc sp (by omega) (by omega) (by omega)
      omega
    · omega
  refine ⟨gap,odd,par,lower,pair,?_,pos 2 (by omega)⟩
  exact Classical.byContradiction (fun none =>
    contradiction_odd (h:=(L-3)/2) (b:=1) inc one sp (by omega) big prev fi fj gap size par
      (by omega) (by omega) (by omega)
      (fun x fit => Nat.le_of_not_lt (fun bad => none ⟨x,fit,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)⟩)))


end Repetition

theorem first_excess {f : Nat → Nat} {n H : Nat}
    (inc : ∀ i, i < n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1)
    (single : ∀ h, 0 < h → h ≤ H → ∀ x y,
      (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+x ∧ f (i+2*h) = f (i+h)+x) →
      (∃ i, i+2*h ≤ n ∧ f (i+h) = f i+y ∧ f (i+2*h) = f (i+h)+y) → x = y)
    (sparse : ∀ i, i+2 ≤ n → f (i+2) ≤ f i+1)
    (none : ¬ (∃ L u v, 7 ≤ L ∧ L ≤ 2*H+2 ∧ L%2=1 ∧
        u+L ≤ n ∧ v+L ≤ n ∧ (f (u+L)-f u)%2=1 ∧
        f (u+L)-f u+3=f (v+L)-f v ∧
        (∃ x, x+3 ≤ n ∧ 2 ≤ f (x+3)-f x) ∧
        (∃ y, y+3 ≤ n ∧ f (y+3)-f y=0) ∧
        (∀ z, z+4 ≤ n → 1 ≤ f (z+4)-f z))) :
    ∀ t, t ≤ 2*H+2 → ∀ i j, i+t ≤ n → j+t ≤ n → f (i+t)+f j ≤ f (j+t)+f i+2 := by
  have sp : ∀ i, i+2 ≤ n → f (i+2)-f i ≤ 1 := by
    intro a fit
    have := sparse a fit
    omega
  have all (m : Nat) (hm : m ≤ 2*H+2) : ∀ u v, u+m ≤ n → v+m ≤ n → f (u+m)-f u ≤ f (v+m)-f v+2 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b fa fb
      apply Nat.le_of_not_lt
      intro bad
      have prev (t : Nat) (small : t < m) := ih t small (by omega)
      obtain ⟨gap,odd,par,lo,e,z,p⟩ :=
        Repetition.residual (H:=H) inc single sp prev hm fb fa (by omega)
      exact none ⟨m,b,a,lo,hm,odd,fb,fa,par,gap,e,z,p⟩
  intro t ht a b fa fb
  have := all t ht a b fa fb
  have := Repetition.values inc fa
  have := Repetition.values inc fb
  omega


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268084.main := by
  intro h1 h2
  apply finish
  intro w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_contra! small
    let k := w.length/4
    have proper (v : List Bool) (_ : v <:+: w) (lt : v.length < w.length) :
        v.length/4 ≤ numNonequiv v := ih v lt
    let v := w.take (w.length-1)
    have sub : v <:+: w := (List.take_prefix _ _).isInfix
    have mono : numNonequiv v ≤ numNonequiv w := by
      apply Set.ncard_le_ncard _ ((squareSet_finite w).image _)
      rintro _ ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨x,⟨hx.trans sub,hs⟩,rfl⟩
    have vl : v.length = w.length-1 := by
      unfold v
      rw [List.length_take,Nat.min_eq_left (by omega)]
    have pl := proper v sub (by omega)
    have len : w.length = 4*k := by unfold k; omega
    have cnt : numNonequiv w + 1 = k := by unfold k; omega
    let f := fun i => (w.take i).count true
    obtain ⟨m,pm,mm,first⟩ := first_missing f w.length
    obtain ⟨j,mj,jk,md,me,oneType⟩ := label_gap w m k small first
    let d := 2*j-m
    have span : 2*d+2*m ≤ w.length := by unfold d; omega
    have le : m ≤ d := by unfold d; omega
    have two : 2 ≤ m := by
      by_contra! lt
      have one : m = 1 := by omega
      rw [one] at mm
      exact miss_one (d:=d) (inc w true) (by omega) mm md me
    let narrowAt := fun b : ℕ =>
      let g := fun i => f (b+i)
      ∀ i l, i+2*m ≤ 2*d+2*m → l+2*m ≤ 2*d+2*m →
        g (i+2*m)+g l ≤ g (l+2*m)+g i+1
    by_cases ex : ∃ b, b+2*d+2*m ≤ w.length ∧ narrowAt b
    · have exceptional (b : ℕ) (bound : b+2*d+2*m ≤ w.length) (bal : narrowAt b) :
          let g := fun i => f (b+i)
          ∃ i, 0 < i ∧ i+2*d < 2*d+2*m ∧
            (((g i+g (i+2*d)+g (i-1)+g (i+2*d+1) : ℕ) : ℤ) - 4*g (i+d)).natAbs % 4 = 1 := by
        dsimp only
        let g := fun i => f (b+i)
        have ig (i : ℕ) (h : i < 2*d+2*m) : g i ≤ g (i+1) ∧ g (i+1) ≤ g i+1 := by
          unfold g
          rw [←Nat.add_assoc]
          exact inc w true (b+i) (by omega)
        have shift (t : ℕ) (a : ∀ i, i+2*t ≤ w.length → f i + f (i+2*t) ≠ 2*f (i+t)) :
            ∀ i, i+2*t ≤ 2*d+2*m → g i + g (i+2*t) ≠ 2*g (i+t) := by
          intro i h
          unfold g
          rw [←Nat.add_assoc,←Nat.add_assoc]
          exact a (b+i) (by omega)
        by_contra no
        have test (i : ℕ) (li : 0 < i) (ui : i+2*d < 2*d+2*m) :
            (((g i+g (i+2*d)+g (i-1)+g (i+2*d+1) : ℕ) : ℤ) - 4*g (i+d)).natAbs % 4 ≠ 1 :=
          fun eq => no ⟨i, li, ui, eq⟩
        exact triple_parity ig bal (test_parity ig test) pm le le_rfl
          (shift m mm) (shift d md) (shift (d+1) me)
      apply h2 w k m j len cnt proper two mj jk first mm md me oneType ex exceptional
      intro b bound bal
      intro N H a g sparse one
      by_contra none
      have ig (i : ℕ) (limit : i < N) : g i ≤ g (i+1) ∧ g (i+1) ≤ g i+1 := by
        unfold g
        rw [←Nat.add_assoc]
        exact inc w a _ (by unfold N at limit; omega)
      have spread := first_excess (n:=N) (H:=d/2) ig one sparse none
      have boundF (t : Nat) (ht : t ≤ d+1) (u v : Nat) (hu : u+t ≤ N) (hv : v+t ≤ N) :
          f (b+(u+t)) + f (b+v) ≤ f (b+(v+t)) + f (b+u) + 2 := by
        have forward := spread t (by omega) u v hu hv
        have backward := spread t (by omega) v u hv hu
        cases a with
        | true => exact forward
        | false =>
          have sums (l : Nat) (hl : l ≤ N) : f (b+l)+g l=b+l := by
            have e := total (w.take (b+l)) true
            rw [List.length_take,Nat.min_eq_left (by unfold N at hl; omega)] at e
            exact e
          have := sums (u+t) hu
          have := sums (v+t) hv
          have := sums u (by omega)
          have := sums v (by omega)
          omega
      obtain ⟨i,li,ui,bad⟩ := exceptional b bound bal
      dsimp only at bad
      have aa := boundF d (by omega) i (i+d) (by unfold N; omega) (by unfold N; omega)
      have bb := boundF d (by omega) (i+d) i (by unfold N; omega) (by unfold N; omega)
      have cc := boundF (d+1) (by omega) (i-1) (i+d) (by unfold N; omega) (by unfold N; omega)
      have ee := boundF (d+1) (by omega) (i+d) (i-1) (by unfold N; omega) (by unfold N; omega)
      rw [show i+d+d=i+2*d by omega] at aa bb
      rw [show i-1+(d+1)=i+d by omega, show i+d+(d+1)=i+2*d+1 by omega] at cc ee
      have x := md (b+i) (by omega)
      have y := me (b+(i-1)) (by omega)
      rw [Nat.add_assoc,Nat.add_assoc] at x y
      rw [show i-1+2*(d+1)=i+2*d+1 by omega,show i-1+(d+1)=i+d by omega] at y
      change f (b+i) + f (b+(i+2*d)) ≠ 2*f (b+(i+d)) at x
      change f (b+(i-1)) + f (b+(i+2*d+1)) ≠ 2*f (b+(i+d)) at y
      have l : f (b+(i-1)) ≤ f (b+i) ∧ f (b+i) ≤ f (b+(i-1))+1 := by
        rw [show b+i=b+(i-1)+1 by omega]
        exact inc w true _ (by omega)
      have r : f (b+(i+2*d)) ≤ f (b+(i+2*d+1)) ∧ f (b+(i+2*d+1)) ≤ f (b+(i+2*d))+1 := by
        rw [←Nat.add_assoc b (i+2*d) 1]
        exact inc w true _ (by omega)
      omega
    · exact h1 w k m j len cnt proper two mj jk first mm md me oneType
        (fun b hb u => ex ⟨b,hb,u⟩)

end OMA.R_oeis_a268084_R2
