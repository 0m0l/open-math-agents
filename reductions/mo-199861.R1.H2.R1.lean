import OMAReductions.R_mo_199861_R1

-- Reduction mo-199861.R1.H2.R1 of step mo-199861.R1.H2
-- Credit: @ksepehr

namespace OMA.R_mo_199861_R1_H2_R1

open OMA.S_mo_199861

/-!
# Testing the six-row ant by two finite counts

For each n, record distinct cells and columns from time zero through
3 * 20^n. The two remaining inequalities use only the east and north
walks, respectively. The opposite walks follow by rotation.

The finite horizon follows from a smaller state count. At horizontal
arrivals each pair of steps either reflects in one column or passes
through it. In a column subtract the number of black cells in odd rows
from the number in even rows, modulo four. This charge changes by two
on transmission, and is unchanged on reflection. Its cyclic gradient
with a correction at the horizontal entry edge is invariant.

Columns 1 through n-1 consist of a run of charge two and a run of
charge zero in either order, allowing empty runs. There are 12 masks
of charge two and 20 of charge zero. Given this word and the current row,
row parities recover column zero, total black count modulo four recovers
the heading, and the gradient recovers the column. A geometric sum and
pigeonhole now bound the time of every reachable state.

Related signed counts on the cylinder occur in the reduction by @Eloitor
of mo-199861.R1.H1. Here the crossing counts are finite and cyclic.
-/

/-- The finite eastward walk fills six cells per distinct column. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n (1,0) t).pos
    6 * (S.image Prod.fst).card ≤ S.card

/-- The corresponding finite count starting northward. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n (0,1) t).pos
    6 * (S.image Prod.fst).card ≤ S.card

private theorem geom (m : ℕ) :
    2 * (∑ i : Fin (m+1), 12^i.val * 20^(m-i.val)) + 3 * 12^m = 5 * 20^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have h : ∑ i : Fin (m+1), 12^(i.val+1) * 20^(m-i.val) =
        12 * (∑ i : Fin (m+1), 12^i.val * 20^(m-i.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [h,pow_succ,pow_succ]
    omega

set_option maxHeartbeats 8000000 in
theorem bound {n : ℕ} (hn : 2 ≤ n) (d : ℤ × ℤ)
    (hd : d ∈ ({(1,0),(0,1),(-1,0),(0,-1)} : Set (ℤ × ℤ))) (t : ℕ) :
    ∃ u ≤ 3 * 20^n, st n d u = st n d t := by
  let : NeZero n := ⟨by omega⟩
  -- A local law for a pair of turns.
  let mass (b : ZMod 6 → Bool) : ZMod 4 :=
    ∑ y, if b y then (if y.val % 2 = 0 then (1 : ZMod 4) else -1) else 0

  let q (s : St n) (x : ZMod n) := mass fun y => s.black (x,y)
  let delta (y : ZMod 6) (b : Bool) : ZMod 4 :=
    let w : ZMod 4 := if y.val % 2 = 0 then 1 else -1
    if b then -w else w

  have q_step (s : St n) (x : ZMod n) :
      q (step s) x = q s x + if x = s.pos.1 then delta s.pos.2 (s.black s.pos) else 0 := by
    have aux (y : ZMod 6) :
        (if (step s).black (x,y) then (if y.val % 2 = 0 then (1:ZMod 4) else -1) else 0) =
        (if s.black (x,y) then (if y.val % 2 = 0 then (1:ZMod 4) else -1) else 0) +
          if y = s.pos.2 then (if x = s.pos.1 then delta s.pos.2 (s.black s.pos) else 0) else 0 := by
      by_cases he : (x,y) = s.pos
      · have hx := congrArg Prod.fst he
        have hy := congrArg Prod.snd he
        change x = _ at hx
        change y = _ at hy
        subst x
        subst y
        cases h : s.black s.pos <;> simp [step,h,delta]
      · have h : y = s.pos.2 → x ≠ s.pos.1 := fun hy hx => he (Prod.ext hx hy)
        by_cases hy : y = s.pos.2
        · simp only [step, Function.update_of_ne he, if_pos hy, if_neg (h hy), add_zero]
        · simp only [step, Function.update_of_ne he, if_neg hy, add_zero]
    simp only [q,mass,aux,Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  have at_neighbors :
      ∀ (y : ZMod 6) (b b' : Bool) (d : ℤ), d = 1 ∨ d = -1 →
        delta y b + delta (y + (d : ZMod 6)) b' = if b = b' then 0 else 2 := by
    have h : ∀ (y : ZMod 6) (b b' : Bool),
        (delta y b + delta (y + 1) b' = if b = b' then 0 else 2) ∧
        (delta y b + delta (y + -1) b' = if b = b' then 0 else 2) := by unfold delta; decide +kernel
    rintro y b b' d (rfl|rfl)
    · simpa using (h y b b').1
    · simpa using (h y b b').2

  let hor (v : ℤ × ℤ) := v = (1,0) ∨ v = (-1,0)
  let entry (s : St n) := if s.dir = (1,0) then s.pos.1-1 else s.pos.1
  let mark (a b : ZMod n) : ZMod 4 := if a = b then 2 else 0

  have pair_info (s : St n) (h : hor s.dir) :
      hor (step (step s)).dir ∧
      (step s).pos.1 = s.pos.1 ∧
      ((step s).pos.2 = s.pos.2 + 1 ∨ (step s).pos.2 = s.pos.2 + -1) ∧
      (if s.black s.pos = (step s).black (step s).pos then
        entry (step (step s)) = entry s else
        (entry (step (step s)) = s.pos.1 ∧ entry s = s.pos.1-1) ∨
        (entry (step (step s)) = s.pos.1-1 ∧ entry s = s.pos.1)) := by
    have one (r : St n) :
        (step r).dir = (if r.black r.pos then (-r.dir.2,r.dir.1) else (r.dir.2,-r.dir.1)) :=
      rfl
    have pos (r : St n) :
        (step r).pos = r.pos + (((step r).dir.1 : ZMod n), ((step r).dir.2 : ZMod 6)) := rfl
    generalize hs : step s = r
    have h1 := pos s
    have h2 := one s
    rw [hs] at h1 h2
    have hr := one r
    rcases h with h|h <;> cases b : s.black s.pos <;>
      cases c : r.black r.pos <;> simp [h,b] at h2 <;>
      simp [c,h2] at hr <;>
      simp [pos r, hr, h1, h2, h, entry, hor, sub_eq_add_neg]

  have q_pair (s : St n) (h : hor s.dir) (z : ZMod n) :
      q (step (step s)) z = q s z +
      if s.black s.pos = (step s).black (step s).pos then 0 else mark z s.pos.1 := by
    obtain ⟨_,hx,hy,_⟩ := pair_info s h
    rw [q_step, q_step, hx, add_assoc]
    by_cases hz : z = s.pos.1
    · simp only [if_pos hz, mark]
      rcases hy with hy|hy
      · have hk := at_neighbors s.pos.2 (s.black s.pos) ((step s).black (step s).pos) 1
          (Or.inl rfl)
        rw [Int.cast_one, ← hy] at hk
        rw [hk]
      · have hk := at_neighbors s.pos.2 (s.black s.pos) ((step s).black (step s).pos) (-1)
          (Or.inr rfl)
        rw [Int.cast_neg, Int.cast_one, ← hy] at hk
        rw [hk]
    · simp [hz,mark]

  let boundary (s : St n) (z : ZMod n) : ZMod 4 :=
    q s (z+1) - q s z + mark z (entry s)

  have mark_prev (z x : ZMod n) : mark (z+1) x = mark z (x-1) := by
    simp [mark,eq_sub_iff_add_eq]

  have mark_twice (z x : ZMod n) : mark z x + mark z x = 0 := by
    unfold mark
    split
    · decide
    · simp

  have invariant (s : St n) (h : hor s.dir) : boundary (step (step s)) = boundary s := by
    funext z
    have hv := (pair_info s h).2.2.2
    unfold boundary
    rw [q_pair s h, q_pair s h]
    split at hv
    · rename_i he
      simp [he,hv]
    · rename_i he
      rw [if_neg he,if_neg he,mark_prev]
      rcases hv with ⟨m,l⟩|⟨m,l⟩
      · rw [m,l]
        abel
      · rw [m,l]
        calc
         _ = q s (z+1) - q s z - mark z s.pos.1 +
              (mark z (s.pos.1-1) + mark z (s.pos.1-1)) := by abel
         _ = _ := by
           rw [mark_twice,add_zero]
           have hx := mark_twice z s.pos.1
           rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right hx]

  -- Count column words by the length of their charge-two prefix.
  let Word (m : ℕ) := Σ k : Fin (m+1),
    (Fin k.val → {b : ZMod 6 → Bool // mass b = 2}) ×
    (Fin (m-k.val) → {b : ZMod 6 → Bool // mass b = 0})

  have word_count (m : ℕ) : 2 * Fintype.card (Word m) ≤ 5*20^m := by
    have h2 : Fintype.card {b : ZMod 6 → Bool // mass b = 2} = 12 := by unfold mass; decide +kernel
    have h0 : Fintype.card {b : ZMod 6 → Bool // mass b = 0} = 20 := by unfold mass; decide +kernel
    simp only [Word,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,h2,h0]
    have := geom m
    omega

  let read {m : ℕ} (w : Word m) (i : Fin m) : ZMod 6 → Bool :=
    if h : i.val < w.1.val then (w.2.1 ⟨i.val,h⟩).val
    else (w.2.2 ⟨i.val-w.1.val,by omega⟩).val

  have make_word {m : ℕ} (g : Fin m → ZMod 6 → Bool)
      (k : ℕ) (hk : k ≤ m) (h : ∀ i, mass (g i) = if i.val < k then 2 else 0) :
      ∃ w : Word m, ∀ i, read w i = g i := by
    let a : Fin k → {b : ZMod 6 → Bool // mass b = 2} := fun i =>
      ⟨g ⟨i.val,by omega⟩,by rw [h,if_pos i.isLt]⟩
    let b : Fin (m-k) → {b : ZMod 6 → Bool // mass b = 0} := fun i =>
      ⟨g ⟨i.val+k,by omega⟩,by rw [h,if_neg (by simp)]⟩
    refine ⟨⟨⟨k,by omega⟩,a,b⟩, ?_⟩
    intro i
    by_cases hi : i.val < k
    · simp [read,hi,a]
    · simp [read,hi,b,Nat.sub_add_cancel (le_of_not_gt hi)]

  let unpack {m : ℕ} (c : Bool × Word m) (i : Fin m) : ZMod 6 → Bool :=
    read c.2 (if c.1 then Fin.rev i else i)

  have pack_word {m : ℕ} (g : Fin m → ZMod 6 → Bool) (k : ℕ) (hk : k ≤ m)
      (c : ZMod 4) (hc : c = 0 ∨ c = 2)
      (h : ∀ i, mass (g i) = c + if i.val < k then 0 else 2) :
      ∃ code : Bool × Word m, ∀ i, unpack code i = g i := by
    rcases hc with rfl|rfl
    · have h' (i : Fin m) : mass (g (Fin.rev i)) = if i.val < m-k then 2 else 0 := by
        rw [h, zero_add]
        simp only [Fin.val_rev]
        have hi := i.isLt
        split_ifs <;> first | rfl | omega
      obtain ⟨w,hw⟩ := make_word (fun i => g (Fin.rev i)) (m-k) (by omega) h'
      exact ⟨(true,w),fun i => by simp [unpack,hw]⟩
    · have h' (i : Fin m) : mass (g i) = if i.val < k then 2 else 0 := by
        rw [h]
        split <;> decide
      obtain ⟨w,hw⟩ := make_word g k hk h'
      exact ⟨(false,w),fun i => by simp [unpack,hw]⟩

  -- Recover the unrecorded column, heading and position.
  let row (s : St n) (y : ZMod 6) : ZMod 2 :=
    ∑ x : ZMod n, if s.black (x,y) then 1 else 0
  let rows (s : St n) (y : ZMod 6) : ZMod 2 :=
    row s y + if y = s.pos.2 then 1 else 0
  let ink (s : St n) : ZMod 4 :=
    ∑ p, if s.black p then 1 else 0
  let phase (s : St n) : ZMod 4 :=
    ink s + if s.dir = (1,0) then 2 else 0

  have row_step (s : St n) (y : ZMod 6) :
      row (step s) y = row s y + if y = s.pos.2 then 1 else 0 := by
    have aux (x : ZMod n) :
        (if (step s).black (x,y) then (1:ZMod 2) else 0) =
        (if s.black (x,y) then 1 else 0) + if x = s.pos.1 then (if y = s.pos.2 then 1 else 0) else 0 := by
      by_cases he : (x,y) = s.pos
      · have hx : x = s.pos.1 := congrArg Prod.fst he
        have hy : y = s.pos.2 := congrArg Prod.snd he
        subst x
        subst y
        cases h : s.black s.pos <;> simp [step,h,show (1:ZMod 2)+1 = 0 by decide]
      · have h : x = s.pos.1 → y ≠ s.pos.2 := fun hx hy => he (Prod.ext hx hy)
        by_cases hx : x = s.pos.1
        · simp only [step, Function.update_of_ne he, if_pos hx, if_neg (h hx), add_zero]
        · simp only [step, Function.update_of_ne he, if_neg hx, add_zero]
    simp only [row,aux,Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  have ink_step (s : St n) :
      ink (step s) = ink s + if s.black s.pos then -1 else 1 := by
    have aux (p : ZMod n × ZMod 6) :
        (if (step s).black p then (1:ZMod 4) else 0) =
        (if s.black p then 1 else 0) +
          if p = s.pos then (if s.black s.pos then -1 else 1) else 0 := by
      by_cases h : p = s.pos
      · subst p
        cases he : s.black s.pos <;> simp [step,he]
      · simp [step,h]
    simp only [ink,aux,Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  have rows_pair (s : St n) (h : hor s.dir) : rows (step (step s)) = rows s := by
    have d := (pair_info s h).1
    have hy : (step (step s)).pos.2 = (step s).pos.2 := by
      change (step s).pos.2 + ((step (step s)).dir.2 : ZMod 6) = _
      rcases d with d|d <;> rw [d] <;> simp
    funext y
    unfold rows
    rw [row_step,row_step,hy,add_assoc]
    have same : (if y = (step s).pos.2 then (1:ZMod 2) else 0) +
        (if y = (step s).pos.2 then (1:ZMod 2) else 0) = 0 := by split <;> decide
    rw [same,add_zero]

  have phase_pair (s : St n) (h : hor s.dir) : phase (step (step s)) = phase s := by
    have turn (r : St n) :
        (step r).dir = (if r.black r.pos then (-r.dir.2,r.dir.1) else (r.dir.2,-r.dir.1)) := rfl
    unfold phase
    rw [ink_step,ink_step,turn,turn s,add_assoc,add_assoc]
    apply congrArg (ink s + ·)
    rcases h with h|h <;> cases p : s.black s.pos <;>
      cases p' : (step s).black (step s).pos <;> rw [h] <;> decide

  have read_zero (s r : St n) (hy : s.pos.2 = r.pos.2) (hr : rows s = rows r)
      (hc : ∀ x, x ≠ 0 → ∀ y, s.black (x,y) = r.black (x,y)) : s.black = r.black := by
    funext ⟨x,y⟩
    by_cases hx : x = 0
    · subst x
      have h : row s y = row r y := by
        have h := congrFun hr y
        simp only [rows,hy] at h
        exact add_right_cancel h
      let f (u : St n) (x : ZMod n) : ZMod 2 := if u.black (x,y) then 1 else 0
      have hrest : ∑ x ∈ Finset.univ.erase 0, f s x = ∑ x ∈ Finset.univ.erase 0, f r x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [f,hc x (Finset.mem_erase.mp hx).1 y]
      change (∑ x, f s x) = ∑ x, f r x at h
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
          ← Finset.sum_erase_add _ (f r) (Finset.mem_univ 0), hrest] at h
      have he := add_left_cancel h
      cases hs : s.black (0,y) <;> cases hr' : r.black (0,y) <;> simp [f,hs,hr'] at he ⊢
    · exact hc x hx y

  have restore (s r : St n) (hs : hor s.dir) (hr : hor r.dir)
      (hy : s.pos.2 = r.pos.2) (hb : boundary s = boundary r)
      (hp : phase s = phase r) (hrow : rows s = rows r)
      (hc : ∀ x, x ≠ 0 → ∀ y, s.black (x,y) = r.black (x,y)) : s = r := by
    have he := read_zero s r hy hrow hc
    have two : (2:ZMod 4) ≠ 0 := by decide
    have hdir : s.dir = r.dir := by
      simp only [phase,ink,he,add_right_inj] at hp
      rcases hs with hs|hs <;> rcases hr with hr|hr <;> simp [hs,hr,two,Ne.symm two] at hp ⊢
    have hedge : entry s = entry r := by
      have h := congrFun hb (entry s)
      simp only [boundary,q,he,add_right_inj] at h
      by_contra hne
      simp [mark,hne,two] at h
    have hpos : s.pos = r.pos := by
      apply Prod.ext _ hy
      unfold entry at hedge
      rw [hdir] at hedge
      split at hedge
      · exact sub_left_inj.mp hedge
      · exact hedge
    cases s
    cases r
    simp only [St.mk.injEq]
    exact ⟨he,hpos,hdir⟩

  -- The charge can change only at the entry edge away from the seed.
  let Bare (s : St n) : Prop :=
    hor s.dir ∧ (∀ x, x ≠ 0 → q s x = 0) ∧ (entry s = 0 ∨ entry s = -1)

  have internal {s : St n} (h : Bare s) (z : ZMod n)
      (hz : z ≠ 0) (hz' : z + 1 ≠ 0) : boundary s z = 0 := by
    have hne : z ≠ entry s := by
      rcases h.2.2 with e|e
      · exact e.symm ▸ hz
      · intro he
        apply hz'
        rw [he,e,neg_add_cancel]
    simp [boundary, h.2.1 z hz, h.2.1 (z+1) hz', mark, hne]

  have even_pair (s : St n) (hs : hor s.dir) (x : ZMod n)
      (he : q s x = 0 ∨ q s x = 2) :
      q (step (step s)) x = 0 ∨ q (step (step s)) x = 2 := by
    rw [q_pair s hs]
    unfold mark
    rcases he with he|he <;> rw [he] <;> split_ifs <;> decide

  have nonzero (i : ℕ) (hi : i+1 < n) : ((i+1 : ℕ) : ZMod n) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at this
    omega

  have band (s : St n) (hn : 2 ≤ n) (h1 : q s 1 = 0 ∨ q s 1 = 2)
      (hb : ∀ z, z ≠ 0 → z+1 ≠ 0 → boundary s z = 0) :
      ∃ code : Bool × Word (n-1), ∀ i : Fin (n-1),
        unpack code i = fun y => s.black (((i.val+1 : ℕ) : ZMod n),y) := by
    let k := (entry s).val
    let c : ZMod 4 := q s 1 - if 0 < k then 0 else 2
    have hk : k < n := ZMod.val_lt _
    have hc : c = 0 ∨ c = 2 := by
      unfold c
      rcases h1 with h|h <;> rw [h] <;> split <;> decide
    have pat (i : ℕ) (hi : i < n-1) :
        q s ((i+1 : ℕ) : ZMod n) = c + if i < k then 0 else 2 := by
      induction i with
      | zero => simp [c]
      | succ i ih =>
        have hj : i+1 < n := by omega
        have h' : i+1+1 < n := by omega
        have hnext : ((i+1 : ℕ) : ZMod n) + 1 ≠ 0 := by
          simpa only [Nat.cast_add,Nat.cast_one] using nonzero (i+1) h'
        have hh := hb _ (nonzero i hj) hnext
        have edge : ((i+1 : ℕ) : ZMod n) = entry s ↔ i+1=k := by
          constructor
          · intro he
            exact (ZMod.val_natCast_of_lt hj).symm.trans (congrArg ZMod.val he)
          · intro he
            rw [he]
            exact ZMod.natCast_zmod_val _
        unfold boundary mark at hh
        rw [if_congr edge rfl rfl,ih (by omega)] at hh
        rw [Nat.cast_succ]
        by_cases he : i+1 = k
        · rw [if_pos he, if_pos (show i < k by omega)] at hh
          rw [if_neg (show ¬i+1 < k by omega)]
          rw [add_zero,add_eq_zero_iff_eq_neg,sub_eq_iff_eq_add] at hh
          rw [hh,show -(2:ZMod 4) = 2 by decide,add_comm]
        · rw [if_neg he,add_zero,sub_eq_zero] at hh
          rw [hh,if_congr (show i < k ↔ i+1 < k by omega) rfl rfl]
    exact pack_word (fun i : Fin (n-1) => fun y => s.black (((i.val+1 : ℕ) : ZMod n),y))
      k (by omega) c hc (fun i => pat i i.isLt)

  have match_colors (s r : St n) (c : Bool × Word (n-1))
      (hs : ∀ i : Fin (n-1), unpack c i = fun y => s.black (((i.val+1 : ℕ) : ZMod n),y))
      (hr : ∀ i : Fin (n-1), unpack c i = fun y => r.black (((i.val+1 : ℕ) : ZMod n),y)) :
      ∀ x, x ≠ 0 → ∀ y, s.black (x,y) = r.black (x,y) := by
    intro x hx y
    have hm : x.val ≠ 0 := by simpa using hx
    have hlt := ZMod.val_lt x
    let i : Fin (n-1) := ⟨x.val-1,by omega⟩
    have hi : i.val+1 = x.val := by simp [i,Nat.sub_add_cancel (show 1 ≤ x.val by omega)]
    have h := congrFun ((hs i).symm.trans (hr i)) y
    rw [hi,ZMod.natCast_zmod_val] at h
    exact h

  -- A row and an oriented word determine the horizontal state.
  have collision_small (hn : 2 ≤ n) (f : ℕ → St n) (hf : ∀ k, f (k+1) = step (step (f k)))
      (hs : Bare (f 0)) :
      ∃ i j : ℕ, i < j ∧ j ≤ 30*20^(n-1) ∧ f i = f j := by
    have one : (1 : ZMod n) ≠ 0 := by simpa using nonzero 0 (show 0+1 < n by omega)
    have hu (k : ℕ) : hor (f k).dir ∧ boundary (f k) = boundary (f 0) ∧
        phase (f k) = phase (f 0) ∧ rows (f k) = rows (f 0) ∧
        (q (f k) 1 = 0 ∨ q (f k) 1 = 2) := by
      induction k with
      | zero => exact ⟨hs.1,rfl,rfl,rfl,Or.inl (hs.2.1 1 one)⟩
      | succ k ih =>
        rw [hf]
        exact ⟨(pair_info _ ih.1).1, (invariant _ ih.1).trans ih.2.1,
          (phase_pair _ ih.1).trans ih.2.2.1,(rows_pair _ ih.1).trans ih.2.2.2.1,
          even_pair _ ih.1 _ ih.2.2.2.2⟩
    have exists_tag (k : ℕ) : ∃ code : Bool × Word (n-1), ∀ i : Fin (n-1),
        unpack code i = fun y => (f k).black (((i.val+1 : ℕ) : ZMod n),y) := by
      refine band (f k) hn (hu k).2.2.2.2 ?_
      rw [(hu k).2.1]
      exact internal hs
    choose tag htag using exists_tag
    let code (i : Fin (30*20^(n-1)+1)) := ((f i).pos.2,tag i)
    have hc : Fintype.card (ZMod 6 × Bool × Word (n-1)) ≤ 30*20^(n-1) := by
      simp only [Fintype.card_prod,ZMod.card,Fintype.card_bool]
      have := word_count (n-1)
      omega
    obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt code
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hc)
    have hy : (f i).pos.2 = (f j).pos.2 := congrArg Prod.fst hij
    have ht : tag i = tag j := congrArg Prod.snd hij
    have hm := match_colors (f i) (f j) (tag j) (by rw [← ht]; exact htag i) (htag j)
    have hh := restore (f i) (f j) (hu i).1 (hu j).1 hy
      ((hu i).2.1.trans (hu j).2.1.symm)
      ((hu i).2.2.1.trans (hu j).2.2.1.symm) ((hu i).2.2.2.1.trans (hu j).2.2.2.1.symm) hm
    rcases lt_or_gt_of_ne hne with hi|hj
    · exact ⟨i,j,hi,Nat.le_of_lt_succ j.isLt,hh⟩
    · exact ⟨j,i,hj,Nat.le_of_lt_succ i.isLt,hh.symm⟩

  have quickly (hn : 2 ≤ n) (f : ℕ → St n) (hf : ∀ k, f (k+1) = step (step (f k)))
      (hs : Bare (f 0)) (t : ℕ) : ∃ i < 30*20^(n-1), f i = f t := by
    obtain ⟨i,j,hij,hj,h⟩ := collision_small hn f hf hs
    have same (m : ℕ) : f (i + m) = f (j + m) := by
      induction m with
      | zero => simpa
      | succ m ih => rw [← Nat.add_assoc,← Nat.add_assoc,hf, hf, ih]
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < j
      · exact ⟨t,lt_of_lt_of_le ht hj,rfl⟩
      · obtain ⟨k,hk,hk'⟩ := ih (i + (t-j)) (by omega)
        exact ⟨k,hk,hk'.trans ((same (t-j)).trans (congrArg f (by omega)))⟩

  have short (hn : 2 ≤ n) (d : ℤ × ℤ)
      (hd : d ∈ ({(1,0),(0,1),(-1,0),(0,-1)} : Set (ℤ × ℤ))) (t : ℕ) :
      ∃ u ≤ 60*20^(n-1), st n d u = st n d t := by
    have hx : ∃ e ≤ 1, Bare (st n d e) := by
      have blank (v : ℤ × ℤ) (x : ZMod n) : q (st n v 0) x = 0 := by
        simp [q,mass,st]
      have first (v : ℤ × ℤ) (x : ZMod n) (hx : x ≠ 0) : q (st n v 1) x = 0 := by
        change q (step (st n v 0)) x = 0
        rw [q_step,blank,if_neg (show x ≠ (st n v 0).pos.1 from hx),add_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact ⟨0, by decide, Or.inl rfl, fun x _ => blank _ x, Or.inr (by simp [st,entry])⟩
      · exact ⟨1, le_rfl, Or.inl rfl, first _, Or.inl (by simp [st,entry,step])⟩
      · exact ⟨0, by decide, Or.inr rfl, fun x _ => blank _ x, Or.inl (by simp [st,entry])⟩
      · exact ⟨1, le_rfl, Or.inr rfl, first _, Or.inr (by simp [st,entry,step])⟩
    obtain ⟨e,he,hh⟩ := hx
    let f (k : ℕ) := st n d (e + 2*k)
    have sn (k : ℕ) : st n d (k+1) = step (st n d k) := Function.iterate_succ_apply' ..
    have hf (k : ℕ) : f (k+1) = step (step (f k)) := by
      unfold f
      rw [show e+2*(k+1) = e + 2*k + 1 + 1 by omega, sn, sn]
    by_cases ht : t < e
    · exact ⟨t,by omega,rfl⟩
    obtain ⟨i,hi,heq⟩ := quickly hn f hf (by simpa [f] using hh) ((t-e)/2)
    unfold f at heq
    have hmul : 60*20^(n-1) = 2*(30*20^(n-1)) := by ring
    by_cases h : t = e + 2*((t-e)/2)
    · exact ⟨e+2*i, by omega, heq.trans (congrArg (st n d) h.symm)⟩
    · refine ⟨e+2*i+1, by omega, ?_⟩
      rw [sn, heq, ← sn, show e + 2*((t-e)/2)+1 = t by omega]


  have e : 3 * 20^n = 60 * 20^(n-1) := by
    calc
      _ = 3 * 20^(n-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      _ = _ := by rw [pow_succ]; ring
  rw [e]
  exact short hn d hd t


private theorem fills {n : ℕ} (hn : 5 ≤ n) (d : ℤ × ℤ)
    (hd : d ∈ ({(1,0),(0,1),(-1,0),(0,-1)} : Set (ℤ × ℤ)))
    (h : let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n d t).pos
         6 * (S.image Prod.fst).card ≤ S.card) (x : ZMod n) (y z : ZMod 6)
    (t : ℕ) (ht : (st n d t).pos = (x,y)) : ∃ u, (st n d u).pos = (x,z) := by
  let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n d t).pos
  let C := S.image Prod.fst
  change 6 * C.card ≤ S.card at h
  have hi : S ⊆ C ×ˢ (Finset.univ : Finset (ZMod 6)) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,Finset.mem_univ _⟩
  have he : S = C ×ˢ (Finset.univ : Finset (ZMod 6)) :=
    Finset.eq_of_subset_of_card_le hi (by rw [Finset.card_product,Finset.card_univ,ZMod.card,Nat.mul_comm]; exact h)
  obtain ⟨a,ha,ha'⟩ := bound (n := n) (by omega) d hd t
  have hxy : (x,y) ∈ S := Finset.mem_image.mpr
    ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le ha),by rw [ha',ht]⟩
  have hx : x ∈ C := Finset.mem_image_of_mem Prod.fst hxy
  have htarget : (x,z) ∈ S := by
    rw [he]
    exact Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp htarget
  exact ⟨u,hu⟩

private theorem rotated {n : ℕ} (d : ℤ × ℤ) (t : ℕ) :
    (st n (-d) t).pos = -(st n d t).pos := by
  let half (s : St n) : St n :=
    ⟨fun p => s.black (-p), -s.pos, -s.dir⟩
  have half_update (p : ZMod n × ZMod 6) (b : ZMod n × ZMod 6 → Bool) (c : Bool) :
      (fun q => Function.update b p c (-q)) = Function.update (fun q => b (-q)) (-p) c := by
    funext q
    by_cases h : q = -p
    · subst q
      simp
    · have he : -q ≠ p := fun e => h (by rw [← e, neg_neg])
      rw [Function.update_of_ne h, Function.update_of_ne he]
  have half_step (s : St n) : step (half s) = half (step s) := by
    simp only [step, half, neg_neg, Prod.fst_neg, Prod.snd_neg, half_update]
    cases h : s.black s.pos <;> simp [Prod.neg_mk, add_comm]
  have hn : st n (-d) t = half (st n d t) := by
    induction t with
    | zero => simp [st,half]
    | succ t ih =>
      have hs (v : ℤ × ℤ) : st n v (t+1) = step (st n v t) := Function.iterate_succ_apply' ..
      rw [hs,hs,ih,half_step]
  rw [hn]

theorem main : H1 → H2 → OMA.R_mo_199861_R1.H2 := by
  intro hE hN n hn d hd t x y hxy _
  let Hits (v : ℤ × ℤ) := ∀ (a : ZMod n) (b c : ZMod 6) (k : ℕ),
    (st n v k).pos = (a,b) → ∃ u, (st n v u).pos = (a,c)
  have neg (v : ℤ × ℤ) (h : Hits v) : Hits (-v) := by
    intro a b c k hk
    rw [rotated] at hk
    have hm : (st n v k).pos = (-a,-b) := by
      simpa using congrArg Neg.neg hk
    obtain ⟨u,hu⟩ := h _ _ (-c) k hm
    exact ⟨u, by rw [rotated,hu]; simp⟩
  have e : Hits (1,0) := fills hn (1,0) (by simp) (hE n hn)
  have a : Hits (0,1) := fills hn (0,1) (by simp) (hN n hn)
  have all : Hits d := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact e
    · exact a
    · simpa using neg _ e
    · simpa using neg _ a
  exact all x y (y+2) t hxy

end OMA.R_mo_199861_R1_H2_R1
