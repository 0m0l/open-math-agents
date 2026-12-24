import OMAStatements.S_mo_199861

/-!
# Langton's ant on the six-row cylinder and torus
Credit: @UlteriorAI

H1 asks whether the two all-white walks on the infinite six-row cylinder have
unbounded horizontal range. H2 asks whether the ant eventually visits the cell
just beyond an upward crossing on a finite torus. Reversibility treats a
downward crossing by running the orbit backward from a translated white seed.

The converse below also gives a counterexample criterion. If a cylinder orbit
stays in an interval of w columns, it misses a column on every torus wider than w.
The source question is due to Sébastien Palcoux (MathOverflow 199861). Finite
torus recurrence from reversibility was also noted by Connor Harris in the
discussion of Math Stack Exchange 3296855.
-/

namespace OMA.R_mo_199861_R1
open OMA.S_mo_199861

/-- The two fixed all-white orbits on the infinite cylinder reach infinitely many columns. -/
def H1 : Prop :=
  (Set.range (fun t : ℕ => (st 0 (1, 0) t).pos.1)).Infinite ∧
  (Set.range (fun t : ℕ => (st 0 (0, 1) t).pos.1)).Infinite

/-- An upward crossing forces an eventual visit one row further up in the same column. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
  ∀ d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)),
  ∀ (t : ℕ) (x : ZMod n) (y : ZMod 6),
    (st n d t).pos = (x, y) → (st n d (t + 1)).pos = (x, y + 1) →
    ∃ u, (st n d u).pos = (x, y + 2)

section

private theorem st_succ (n : ℕ) (d : ℤ × ℤ) (t : ℕ) :
    st n d (t + 1) = step (st n d t) := Function.iterate_succ_apply' ..

private theorem state_ext {n : ℕ} {a b : St n}
    (hb : ∀ p, a.black p = b.black p) (hp : a.pos = b.pos) (hd : a.dir = b.dir) : a = b := by
  cases a; cases b
  exact St.mk.injEq .. |>.mpr ⟨funext hb, hp, hd⟩

private theorem turn_mem (b : Bool) {d : ℤ × ℤ} (h : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) :
    (if b then (-d.2, d.1) else (d.2, -d.1)) ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  rcases h with h | h | h | h <;> change d = _ at h <;> subst d <;> cases b <;> simp

private theorem st_dir_mem (n : ℕ) {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) (t : ℕ) :
    (st n d t).dir ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    rw [st_succ]
    exact turn_mem _ ih

private theorem escape_heading (h : H1) {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) :
    (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite := by
  let headings : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  let Escapes (d : ℤ × ℤ) : Prop := (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (n : ℕ) (d : ℤ × ℤ) : (ZMod n × ZMod 6) := (d.1, d.2)
  have vec_neg (n : ℕ) (d : ℤ × ℤ) : vec n (-d) = -vec n d := by
    ext <;> simp [vec]
  let halfTurn {n : ℕ} (s : St n) : St n :=
    ⟨fun q => s.black (-q), -s.pos, -s.dir⟩
  have halfTurn_step {n : ℕ} (s : St n) : step (halfTurn s) = halfTurn (step s) := by
    have hc : (halfTurn s).black (halfTurn s).pos = s.black s.pos := by simp [halfTurn]
    have ht : turn ((halfTurn s).black (halfTurn s).pos) (halfTurn s).dir =
        -(turn (s.black s.pos) s.dir) := by
      rw [hc]
      change turn _ (-s.dir) = -turn _ _
      cases s.black s.pos <;> ext <;> simp [turn]
    apply state_ext
    · intro q
      change Function.update (halfTurn s).black (-s.pos) (!(halfTurn s).black (halfTurn s).pos) q =
        Function.update s.black s.pos (!s.black s.pos) (-q)
      rw [hc]
      by_cases he : q = -s.pos
      · subst q; simp
      · have hne : -q ≠ s.pos := fun e => he (neg_eq_iff_eq_neg.mp e)
        rw [Function.update_of_ne he, Function.update_of_ne hne]
    · change (halfTurn s).pos + vec n (turn _ _) = -(s.pos + vec n (turn _ _))
      rw [ht, vec_neg]
      exact (neg_add _ _).symm
    · exact ht
  have opposite_orbit (n : ℕ) (d : ℤ × ℤ) (t : ℕ) :
      st n (-d) t = halfTurn (st n d t) := by
    induction t with
    | zero => apply state_ext <;> simp [st, halfTurn]
    | succ t ih => rw [st_succ, st_succ, ih, halfTurn_step]
  have escape_neg {d} (h : Escapes d) : Escapes (-d) := by
    intro hf
    apply h
    apply (hf.image (fun x : ZMod 0 => -x)).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    change -(st 0 (-d) t).pos.1 = (st 0 d t).pos.1
    rw [opposite_orbit]
    simp [halfTurn]
  rcases hd with e | e | e | e <;> change d = _ at e <;> subst d
  · exact h.1
  · exact h.2
  · exact escape_neg h.1
  · exact escape_neg h.2

/-- Cutting at an omitted column gives a bounded integer lift of the whole orbit. -/
private theorem reaches_column {n : ℕ} (hn : 5 ≤ n) {d} (h : (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite)
    (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) (x : ZMod n) :
    ∃ t, (st n d t).pos.1 = x := by
  let headings : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (n : ℕ) (d : ℤ × ℤ) : (ZMod n × ZMod 6) := (d.1, d.2)
  let liftX {n : ℕ} (cut x : ZMod n) : ℤ :=
    ((x - cut).val : ℤ) - ((0 - cut).val : ℤ)
  let liftCell {n : ℕ} (cut : ZMod n) (p : (ZMod n × ZMod 6)) : (ZMod 0 × ZMod 6) :=
    (liftX cut p.1, p.2)
  have lift_injective {n : ℕ} [NeZero n] (cut : ZMod n) :
      Function.Injective (liftCell cut) := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    have hx : liftX cut x = liftX cut y := congrArg Prod.fst h
    have hv : (x - cut).val = (y - cut).val := by unfold liftX at hx; omega
    have hr : r = s := congrArg (fun q : (ZMod 0 × ZMod 6) => q.2) h
    exact Prod.ext (sub_left_inj.mp (ZMod.val_injective _ hv)) hr
  have lift_right {n : ℕ} [NeZero n] (cut x : ZMod n) (h : x + 1 ≠ cut) :
      liftX cut (x + 1) = liftX cut x + 1 := by
    have hv := ZMod.val_lt (x - cut)
    have htop : (x - cut).val + 1 < n := by
      by_contra! hbound
      have he : (x - cut).val + 1 = n := by omega
      have hz : (x - cut) + 1 = 0 := by
        have hh := congrArg (fun k : ℕ => (k : ZMod n)) he
        simpa using hh
      exact h (by linear_combination hz)
    have hval : ((x + 1) - cut).val = (x - cut).val + 1 := by
      rw [show x + 1 - cut = (x - cut) + 1 by abel, ← ZMod.natCast_zmod_val (x - cut),
        ← Nat.cast_one (R := ZMod n), ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt htop]
      simp
    unfold liftX
    rw [hval]
    push_cast
    ring
  have lift_move {n : ℕ} [NeZero n] (cut : ZMod n) (p : (ZMod n × ZMod 6)) {d}
      (hd : d ∈ headings) (h0 : p.1 ≠ cut) (h1 : (p + vec n d).1 ≠ cut) :
      liftCell cut (p + vec n d) = liftCell cut p + vec 0 d := by
    rcases hd with h | h | h | h <;> change d = _ at h <;> subst d
    · apply Prod.ext
      · simp only [vec, liftCell, Prod.fst_add, Int.cast_one]
        change liftX cut (p.1 + 1) = liftX cut p.1 + 1
        exact lift_right cut p.1 (by simpa [vec] using h1)
      · simp [vec, liftCell]
    · simp [liftCell, vec, Prod.add_def]
      congr 1
      exact (add_zero (_ : ℤ)).symm
    · apply Prod.ext
      · simp only [vec, liftCell, Prod.fst_add, Int.cast_neg, Int.cast_one]
        change liftX cut (p.1 + -1) = liftX cut p.1 + -1
        have hh := lift_right cut (p.1 - 1) (by simpa using h0)
        rw [sub_add_cancel] at hh
        rw [← sub_eq_add_neg]
        omega
      · simp [vec, liftCell]
    · simp [liftCell, vec, Prod.add_def]
      congr 1
      exact (add_zero (_ : ℤ)).symm
  -- The two boards agree on the integer representatives, including every visited cell.
  let Matches {n : ℕ} (cut : ZMod n) (a : St n) (u : St 0) : Prop :=
    u.pos = liftCell cut a.pos ∧ u.dir = a.dir ∧
      ∀ q, u.black (liftCell cut q) = a.black q
  have matches_step {n : ℕ} [NeZero n] (cut : ZMod n) (a : St n) (u : St 0)
      (hm : Matches cut a u) (hd : a.dir ∈ headings)
      (h0 : a.pos.1 ≠ cut) (h1 : (step a).pos.1 ≠ cut) :
      Matches cut (step a) (step u) := by
    obtain ⟨hp, hdir, hb⟩ := hm
    have hc : u.black u.pos = a.black a.pos := hp ▸ hb a.pos
    let v := turn (a.black a.pos) a.dir
    have hv : turn (u.black u.pos) u.dir = v := by rw [hc, hdir]
    change u.pos + vec 0 (turn (u.black u.pos) u.dir) = liftCell cut (a.pos + vec n v) ∧
      turn (u.black u.pos) u.dir = v ∧ _
    refine ⟨by rw [hv, hp, lift_move cut a.pos (turn_mem _ hd) h0 h1], hv, ?_⟩
    intro q
    change Function.update u.black u.pos (!u.black u.pos) (liftCell cut q) =
      Function.update a.black a.pos (!a.black a.pos) q
    rw [hc, hp]
    by_cases he : q = a.pos
    · subst q; simp
    · simp [Function.update_of_ne he, Function.update_of_ne (fun eq => he (lift_injective cut eq)), hb q]
  classical
  let : NeZero n := ⟨by omega⟩
  by_contra! miss
  have lift_all (t : ℕ) : Matches x (st n d t) (st 0 d t) := by
    induction t with
    | zero => exact ⟨by simp [st, liftCell, liftX]; rfl, rfl, fun _ => rfl⟩
    | succ t ih =>
      rw [st_succ, st_succ]
      exact matches_step x _ _ ih (st_dir_mem n hd t) (miss t) (by simpa only [← st_succ] using miss (t + 1))
  apply h
  apply (Set.finite_range (liftX x)).subset
  rintro _ ⟨t, rfl⟩
  exact ⟨(st n d t).pos.1, (congrArg Prod.fst (lift_all t).1).symm⟩

private theorem cast_injective_on_interval {n : ℕ} {lo hi x y : ℤ}
    (width : hi - lo < n) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (he : (x : ZMod n) = y) : x = y := by
  have hs : ((x - lo : ℤ) : ZMod n) = ((y - lo : ℤ) : ZMod n) := by push_cast; rw [he]
  have hh := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hs
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

/-- A cylinder orbit trapped between two integer columns gives a missed column
on every torus wider than that interval. -/
theorem misses_column_of_trapped (d : ℤ × ℤ) {lo hi : ℤ}
    (bound : ∀ t, lo ≤ (show ℤ from (st 0 d t).pos.1) ∧ (show ℤ from (st 0 d t).pos.1) ≤ hi)
    {n : ℕ} (width : hi - lo + 1 < n) (t : ℕ) :
    (st n d t).pos.1 ≠ ((hi + 1 : ℤ) : ZMod n) := by
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (n : ℕ) (d : ℤ × ℤ) : (ZMod n × ZMod 6) := (d.1, d.2)
  let proj (q : (ZMod 0 × ZMod 6)) : (ZMod n × ZMod 6) := (((show ℤ from q.1) : ZMod n), q.2)
  let inside (q : (ZMod 0 × ZMod 6)) : Prop := lo ≤ (show ℤ from q.1) ∧ (show ℤ from q.1) ≤ hi
  have inj {q r : (ZMod 0 × ZMod 6)} (hq : inside q) (hr : inside r) (he : proj q = proj r) : q = r := by
    apply Prod.ext
    · exact cast_injective_on_interval (by omega : hi - lo < (n : ℤ)) hq hr (congrArg Prod.fst he)
    · exact congrArg (fun p : (ZMod n × ZMod 6) => p.2) he
  have move (q : (ZMod 0 × ZMod 6)) (v : ℤ × ℤ) : proj (q + vec 0 v) = proj q + vec n v := by
    apply Prod.ext
    · exact Int.cast_add (R := ZMod n) (show ℤ from q.1) v.1
    · rfl
  let agrees (a : St 0) (b : St n) : Prop :=
    b.pos = proj a.pos ∧ b.dir = a.dir ∧ ∀ q, inside q → b.black (proj q) = a.black q
  have follow {a : St 0} {b : St n} (h : agrees a b) (ha : inside a.pos) :
      agrees (step a) (step b) := by
    obtain ⟨hp, hd, hb⟩ := h
    have hc : b.black b.pos = a.black a.pos := hp ▸ hb _ ha
    have ht : turn (b.black b.pos) b.dir = turn (a.black a.pos) a.dir := by rw [hc, hd]
    refine ⟨?_, ht, ?_⟩
    · change b.pos + vec n (turn _ _) = proj (a.pos + vec 0 (turn _ _))
      rw [move, ht, hp]
    · intro q hq
      change Function.update b.black b.pos (!b.black b.pos) (proj q) =
        Function.update a.black a.pos (!a.black a.pos) q
      rw [hc, hp]
      by_cases eq : q = a.pos
      · subst q; simp
      · simp [Function.update_of_ne eq, Function.update_of_ne (fun e => eq (inj hq ha e)), hb q hq]
  have same (k : ℕ) : agrees (st 0 d k) (st n d k) := by
    induction k with
    | zero => exact ⟨Prod.ext (Int.cast_zero (R := ZMod n)).symm rfl, rfl, fun _ _ => rfl⟩
    | succ k ih => rw [st_succ, st_succ]; exact follow ih (bound k)
  intro he
  have eq := (congrArg Prod.fst (same t).1).symm.trans he
  have ht := bound t
  have hbad := cast_injective_on_interval (lo := lo) (hi := hi + 1) (by omega)
    (x := (show ℤ from (st 0 d t).pos.1)) (by omega) (y := hi + 1) (by omega) eq
  omega

private theorem escape_of_coverage (cover : type_of% @OMA.S_mo_199861.main)
    {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) :
    (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite := by
  intro hf
  change (Set.range (fun t : ℕ => (show ℤ from (st 0 d t).pos.1))).Finite at hf
  obtain ⟨lo, hl⟩ := hf.bddBelow
  obtain ⟨hi, hh⟩ := hf.bddAbove
  have bound (t : ℕ) := And.intro (hl (Set.mem_range_self t)) (hh (Set.mem_range_self t))
  let n := (hi - lo + 1).toNat + 5
  have hn : 5 ≤ n := by dsimp [n]; omega
  have width : hi - lo + 1 < (n : ℤ) := by dsimp [n]; omega
  obtain ⟨t, ht⟩ := cover n hn d hd (((hi + 1 : ℤ) : ZMod n), 0)
  exact misses_column_of_trapped d bound width t (congrArg Prod.fst ht)

/-- Every visited cell has a visited upper neighbor if H2 holds. -/
private theorem extend_hit (h : H2) {n : ℕ} (hn : 5 ≤ n) {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)))
    {x : ZMod n} {y : ZMod 6} (hit : (∃ t, (st n d t).pos = (x, y))) :
    (∃ t, (st n d t).pos = (x, y + 1)) := by
  let headings : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  let Hit (n : ℕ) (d : ℤ × ℤ) (x : ZMod n) (y : ZMod 6) : Prop :=
    ∃ t, (st n d t).pos = (x, y)
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (n : ℕ) (d : ℤ × ℤ) : (ZMod n × ZMod 6) := (d.1, d.2)
  have neg_heading {d} (hd : d ∈ headings) : -d ∈ headings := by
    rcases hd with h | h | h | h <;> change d = _ at h <;> subst d <;>
      simp [headings]
  have vec_neg (n : ℕ) (d : ℤ × ℤ) : vec n (-d) = -vec n d := by
    ext <;> simp [vec]
  -- Reverse the incoming edge and translate the reversed white seed back to the origin.
  let reverseAt {n : ℕ} (off : (ZMod n × ZMod 6)) (s : St n) : St n :=
    ⟨fun q => s.black (q - off), s.pos - vec n s.dir + off, -s.dir⟩
  have reverse_pos {n : ℕ} (off : (ZMod n × ZMod 6)) (s : St n) :
      (reverseAt off (step s)).pos = s.pos + off := by
    change s.pos + vec n (turn (s.black s.pos) s.dir) - vec n (turn (s.black s.pos) s.dir) + off = _
    abel
  have reverse_step {n : ℕ} (off : (ZMod n × ZMod 6)) (s : St n) :
      step (reverseAt off (step s)) = reverseAt off s := by
    have hc : (reverseAt off (step s)).black (s.pos + off) = !s.black s.pos := by
      change Function.update s.black s.pos (!s.black s.pos) (s.pos + off - off) = _
      simp
    have hd : turn ((reverseAt off (step s)).black (reverseAt off (step s)).pos)
        (reverseAt off (step s)).dir = -s.dir := by
      rw [reverse_pos, hc]
      change turn (!s.black s.pos) (-turn (s.black s.pos) s.dir) = -s.dir
      cases s.black s.pos <;> ext <;> simp [turn]
    apply state_ext
    · intro q
      change Function.update (reverseAt off (step s)).black (reverseAt off (step s)).pos
        (!(reverseAt off (step s)).black (reverseAt off (step s)).pos) q = s.black (q - off)
      rw [reverse_pos, hc]
      by_cases h : q = s.pos + off
      · subst q; simp
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (fun e => h (sub_eq_iff_eq_add.mp e)) ..
    · change (reverseAt off (step s)).pos + vec n (turn _ _) = _
      rw [hd, reverse_pos, vec_neg]
      change s.pos + off + -vec n s.dir = s.pos - vec n s.dir + off
      abel
    · exact hd
  have reverse_twice {n : ℕ} (s : St n) : reverseAt 0 (reverseAt 0 s) = s := by
    apply state_ext <;> simp [reverseAt, vec_neg]
  have step_inj (n : ℕ) : Function.Injective (@step n) := by
    intro s t h
    have hh : reverseAt 0 s = reverseAt 0 t := by rw [← reverse_step 0 s, h, reverse_step]
    simpa only [reverse_twice] using congrArg (reverseAt 0) hh
  -- The valid headings, positions and colorings form a finite set. Injectivity gives a period.
  have late_return {n : ℕ} [NeZero n] {d} (hd : d ∈ headings) (t : ℕ) :
      ∃ k, st n d (t + k) = st n d 0 := by
    classical
    let : Finite headings := by change headings.Finite; simp [headings]
    let f (i : ℕ) : ((ZMod n × ZMod 6) → Bool) × (ZMod n × ZMod 6) × headings :=
      ((st n d i).black, (st n d i).pos, ⟨(st n d i).dir, st_dir_mem n hd i⟩)
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
    have he : st n d a = st n d b :=
      state_ext (congrFun (congrArg Prod.fst hab)) (congrArg (fun u => u.2.1) hab)
        (congrArg (fun u => u.2.2.val) hab)
    obtain ⟨p, hp, ret⟩ : ∃ p > 0, Function.IsPeriodicPt step p (st n d 0) := by
      rcases lt_or_gt_of_ne hne with hab' | hab'
      · exact ⟨b - a, by omega, Function.iterate_cancel (step_inj n) he.symm⟩
      · exact ⟨a - b, by omega, Function.iterate_cancel (step_inj n) he⟩
    have hle : t ≤ p * t := by simpa using Nat.mul_le_mul_right t hp
    refine ⟨p * t - t, ?_⟩
    rw [Nat.add_sub_of_le hle]
    exact ret.mul_const t
  have reverse_iterate {n : ℕ} (off : (ZMod n × ZMod 6)) (s : St n) (k : ℕ) :
      step^[k] (reverseAt off (step^[k] s)) = reverseAt off s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, reverse_step]
  have reverse_time {n : ℕ} [NeZero n] {d} (hd : d ∈ headings) (t : ℕ) :
      ∃ k, st n (-d) k = reverseAt (vec n d) (st n d t) := by
    obtain ⟨k, hk⟩ := late_return (n := n) hd t
    have seed : reverseAt (vec n d) (st n d 0) = st n (-d) 0 := by
      apply state_ext <;> simp [st, reverseAt]
    refine ⟨k, ?_⟩
    change step^[k] (st n (-d) 0) = _
    rw [← seed, ← hk, show st n d (t + k) = step^[k] (st n d t) by
      rw [Nat.add_comm, st, Function.iterate_add_apply]; rfl]
    exact reverse_iterate _ _ _
  have reverse_hit {n : ℕ} [NeZero n] {d} (hd : d ∈ headings)
      {x : ZMod n} {y : ZMod 6} (h : Hit n d x y) :
      Hit n (-d) (x + (vec n d).1) (y + (vec n d).2) := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨k, hk⟩ := reverse_time (n := n) hd (t + 1)
    exact ⟨k, by rw [hk, st_succ, reverse_pos, ht]; rfl⟩
  -- Reversing a downward crossing gives an upward crossing in the opposite seed orbit.
  have used_edge (h : H2) {n : ℕ} (hn : 5 ≤ n) {d} (hd : d ∈ headings)
      (t : ℕ) (x : ZMod n) (y : ZMod 6)
      (e : ((st n d t).pos = (x, y) ∧ (st n d (t + 1)).pos = (x, y + 1)) ∨
        ((st n d t).pos = (x, y + 1) ∧ (st n d (t + 1)).pos = (x, y))) :
      Hit n d x (y + 2) := by
    rcases e with ⟨s, e⟩ | ⟨s, e⟩
    · exact h n hn d hd t x y s e
    · let : NeZero n := ⟨by omega⟩
      let off := vec n d
      obtain ⟨k, hk⟩ := reverse_time (n := n) hd (t + 1 + 1)
      have first : (st n (-d) k).pos = (x + off.1, y + off.2) := by
        rw [hk, st_succ, reverse_pos, e]; rfl
      have next : (st n (-d) (k + 1)).pos = (x + off.1, (y + off.2) + 1) := by
        rw [st_succ, hk, st_succ n d (t + 1), reverse_step, st_succ, reverse_pos, s]
        apply Prod.ext
        · rfl
        · change y + 1 + off.2 = y + off.2 + 1
          abel
      have hit := reverse_hit (neg_heading hd) (h n hn (-d) (neg_heading hd) k _ _ first next)
      simpa [off, vec_neg, add_right_comm] using hit
  let Vertical (d : ℤ × ℤ) : Prop := d = (0, 1) ∨ d = (0, -1)
  have vertical_or_next {n : ℕ} (s : St n) (hd : s.dir ∈ headings) :
      Vertical s.dir ∨ Vertical (step s).dir := by
    change Vertical s.dir ∨ Vertical (turn (s.black s.pos) s.dir)
    rcases hd with h | h | h | h <;> change s.dir = _ at h <;> rw [h] <;>
      cases s.black s.pos <;> simp [Vertical, turn]
  have next_pos (n : ℕ) (d : ℤ × ℤ) (t : ℕ) :
      (st n d (t + 1)).pos = (st n d t).pos + vec n (st n d (t + 1)).dir := by
    rw [st_succ]
    rfl
  have extend_outgoing (h : H2) {n : ℕ} (hn : 5 ≤ n) {d} (hd : d ∈ headings)
      {x : ZMod n} {y : ZMod 6} (t : ℕ) (hp : (st n d t).pos = (x, y))
      (hv : Vertical (st n d (t + 1)).dir) : Hit n d x (y + 1) := by
    obtain hv | hv := hv
    · exact ⟨t + 1, by rw [next_pos, hp, hv]; simp [vec, Prod.add_def]⟩
    · have hnext : (st n d (t + 1)).pos = (x, y - 1) := by
        rw [next_pos, hp, hv]; simp [vec, Prod.add_def, sub_eq_add_neg]
      have hh := used_edge h hn hd t x (y - 1) (Or.inr ⟨by simpa using hp, hnext⟩)
      rwa [show y - 1 + 2 = y + 1 by ring] at hh
  have extend_incoming (h : H2) {n : ℕ} (hn : 5 ≤ n) {d} (hd : d ∈ headings)
      {x : ZMod n} {y : ZMod 6} (t : ℕ) (hp : (st n d (t + 1)).pos = (x, y))
      (hv : Vertical (st n d (t + 1)).dir) : Hit n d x (y + 1) := by
    have prev := eq_sub_of_add_eq ((next_pos n d t).symm.trans hp)
    obtain hv | hv := hv <;> rw [hv] at prev
    · have hprev : (st n d t).pos = (x, y - 1) := by simpa [vec, Prod.sub_def] using prev
      have hh := used_edge h hn hd t x (y - 1) (Or.inl ⟨hprev, by simpa using hp⟩)
      rwa [show y - 1 + 2 = y + 1 by ring] at hh
    · exact ⟨t, by simpa [vec, Prod.sub_def] using prev⟩
  obtain ⟨t, ht⟩ : ∃ t, (st n d (t + 1)).pos = (x, y) := by
    obtain ⟨k, hk⟩ := hit
    cases k with
    | zero =>
      let : NeZero n := ⟨by omega⟩
      obtain ⟨u, hu⟩ := late_return hd 1 (n := n)
      exact ⟨u, by rw [Nat.add_comm, hu]; exact hk⟩
    | succ t => exact ⟨t, hk⟩
  -- Each visit is incident to a vertical edge on arrival or on departure.
  rcases vertical_or_next _ (st_dir_mem n hd (t + 1)) with hv | hv
  · exact extend_incoming h hn hd t ht hv
  · exact extend_outgoing h hn hd (t + 1) ht (by rwa [st_succ n d (t + 1)])

theorem main : H1 → H2 → type_of% @OMA.S_mo_199861.main := by
  let Hit (n : ℕ) (d : ℤ × ℤ) (x : ZMod n) (y : ZMod 6) : Prop :=
    ∃ t, (st n d t).pos = (x, y)
  intro escape extend n hn d hd ⟨x, y⟩
  obtain ⟨t, ht⟩ := reaches_column hn (escape_heading escape hd) hd x
  let r := (st n d t).pos.2
  have all_rows (k : ℕ) : Hit n d x (r + k) := by
    induction k with
    | zero => simpa using (show Hit n d x r from ⟨t, Prod.ext ht rfl⟩)
    | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using extend_hit extend hn hd ih
  change Hit n d x y
  simpa [add_comm] using all_rows (y - r).val

/-- The cylinder and edge conditions are both necessary for full coverage. -/
theorem coverage_iff : (type_of% @OMA.S_mo_199861.main) ↔ H1 ∧ H2 := by
  refine ⟨fun cover => ⟨⟨escape_of_coverage cover ?_, escape_of_coverage cover ?_⟩, ?_⟩,
    fun h => main h.1 h.2⟩
  · simp
  · simp
  · intro n hn d hd t x y _ _
    exact cover n hn d hd (x, y + 2)

end

end OMA.R_mo_199861_R1
