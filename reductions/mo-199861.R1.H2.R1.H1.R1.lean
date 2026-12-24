import OMAReductions.R_mo_199861_R1_H2_R1

-- Credit: @yizhizhangxiu
/-!
# Local obstructions to filling a column of the six-row torus

For the east seed, reduce the finite counting inequality to two local tests.
At the top of any incomplete run of visited cells, the ant must touch the
southern neighbor. Its white and black passages either touch both horizontal
neighbors, or turn around the same corner in reverse order. In the latter
case the axis of arrival changes at the same cell. A checkerboard invariant
rules that out for every even circumference.

The recurrence argument adapts @UlteriorAI's reductions/mo-199861.R1.lean.
The finite horizon is the parent bound by @ksepehr.
-/

namespace OMA.R_mo_199861_R1_H2_R1_H1_R1

open OMA.S_mo_199861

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

private theorem repeat_seed (n : ℕ) [NeZero n] :
    ∃ p > 0, Function.IsPeriodicPt step p (st n (1,0) 0) := by
  classical
  let headings : Set (ℤ × ℤ) := {(1,0),(0,1),(-1,0),(0,-1)}
  let turn (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
    if b then (-d.2, d.1) else (d.2, -d.1)
  let vec (m : ℕ) (d : ℤ × ℤ) : ZMod m × ZMod 6 := (d.1,d.2)
  have vec_neg (m : ℕ) (d : ℤ × ℤ) : vec m (-d) = -vec m d := by
    ext <;> simp [vec]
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
  let : Finite headings := by change headings.Finite; simp [headings]
  let f (i : ℕ) : ((ZMod n × ZMod 6) → Bool) × (ZMod n × ZMod 6) × headings :=
    ((st n (1,0) i).black, (st n (1,0) i).pos,
      ⟨(st n (1,0) i).dir, st_dir_mem n (by simp) i⟩)
  obtain ⟨a,b,hne,hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he : st n (1,0) a = st n (1,0) b :=
    state_ext (congrFun (congrArg Prod.fst hab)) (congrArg (fun u => u.2.1) hab)
      (congrArg (fun u => u.2.2.val) hab)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b-a, by omega, Function.iterate_cancel (step_inj n) he.symm⟩
  · exact ⟨a-b, by omega, Function.iterate_cancel (step_inj n) he⟩

-- A position determines the axis of arrival on the bipartite torus.
private theorem axis {n : ℕ} (hn : 2 ∣ n) (t : ℕ) :
    let s := st n (1,0) t
    ZMod.castHom hn (ZMod 2) s.pos.1 + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) s.pos.2
      + (s.dir.1 : ZMod 2) = 1 := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [st_succ]
    have hm := st_dir_mem n (d := (1,0)) (by simp) t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have neg : -(1 : ZMod 2) = 1 := by decide
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hm with hd|hd|hd|hd <;> cases hb : (st n (1,0) t).black (st n (1,0) t).pos <;>
      simp [step, hb, hd, neg, -ZMod.castHom_apply] at ih ⊢ <;>
      first | linear_combination ih | linear_combination ih + two

-- Every hit has an opposite-color hit: take the first return to this cell.
private theorem paired {n : ℕ} [NeZero n] (q : ZMod n × ZMod 6)
    (hit : ∃ t, (st n (1,0) t).pos = q) :
    ∀ b : Bool, ∃ t, (st n (1,0) t).pos = q ∧ (st n (1,0) t).black q = b := by
  classical
  obtain ⟨t,ht⟩ := hit
  obtain ⟨p,hp,per⟩ := repeat_seed n
  have ret : ∃ u, t < u ∧ (st n (1,0) u).pos = q := by
    refine ⟨t+p, by omega, ?_⟩
    have he : st n (1,0) p = st n (1,0) 0 := per
    rw [st, Function.iterate_add_apply]
    change (step^[t] (st n (1,0) p)).pos = q
    rw [he]
    exact ht
  let u := Nat.find ret
  obtain ⟨hu,hq⟩ := Nat.find_spec ret
  have color (i : ℕ) (h : t < i) (hi : i ≤ u) :
      (st n (1,0) i).black q = (!(st n (1,0) t).black q) := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [st_succ]
      by_cases he : t = i
      · subst i
        simp [step, ht]
      · have hn : q ≠ (st n (1,0) i).pos := fun eq =>
          Nat.find_min ret (show i < u by omega) ⟨by omega, eq.symm⟩
        simpa [step, hn] using ih (by omega) (by omega)
  intro b
  by_cases hb : (st n (1,0) t).black q = b
  · exact ⟨t,ht,hb⟩
  · refine ⟨u,hq,(color u hu le_rfl).trans ?_⟩
    exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hb

private theorem predecessor {n : ℕ} [NeZero n] (t : ℕ) :
    ∃ i, (st n (1,0) i).pos = (st n (1,0) t).pos -
      (((st n (1,0) t).dir.1 : ZMod n), ((st n (1,0) t).dir.2 : ZMod 6)) := by
  obtain ⟨p,hp,per⟩ := repeat_seed n
  have hs : step (st n (1,0) (t+p-1)) = st n (1,0) t := by
    rw [← st_succ, Nat.sub_add_cancel (by omega), st, Function.iterate_add_apply]
    change step^[t] (st n (1,0) p) = _
    rw [show st n (1,0) p = st n (1,0) 0 from per]
    rfl
  refine ⟨t+p-1, ?_⟩
  rw [← hs]
  simp [step]

/-- A visited T with its stem pointing down fills the cell just above its center. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ (x : ZMod n) (y : ZMod 6),
    let V := fun a b => ∃ t : ℕ, (st n (1,0) t).pos = (a,b)
    V x y → V x (y-1) → V (x-1) y → V (x+1) y → V x (y+1)

/-- On odd circumferences, traversing a southern corner in both directions
forces a visit to one of the two unused neighbors. Here u sees white and
v sees black. No temporal order is imposed. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ (x : ZMod n) (y : ZMod 6) (u v : ℕ),
    let a := st n (1,0) u
    let b := st n (1,0) v
    let V := fun i j => ∃ t : ℕ, (st n (1,0) t).pos = (i,j)
    a.pos = (x,y) → b.pos = (x,y) → a.black (x,y) = false → b.black (x,y) = true →
    (a.dir = (1,0) → b.dir = (0,1) → V (x+1) y ∨ V x (y+1)) ∧
    (a.dir = (0,1) → b.dir = (-1,0) → V (x-1) y ∨ V x (y+1))

theorem north {n : ℕ} (hn : 5 ≤ n) (hT : H1) (hOdd : H2)
    (x : ZMod n) (y : ZMod 6) (hit : ∃ t, (st n (1,0) t).pos = (x,y)) :
    ∃ t, (st n (1,0) t).pos = (x,y+1) := by
  let : NeZero n := ⟨by omega⟩
  let V := fun a b => ∃ t, (st n (1,0) t).pos = (a,b)
  by_contra no
  obtain ⟨u,hu,wu⟩ := paired (x,y) hit false
  obtain ⟨v,hv,bv⟩ := paired (x,y) hit true
  have white : V x (y-1) ∧
      (((st n (1,0) u).dir = (1,0) ∧ V (x-1) y) ∨
       ((st n (1,0) u).dir = (0,1) ∧ V (x+1) y)) := by
    obtain ⟨i,hi⟩ := predecessor (n := n) u
    have h := st_dir_mem n (d := (1,0)) (by simp) u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with d|d|d|d
    · exact ⟨⟨u+1, by simp [st_succ, step, hu, wu, d, sub_eq_add_neg]⟩,
        Or.inl ⟨d, i, by simpa [hu,d] using hi⟩⟩
    · exact ⟨⟨i, by simpa [hu,d] using hi⟩,
        Or.inr ⟨d, u+1, by simp [st_succ, step, hu, wu, d]⟩⟩
    · exact (no ⟨u+1, by simp [st_succ, step, hu, wu, d]⟩).elim
    · exact (no ⟨i, by simpa [hu,d] using hi⟩).elim
  have black :
      ((st n (1,0) v).dir = (-1,0) ∧ V (x+1) y) ∨
      ((st n (1,0) v).dir = (0,1) ∧ V (x-1) y) := by
    obtain ⟨i,hi⟩ := predecessor (n := n) v
    have h := st_dir_mem n (d := (1,0)) (by simp) v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with d|d|d|d
    · exact (no ⟨v+1, by simp [st_succ, step, hv, bv, d]⟩).elim
    · exact Or.inr ⟨d, v+1, by simp [st_succ, step, hv, bv, d, sub_eq_add_neg]⟩
    · exact Or.inl ⟨d, i, by simpa [hv,d] using hi⟩
    · exact (no ⟨i, by simpa [hv,d] using hi⟩).elim
  obtain ⟨south,alt⟩ := white
  have odd_of_turn (h : (↑(st n (1,0) u).dir.1 : ZMod 2) ≠
      (↑(st n (1,0) v).dir.1 : ZMod 2)) : Odd n := by
    rcases Nat.even_or_odd n with he|ho
    · have hn2 := even_iff_two_dvd.mp he
      have ha := axis hn2 u
      have hb := axis hn2 v
      dsimp only at ha hb
      rw [hu] at ha
      rw [hv] at hb
      exact (h (add_left_cancel (ha.trans hb.symm))).elim
    · exact ho
  rcases alt with ⟨du,le⟩|⟨du,ri⟩ <;> rcases black with ⟨dv,ri'⟩|⟨dv,le'⟩
  · exact no (hT n hn x y hit south le ri')
  · have ho := odd_of_turn (by simp [du,dv])
    have hr := (hOdd n hn ho x y u v hu hv wu bv).1 du dv
    exact no (hT n hn x y hit south le (hr.resolve_right no))
  · have ho := odd_of_turn (by simp [du,dv])
    have hl := (hOdd n hn ho x y u v hu hv wu bv).2 du dv
    exact no (hT n hn x y hit south (hl.resolve_right no) ri)
  · exact no (hT n hn x y hit south le' ri)

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H2_R1.H1 := by
  intro hT hOdd n hn
  let S := (Finset.range (3 * 20^n + 1)).image fun t => (st n (1,0) t).pos
  let C := S.image Prod.fst
  change 6 * C.card ≤ S.card
  have lift (x : ZMod n) (y : ZMod 6) (hy : (x,y) ∈ S) : (x,y+1) ∈ S := by
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hy
    obtain ⟨u,hu⟩ := north hn hT hOdd x y ⟨t,ht⟩
    obtain ⟨v,hv,he⟩ := OMA.R_mo_199861_R1_H2_R1.bound (n := n) (by omega)
      (1,0) (by simp) u
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (by omega), by rw [he,hu]⟩
  have sub : C ×ˢ (Finset.univ : Finset (ZMod 6)) ⊆ S := by
    rintro ⟨x,z⟩ hp
    obtain ⟨⟨a,y⟩,hy,he⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
    change a = x at he
    subst a
    have all (k : ℕ) : (x,y+(k : ZMod 6)) ∈ S := by
      induction k with
      | zero => simpa using hy
      | succ k ih => simpa [add_assoc] using lift x _ ih
    simpa using all (z-y).val
  have hc := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_univ, ZMod.card, Nat.mul_comm] at hc
  exact hc

end OMA.R_mo_199861_R1_H2_R1_H1_R1
