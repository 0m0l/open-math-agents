import OMAReductions.R_oeis_a363381_R1_H2_R1

/-!
# Dyadic tomography for Young's prime-square problem
Credit: @qtyan0721. Parent opposite-edge reduction by @ajghergich.

For any prescribed list of an odd number of placements, the sum
of pullbacks on binary colorings of a dyadic torus is invertible.
The two half-period translations can be exchanged by a motion.
First take their sum, then a single difference, to descend one level.
Applying the inverse to point indicators reads the prototype from
the board alone. There is no toroidal tiling assumption.

The remaining problems involve just the placements. Exclude one
vertical and one horizontal boundary line in the source. Find a
scale where the decoded support has more than p points or contains
a residue with no allowed lift. At small scales a failed test saves
constructing any shape. At 2^k >= p, recover gives the exact shape.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R3
open OMA.S_oeis_a363381 Finset
open OMA.R_oeis_a363381_R1 (move_add move_inv)

private theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide

private theorem slide {d : Cell} {f : Cell → ZMod 2}
    (h : ∀ x, f (x + d) = f x) (x : Cell) (z : ℤ) :
    f (x + z • d) = f x := by
  have aux (n : ℕ) (y : Cell) : f (y + n • d) = f y := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, h, ih]
  cases z with
  | ofNat n => simpa using aux n x
  | negSucc n =>
    have a := aux (n+1) (x - (n+1) • d)
    rw [sub_add_cancel] at a
    rw [Int.negSucc_eq, neg_smul, ← sub_eq_add_neg]
    simpa only [Nat.cast_add, Nat.cast_one, ← natCast_zsmul] using a.symm

private theorem reflectHalf {f : Cell → ZMod 2} {d : Cell}
    (h : ∀ x, f (x + (d + d)) = f x) (x : Cell) :
    f (x + -d) = f (x + d) := by
  simpa [← add_assoc] using (h (x + -d)).symm

/-- Odd sums of grid motions have trivial kernel on binary colorings
periodic in both variables with period a power of two. -/
theorem dyadicKernel {n : ℕ} (ho : Odd n) (m : Fin n → Motion) (v : Fin n → Cell)
    (k : ℕ) (f : Cell → ZMod 2)
    (hx : ∀ x, f (x + ((2:ℤ)^k, 0)) = f x)
    (hy : ∀ x, f (x + (0, (2:ℤ)^k)) = f x)
    (hz : ∀ x, ∑ i, f ((m i).move x + v i) = 0) :
    ∀ x, f x = 0 := by
  induction k generalizing f with
  | zero =>
    have eq (x y : Cell) : f y = f x := by
      have a := slide hx x (y.1-x.1)
      have b := slide hy (x + (y.1-x.1) • ((2:ℤ)^0, 0)) (y.2-x.2)
      have e : x + (y.1-x.1) • ((2:ℤ)^0, 0) + (y.2-x.2) • (0,(2:ℤ)^0) = y := by
        ext <;> simp
      rw [e, a] at b
      exact b
    intro x
    have a : ∑ _i : Fin n, f x = 0 :=
      (sum_congr rfl (fun i _ => eq x ((m i).move x + v i) |>.symm)).trans (hz x)
    obtain ⟨j,rfl⟩ := ho
    simpa [sum_const, add_smul, two_mul, twice] using a
  | succ k ih =>
    let a : Cell := ((2:ℤ)^k, 0)
    let b : Cell := (0, (2:ℤ)^k)
    have ha (x : Cell) : f (x + (a+a)) = f x := by
      simpa [a, pow_succ, mul_two, Prod.mk_add_mk] using hx x
    have hb (x : Cell) : f (x + (b+b)) = f x := by
      simpa [b, pow_succ, mul_two, Prod.mk_add_mk] using hy x
    have signs (g : Cell → ZMod 2) (ga : ∀ x, g (x + (a+a)) = g x)
        (gb : ∀ x, g (x + (b+b)) = g x) (x : Cell) (u : Motion) :
        (g (x + u.move a) = g (x+a) ∧ g (x + u.move b) = g (x+b)) ∨
        (g (x + u.move a) = g (x+b) ∧ g (x + u.move b) = g (x+a)) := by
      have e := reflectHalf ga x
      have e' := reflectHalf gb x
      obtain ⟨s,r,t⟩ := u
      cases s <;> cases r <;> cases t <;>
        simp [Motion.move, a, b] at e e' ⊢ <;> simp [e,e']
    have half (g : Cell → ZMod 2)
        (ga : ∀ x, g (x + (a+a)) = g x) (gb : ∀ x, g (x + (b+b)) = g x)
        (gz : ∀ x, ∑ i, g ((m i).move x + v i) = 0)
        (diag : ∀ x, g (x + a) = g (x + b)) : ∀ x, g x = 0 := by
      let h := fun x => g (x+a) + g x
      have ua (x) : h (x+a) = h x := by
        simp only [h, add_assoc, ga, add_comm (g x)]
      have ub (x) : h (x+b) = h x := by
        simpa only [h, diag] using (show g (x+b+b) + g (x+b) = g (x+b) + g x by
          rw [add_assoc, gb, add_comm])
      have uz (x) : ∑ i, h ((m i).move x + v i) = 0 := by
        simp only [h, sum_add_distrib, gz, add_zero]
        refine (sum_congr rfl ?_).trans (gz (x+a))
        intro i _
        rw [move_add, add_right_comm _ ((m i).move a)]
        rcases signs g ga gb ((m i).move x + v i) (m i) with u | u
        · exact u.1.symm
        · exact (diag _).trans u.1.symm
      have e : ∀ x, g (x+a) = g x := by
        intro x
        exact add_right_cancel ((ih h ua ub uz x).trans (twice _).symm)
      exact ih g e (fun x => (diag x).symm.trans (e x)) gz
    let d := fun x => f (x+a) + f (x+b)
    have da (x) : d (x+(a+a)) = d x := by
      simp only [d, add_right_comm x (a+a), ha]
    have db (x) : d (x+(b+b)) = d x := by
      simp only [d, add_right_comm x (b+b), hb]
    have dd (x) : d (x+a) = d (x+b) := by
      simp only [d, add_assoc, ha, hb, add_comm b a, add_comm (f x)]
    have dz (x) : ∑ i, d ((m i).move x + v i) = 0 := by
      refine Eq.trans ?_ ((congrArg₂ (· + ·) (hz (x+a)) (hz (x+b))).trans (zero_add _))
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [move_add, move_add, add_right_comm _ ((m i).move a),
        add_right_comm _ ((m i).move b)]
      rcases signs f ha hb ((m i).move x + v i) (m i) with u | u
      · rw [u.1, u.2]
      · rw [u.1, u.2]; exact add_comm _ _
    apply half f ha hb hz
    intro x
    exact add_right_cancel ((half d da db dz dd x).trans (twice _).symm)

private theorem reduceCoord {q : ℤ} {f : Cell → ZMod 2}
    (hx : ∀ x, f (x + (q, 0)) = f x) (hy : ∀ x, f (x + (0, q)) = f x) (x : Cell) :
    f (x.1 % q, x.2 % q) = f x := by
  let y : Cell := (x.1 % q, x.2 % q)
  have h : y + (x.1/q) • (q, (0:ℤ)) + (x.2/q) • ((0:ℤ), q) = x := by
    ext <;> simp [y, mul_comm _ q, Int.emod_add_mul_ediv]
  have b := slide hy (y + (x.1/q) • (q,(0:ℤ))) (x.2/q)
  rw [h, slide hx] at b
  exact b.symm

private theorem move_mod {q : ℤ} {f : Cell → ZMod 2}
    (hx : ∀ x, f (x + (q, 0)) = f x) (hy : ∀ x, f (x + (0, q)) = f x)
    (g : Motion) (v x : Cell) :
    f (g.move (x + (q,0)) + v) = f (g.move x + v) ∧
    f (g.move (x + (0,q)) + v) = f (g.move x + v) := by
  rw [move_add, move_add, add_right_comm _ (g.move (q,0)), add_right_comm _ (g.move (0,q))]
  have nx := slide hx (g.move x + v) (-1)
  have ny := slide hy (g.move x + v) (-1)
  have ax := hx (g.move x + v)
  have ay := hy (g.move x + v)
  obtain ⟨s,r,t⟩ := g
  cases s <;> cases r <;> cases t <;>
    simp [Motion.move] at nx ny ax ay ⊢ <;> simp [nx,ny,ax,ay]

/-- The dual color of a single residue can be solved for without a tile. -/
theorem dyadicDual {n : ℕ} (ho : Odd n) (m : Fin n → Motion) (v : Fin n → Cell)
    (k : ℕ) (z : Cell) :
    let q := (2:ℤ)^k
    ∃ f : Cell → ZMod 2, (∀ x, f (x + (q,0)) = f x) ∧
      (∀ x, f (x + (0,q)) = f x) ∧
      ∀ x : Cell, ∑ i, f ((m i).move x + v i) =
        if (x.1 % q, x.2 % q) = z then 1 else 0 := by
  let q := (2:ℤ)^k
  have hq : 0 < q := by exact pow_pos (by decide : (0:ℤ) < 2) k
  let V := {f : Cell → ZMod 2 // (∀ x, f (x+(q,0)) = f x) ∧ (∀ x, f (x+(0,q)) = f x)}
  let R : V → (Fin q.toNat × Fin q.toNat → ZMod 2) :=
    fun f x => f.val (x.1.val, x.2.val)
  have ri : Function.Injective R := by
    intro f g h
    apply Subtype.ext
    funext x
    have b (a : ℤ) : a % q < q := Int.emod_lt_of_pos _ hq
    have c (a : ℤ) : 0 ≤ a % q := Int.emod_nonneg _ hq.ne'
    have e := congrFun h (⟨(x.1%q).toNat, by have := b x.1; omega⟩,
      ⟨(x.2%q).toNat, by have := b x.2; omega⟩)
    rw [← reduceCoord f.property.1 f.property.2 x, ← reduceCoord g.property.1 g.property.2 x]
    simpa only [R, Int.toNat_of_nonneg (c _)] using e
  let _ : Finite V := Finite.of_injective R ri
  let A : V → V := fun f =>
    ⟨fun x => ∑ i, f.val ((m i).move x + v i),
      fun x => sum_congr rfl fun i _ => (move_mod f.property.1 f.property.2 (m i) (v i) x).1,
      fun x => sum_congr rfl fun i _ => (move_mod f.property.1 f.property.2 (m i) (v i) x).2⟩
  have ai : Function.Injective A := by
    intro f g h
    have hz (x : Cell) : ∑ i, (f.val - g.val) ((m i).move x + v i) = 0 := by
      simp only [Pi.sub_apply, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrArg (fun w : V => w.val x) h)
    apply Subtype.ext
    funext x
    exact sub_eq_zero.mp (dyadicKernel ho m v k (f.val - g.val)
      (fun y => congrArg₂ (· - ·) (f.property.1 y) (g.property.1 y))
      (fun y => congrArg₂ (· - ·) (f.property.2 y) (g.property.2 y)) hz x)
  let e : V := ⟨fun x => if (x.1 % q,x.2 % q) = z then 1 else 0,
    fun x => by simp, fun x => by simp⟩
  obtain ⟨f,h⟩ := Finite.surjective_of_injective ai e
  exact ⟨f.val, f.property.1, f.property.2, fun x => congrArg (fun w : V => w.val x) h⟩

private theorem inBoard {p : ℕ} {x : Cell} :
    x ∈ board p ↔ 0 ≤ x.1 ∧ x.1 < (p:ℤ) ∧ 0 ≤ x.2 ∧ x.2 < (p:ℤ) := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp h
    simp at hij ⊢
    exact hij
  · intro h
    refine mem_image.mpr ⟨(x.1.toNat,x.2.toNat), mem_product.mpr
      ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩, ?_⟩
    · dsimp; omega
    · dsimp; omega
    · simp [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]

private theorem tally {p : ℕ} (Q : Finset Cell) (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy Q (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i ≠ j → copy Q (m i) (v i) ∩ copy Q (m j) (v j) = ∅)
    (cover : ∀ x, x ∈ board p → ∃ i, x ∈ copy Q (m i) (v i)) (f : Cell → ZMod 2) :
    ∑ x ∈ board p, f x = ∑ y ∈ Q, ∑ i, f ((m i).move y + v i) := by
  let C := fun i => copy Q (m i) (v i)
  have allC : board p = univ.biUnion C := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨cover x, fun ⟨i,hi⟩ => sub i hi⟩
  have dis : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact disjoint_iff_inter_eq_empty.mpr (sep i j hij)
  rw [allC, sum_biUnion dis, sum_comm (s := Q)]
  apply sum_congr rfl
  intro i _
  apply sum_image
  intro x _ y _ h
  obtain ⟨w,hw⟩ := move_inv (m i)
  simpa only [hw] using congrArg w.move (add_right_cancel h)

/-- Exact reconstruction on any dyadic grid containing the board.
The input to the linear systems depends only on the placements. -/
theorem recover {p k : ℕ} (hp : p ≤ 2^k) (Q : Finset Cell) (hq : Q ⊆ board p)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy Q (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i ≠ j → copy Q (m i) (v i) ∩ copy Q (m j) (v j) = ∅)
    (cover : ∀ x, x ∈ board p → ∃ i, x ∈ copy Q (m i) (v i))
    (F : Cell → Cell → ZMod 2)
    (inv : ∀ z x : Cell, ∑ i, F z ((m i).move x + v i) =
      if (x.1 % (2:ℤ)^k, x.2 % (2:ℤ)^k) = z then 1 else 0) :
    ((board (2^k)).filter fun z => (∑ x ∈ board p, F z x) = 1) = Q := by
  have bound (y) (hy : y ∈ Q) : y ∈ board (2^k) := by
    have a := inBoard.mp (hq hy)
    apply inBoard.mpr
    omega
  ext z
  have row : (∑ x ∈ board p, F z x) = if z ∈ Q then 1 else 0 := by
    rw [tally Q m v sub sep cover]
    calc
      _ = ∑ y ∈ Q, if y = z then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro y hy
        have e := inBoard.mp (bound y hy)
        simp only [Nat.cast_pow, Nat.cast_ofNat] at e
        rw [inv, Int.emod_eq_of_lt e.1 e.2.1, Int.emod_eq_of_lt e.2.2.1 e.2.2.2]
      _ = _ := by simp
  rw [mem_filter, row]
  by_cases hz : z ∈ Q
  · simp [hz, bound z hz]
  · simp [hz]

/-- Small periods give a necessary support test even when many cells
are identified. No coordinate or orientation restriction on the copies. -/
theorem foldedSupport {p k : ℕ} (Q : Finset Cell)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy Q (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i ≠ j → copy Q (m i) (v i) ∩ copy Q (m j) (v j) = ∅)
    (cover : ∀ x, x ∈ board p → ∃ i, x ∈ copy Q (m i) (v i))
    (F : Cell → Cell → ZMod 2)
    (inv : ∀ z x : Cell, ∑ i, F z ((m i).move x + v i) =
      if (x.1 % (2:ℤ)^k, x.2 % (2:ℤ)^k) = z then 1 else 0) :
    ((board (2^k)).filter fun z => (∑ x ∈ board p, F z x) = 1) ⊆
      Q.image (fun y => (y.1 % (2:ℤ)^k, y.2 % (2:ℤ)^k)) := by
  intro z hz
  have eq := (mem_filter.mp hz).2
  rw [tally Q m v sub sep cover] at eq
  by_contra hn
  have e : ∑ y ∈ Q, ∑ i, F z ((m i).move y + v i) = 0 := by
    apply sum_eq_zero
    intro y hy
    exact (inv z y).trans (if_neg fun h => hn (mem_image.mpr ⟨y,hy,h⟩))
  exact zero_ne_one (e.symm.trans eq)

/-- A single orientation parity (rotations after choosing a reference). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ (m : Fin p → Motion) (v : Fin p → Cell),
    let sign := fun i => ((m i).swap.xor (m i).negx).xor (m i).negy
    (∀ i j, sign i = sign j) →
    ∀ a b : ℤ, (a = 0 ∨ a = (p:ℤ)-1) → (b = 0 ∨ b = (p:ℤ)-1) →
    ∃ k : ℕ, ∀ F : Cell → Cell → ZMod 2,
      let q := (2:ℤ)^k
      (∀ z x, F z (x+(q,0)) = F z x) →
      (∀ z x, F z (x+(0,q)) = F z x) →
      (∀ z x : Cell, ∑ i, F z ((m i).move x + v i) =
        if (x.1 % q, x.2 % q) = z then 1 else 0) →
      let S := (board (2^k)).filter fun z => (∑ x ∈ board p, F z x) = 1
      p < S.card ∨ ∃ z ∈ S, ∀ y ∈ board p, y.1 ≠ a → y.2 ≠ b →
        (∀ i, (m i).move y + v i ∈ board p) → (y.1 % q, y.2 % q) ≠ z

/-- Both orientation parities occur. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ (m : Fin p → Motion) (v : Fin p → Cell),
    let sign := fun i => ((m i).swap.xor (m i).negx).xor (m i).negy
    (∃ i j, sign i ≠ sign j) →
    ∀ a b : ℤ, (a = 0 ∨ a = (p:ℤ)-1) → (b = 0 ∨ b = (p:ℤ)-1) →
    ∃ k : ℕ, ∀ F : Cell → Cell → ZMod 2,
      let q := (2:ℤ)^k
      (∀ z x, F z (x+(q,0)) = F z x) →
      (∀ z x, F z (x+(0,q)) = F z x) →
      (∀ z x : Cell, ∑ i, F z ((m i).move x + v i) =
        if (x.1 % q, x.2 % q) = z then 1 else 0) →
      let S := (board (2^k)).filter fun z => (∑ x ∈ board p, F z x) = 1
      p < S.card ∨ ∃ z ∈ S, ∀ y ∈ board p, y.1 ≠ a → y.2 ≠ b →
        (∀ i, (m i).move y + v i ∈ board p) → (y.1 % q, y.2 % q) ≠ z

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1.H2 := by
  classical
  intro same mixed p hp ho Q hQ
  obtain ⟨size, inc, m, v, sub, sep, cover⟩ := hQ
  by_contra hn
  have miss (r : Cell → ℤ)
      (h : ¬ ((∃ x ∈ Q, r x = 0) ∧ (∃ x ∈ Q, r x = (p:ℤ)-1))) :
      ∃ a : ℤ, (a = 0 ∨ a = (p:ℤ)-1) ∧ ∀ x ∈ Q, r x ≠ a := by
    by_cases h0 : ∃ x ∈ Q, r x = 0
    · exact ⟨_, Or.inr rfl, fun x hx e => h ⟨h0, x, hx, e⟩⟩
    · exact ⟨_, Or.inl rfl, fun x hx e => h0 ⟨x,hx,e⟩⟩
  obtain ⟨a,ha,ax⟩ := miss Prod.fst (fun h => hn (Or.inl h))
  obtain ⟨b,hb,by'⟩ := miss Prod.snd (fun h => hn (Or.inr h))
  let sign := fun i => ((m i).swap.xor (m i).negx).xor (m i).negy
  have applyScale (k : ℕ) :
      ∃ F : Cell → Cell → ZMod 2,
        let q := (2:ℤ)^k
        (∀ z x, F z (x+(q,0)) = F z x) ∧
        (∀ z x, F z (x+(0,q)) = F z x) ∧
        (∀ z x : Cell, ∑ i, F z ((m i).move x + v i) =
          if (x.1 % q, x.2 % q) = z then 1 else 0) ∧
        let S := (board (2^k)).filter fun z => (∑ x ∈ board p, F z x) = 1
        ¬ (p < S.card ∨ ∃ z ∈ S, ∀ y ∈ board p, y.1 ≠ a → y.2 ≠ b →
          (∀ i, (m i).move y + v i ∈ board p) → (y.1 % q, y.2 % q) ≠ z) := by
    let F := fun z => Classical.choose (dyadicDual ho m v k z)
    have hf := fun z => Classical.choose_spec (dyadicDual ho m v k z)
    refine ⟨F, fun z => (hf z).1, fun z => (hf z).2.1, fun z => (hf z).2.2, ?_⟩
    have hs := foldedSupport (k := k) Q m v sub sep cover F (fun z => (hf z).2.2)
    dsimp only
    intro contra
    rcases contra with large | ⟨z,hz,bad⟩
    · exact (not_lt_of_ge ((card_le_card hs).trans (card_image_le.trans size.le))) large
    · obtain ⟨y,hy,e⟩ := mem_image.mp (hs hz)
      exact bad y (inc hy) (ax y hy) (by' y hy)
        (fun i => sub i (mem_image.mpr ⟨y,hy,rfl⟩)) e
  by_cases h : ∀ i j, sign i = sign j
  · obtain ⟨k,bad⟩ := same p hp ho m v h a b ha hb
    obtain ⟨F,hx,hy,hi,ok⟩ := applyScale k
    exact ok (bad F hx hy hi)
  · have d : ∃ i j, sign i ≠ sign j := by
      by_contra hd
      exact h fun i j => by_contra fun e => hd ⟨i,j,e⟩
    obtain ⟨k,bad⟩ := mixed p hp ho m v d a b ha hb
    obtain ⟨F,hx,hy,hi,ok⟩ := applyScale k
    exact ok (bad F hx hy hi)

end OMA.R_oeis_a363381_R1_H2_R1_H2_R3
