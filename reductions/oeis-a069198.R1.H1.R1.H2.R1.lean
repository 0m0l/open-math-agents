import OMAReductions.R_oeis_a069198_R1_H1_R1

/-!
# An entrance obstruction for A069198

We address the finite weight escape step of @TheBeems. This result is
independent of the other step on general periodic orbits. It makes no
classification assumption about cycles that change weight.

For an adjacent pair (x,y) write W = 2*x+3*y, d = x-y. Scaling by five
makes the pair (W+3*d,W-2*d). At constant weight, the blocks 133 and
1233 induce d ↦ -d/9 and d ↦ (W+d)/18. If a level persists for too long
then it contains a cycle. On the cycle d must lie between -W/153 and W/17.
One more substitution leaves three disjoint intervals.

A first entry can also happen inside a block. H1 eliminates the alternatives
by backward integer arithmetic. H2 justifies the block rule on the specified
trajectory, including the exceptional short words. H3 is the residual
problem of avoiding a particular pair preceding the middle of a 1233 block
that follows 133. The descent proves that these three facts suffice.

Joint work with the second Codex researcher, who found and formalized the
entrance exclusions in H1. The block maps originate in the public research
notes of @TheBeems on oeis-a069198.R1.H1, post 2503805.
-/

namespace OMA.R_oeis_a069198_R1_H1_R1_H2_R1

open OMA.S_oeis_a069198 Function

/-- Local inverse obstructions, using the dilated orbit from (5,30).
These apply to any relation satisfying the two backward conditions. -/
def H1 : Prop :=
  ∀ (R : ℤ → ℤ → Prop),
    (∀ {x y}, R x y → 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ (x%2 = 1 ∨ y%2 = 1)) →
    (∀ {x y}, R x y →
      (x%2 = 1 ∧ y = 6*x) ∨
      (y%2 = 1 ∧ y%3 ≠ 0 ∧ R (y-x) x) ∨
      (y%3 ≠ 0 ∧ R (2*y-x) x) ∨ R (3*y-x) x) →
    ∀ W d : ℤ, 0 < W → W%2 = 1 → W%3 ≠ 0 → d%2 = 1 →
    ((-W ≤ 153*d ∧ 1377*d ≤ W) ∨
      (152*W ≤ 2754*d ∧ 2754*d ≤ 154*W) ∨ (161*W ≤ 2754*d ∧ 17*d ≤ W)) →
    let X := W+3*d
    let Y := W-2*d
    let U := 2*W+d
    (¬ R (Y-X) X) ∧ (¬ R (2*Y-X) X) ∧
    (¬ R (2*U-Y) Y) ∧ (¬ R (3*U-Y) Y) ∧
    (∀ V : ℤ, 3*V = 3*W-d → (¬ R (V-U) U) ∧ (¬ R (2*V-U) U)) ∧
    (∀ e : ℤ, W+d = 18*e → e%2 = 1 →
      let V := 2*W-9*e
      let Z := W+3*e
      (¬ R (V-U) U) ∧ (¬ R (2*Z-V) V) ∧
      (R (3*V-U) U → -W ≤ 153*d ∧ 1377*d ≤ W))

/-- Two consecutive weight equalities on the specified trajectory force
one of two affine relations. The exceptional rays need care here. -/
def H2 : Prop :=
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let weight (q : ℕ × ℕ) : ℕ := 2 * q.1 + 3 * q.2
  let sub (q : ℕ × ℕ) : ℤ := (q.1 : ℤ) - q.2
  let state (n : ℕ) := (a (n+1), a (n+2))
  ∀ n : ℕ, let q := state n
    weight (G q) = weight q → weight (G (G q)) = weight q →
    let W := (weight q : ℤ)
    let d := sub q
    let e := sub (G q)
    0 < W ∧ W%3 ≠ 0 ∧ d%2 = 1 ∧ -W ≤ d ∧ d ≤ W ∧
      (d = -9*e ∨ (W%2 = 1 ∧ W+d = 18*e))

/-- An arithmetic obstruction to the last possible entrance. The set D
lies in a short interval and every point must have a predecessor in D
under one of the contractions. This condition involves no forward orbit
after the candidate entrance pair. -/
def H3 : Prop :=
  ∀ (n : ℕ) (W d : ℤ) (D : ℤ → Prop),
    0 < W → W%2 = 1 → W%3 ≠ 0 → d%2 = 1 → -W ≤ 153*d → 1377*d ≤ W →
    (∃ e : ℤ, W+d = 18*e ∧ e%2 = 1 ∧ D e) → D d →
    (∀ z, D z → -W ≤ 153*z ∧ 17*z ≤ W ∧ z%2 = 1 ∧
      (D (-9*z) ∨ D (18*z-W))) →
    2*(a (n+1) : ℤ) = W-d → 5*(a (n+2) : ℤ) = 2*W+d → False

section

private theorem scaled_digit (s : ℕ) :
    let z := 5*(step s : ℤ)
    (z%2 = 1 ∧ z%3 ≠ 0 ∧ z = 5*(s : ℤ)) ∨
    (z%3 ≠ 0 ∧ 2*z = 5*(s : ℤ)) ∨ 3*z = 5*(s : ℤ) := by
  unfold step
  split_ifs <;> omega

private theorem valid_state (n : ℕ) :
    let x := 5*(a (n+1) : ℤ)
    let y := 5*(a (n+2) : ℤ)
    0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ (x%2 = 1 ∨ y%2 = 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x := a (n+1)
    let y := a (n+2)
    let z := step (y+x)
    change 0 < 5*(x : ℤ) ∧ 0 < 5*(y : ℤ) ∧ 5*(x : ℤ) ≤ 3*(5*(y : ℤ)) ∧
      (5*(x : ℤ)%2 = 1 ∨ 5*(y : ℤ)%2 = 1) at ih
    change 0 < 5*(y : ℤ) ∧ 0 < 5*(z : ℤ) ∧ 5*(y : ℤ) ≤ 3*(5*(z : ℤ)) ∧
      (5*(y : ℤ)%2 = 1 ∨ 5*(z : ℤ)%2 = 1)
    have h := scaled_digit (y+x)
    dsimp only at h
    unfold z
    omega

private theorem prev_state :
  let T (n : ℕ) (x y : ℤ) := x = 5*(a (n+1) : ℤ) ∧ y = 5*(a (n+2) : ℤ)
  ∀ n x y, T n x y → y ≠ 6*x →
    ∃ m < n, (y%2 = 1 ∧ y%3 ≠ 0 ∧ T m (y-x) x) ∨
      (y%3 ≠ 0 ∧ T m (2*y-x) x) ∨ T m (3*y-x) x := by
  intro T n x y ht ne
  cases n with
  | zero =>
    have : x = 5 ∧ y = 30 := by
      obtain ⟨rfl,rfl⟩ := ht
      decide
    omega
  | succ n =>
    obtain ⟨rfl,rfl⟩ := ht
    let x := a (n+1)
    let y := a (n+2)
    let z := step (y+x)
    refine ⟨n,Nat.lt_succ_self _,?_⟩
    change ((5*(z : ℤ))%2 = 1 ∧ (5*(z : ℤ))%3 ≠ 0 ∧
      T n (5*(z : ℤ)-5*(y : ℤ)) (5*(y : ℤ))) ∨
      ((5*(z : ℤ))%3 ≠ 0 ∧ T n (2*(5*(z : ℤ))-5*(y : ℤ)) (5*(y : ℤ))) ∨
        T n (3*(5*(z : ℤ))-5*(y : ℤ)) (5*(y : ℤ))
    have h := scaled_digit (y+x)
    dsimp only at h
    unfold T z
    dsimp only [x,y] at h ⊢
    omega

private theorem tighten {W : ℤ} {D : ℤ → Prop} (hw : 0 < W)
    (base : ∀ z, D z → -W ≤ z ∧ z ≤ W ∧ z%2 = 1 ∧ (D (-9*z) ∨ D (18*z-W))) :
    ∀ z, D z → W%2 = 1 ∧ -W ≤ 153*z ∧ 17*z ≤ W ∧ z%2 = 1 ∧
      ((-W ≤ 153*z ∧ 1377*z ≤ W) ∨
       (152*W ≤ 2754*z ∧ 2754*z ≤ 154*W) ∨ (161*W ≤ 2754*z ∧ 17*z ≤ W)) := by
  have bound (k : ℕ) (z : ℤ) (hz : D z) (hk : W ≤ k + (z.natAbs : ℤ)) :
      W%2 = 1 ∧ -W ≤ 17*z ∧ 17*z ≤ W := by
    induction k generalizing z with
    | zero =>
      obtain ⟨_,_,ho,hp⟩ := base z hz
      rcases hp with hp|hp <;> have := base _ hp <;> omega
    | succ k ih =>
      obtain ⟨_,_,ho,hp⟩ := base z hz
      rcases hp with hp|hp
      · have := ih _ hp (by omega)
        omega
      · have hp' := base _ hp
        by_cases hu : -W ≤ 17*z ∧ 17*z ≤ W
        · exact ⟨by omega,hu⟩
        have := ih _ hp (by omega)
        omega
  have b (z) (hz : D z) := bound W.toNat z hz (by omega)
  have c (z) (hz : D z) : -W ≤ 153*z ∧ 17*z ≤ W := by
    have := b z hz
    rcases (base z hz).2.2.2 with hp|hp <;> have := b _ hp <;> omega
  have f (z) (hz : D z) :
      (-W ≤ 153*z ∧ 1377*z ≤ W) ∨ (8*W ≤ 153*z ∧ 17*z ≤ W) := by
    have := c z hz
    rcases (base z hz).2.2.2 with hp|hp <;> have := c _ hp <;> omega
  intro z hz
  refine ⟨(b z hz).1,(c z hz).1,(c z hz).2,(base z hz).2.2.1,?_⟩
  have := c z hz
  rcases (base z hz).2.2.2 with hp|hp <;> have := f _ hp <;> omega

set_option maxHeartbeats 2400000 in
private theorem descent (ha : H1) (hc : H3) {W : ℤ} {D : ℤ → Prop}
    (hw : 0 < W) (h3 : W%3 ≠ 0)
    (base : ∀ z, D z → -W ≤ z ∧ z ≤ W ∧ z%2 = 1 ∧ (D (-9*z) ∨ D (18*z-W))) :
    ∀ n : ℕ, ∀ e : ℤ, D e → W+3*e = 5*(a (n+1) : ℤ) →
      W-2*e = 5*(a (n+2) : ℤ) → False := by
  let T (n : ℕ) (x y : ℤ) := x = 5*(a (n+1) : ℤ) ∧ y = 5*(a (n+2) : ℤ)
  let R (x y : ℤ) := ∃ n, T n x y
  have valid : ∀ {x y}, R x y → 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ (x%2 = 1 ∨ y%2 = 1) := by
    rintro x y ⟨n,h⟩
    obtain ⟨rfl,rfl⟩ := h
    exact valid_state n
  have inv : ∀ {x y}, R x y →
      (x%2 = 1 ∧ y = 6*x) ∨
      (y%2 = 1 ∧ y%3 ≠ 0 ∧ R (y-x) x) ∨
      (y%3 ≠ 0 ∧ R (2*y-x) x) ∨ R (3*y-x) x := by
    rintro x y ⟨n,h⟩
    by_cases h0 : y = 6*x
    · have := valid (show R x y from ⟨n,h⟩)
      exact Or.inl ⟨by omega,h0⟩
    obtain ⟨m,_,⟨a1,a2,a3⟩|⟨b1,b2⟩|c⟩ := prev_state n x y h h0
    · exact Or.inr (Or.inl ⟨a1,a2,m,a3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b1,m,b2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m,c⟩))
  have cut := ha R valid inv
  have tight := tighten hw base
  have cube (z) (hz : D z) : -W ≤ 153*z ∧ 17*z ≤ W ∧ z%2 = 1 ∧
      (D (-9*z) ∨ D (18*z-W)) := by
    obtain ⟨_,i,j,k,_⟩ := tight z hz
    exact ⟨i,j,k,(base z hz).2.2.2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e he hx hy
    obtain ⟨wo,el,eu,eo,er⟩ := tight e he
    obtain ⟨b1,b2,_⟩ := cut W e hw wo h3 eo er
    clear er
    have t : T n (W+3*e) (W-2*e) := ⟨hx,hy⟩
    obtain ⟨m,hm,⟨_,_,a1⟩|⟨_,a2⟩|a3⟩ := prev_state n _ _ t (by omega)
    · exact b1 ⟨m,a1⟩
    · exact b2 ⟨m,a2⟩
    rw [show 3*(W-2*e)-(W+3*e) = 2*W-9*e by ring] at a3
    obtain ⟨d,hd,rel⟩ : ∃ d, D d ∧ (d = -9*e ∨ W+d = 18*e) := by
      rcases (base e he).2.2.2 with p|q
      · exact ⟨_,p,Or.inl rfl⟩
      · exact ⟨_,q,Or.inr (by ring)⟩
    obtain ⟨_,dl,du,odd,dr⟩ := tight d hd
    obtain ⟨_,_,f2,f3,fp,fq⟩ := cut W d hw wo h3 odd dr
    clear dr
    have first (j : ℕ) (hj : j < n) (p : T j (W-2*d) (2*W+d)) : False := by
      obtain ⟨k,hk,⟨_,_,v1⟩|⟨_,v2⟩|v3⟩ := prev_state j _ _ p (by omega)
      · rw [show 2*W+d-(W-2*d) = W+3*d by ring] at v1
        exact ih k (lt_trans hk hj) d hd v1.1 v1.2
      · exact f2 ⟨k,v2⟩
      · exact f3 ⟨k,v3⟩
    rcases rel with hp|hq
    · rw [show 2*W-9*e = 2*W+d by rw [hp]; ring] at a3
      obtain ⟨p1,p2⟩ := fp (W+3*e) (by rw [hp]; ring)
      obtain ⟨j,hj,⟨_,_,v1⟩|⟨_,v2⟩|v3⟩ := prev_state m _ _ a3 (by omega)
      · exact p1 ⟨j,v1⟩
      · exact p2 ⟨j,v2⟩
      · rw [show 3*(W+3*e)-(2*W+d) = W-2*d by rw [hp]; ring] at v3
        exact first j (lt_trans hj hm) v3
    · obtain ⟨q1,q2,q3⟩ := fq e hq eo
      obtain ⟨j,hj,⟨par,_,_⟩|⟨_,v2⟩|v3⟩ := prev_state m _ _ a3 (by omega)
      · omega
      · exact q2 ⟨j,v2⟩
      · rw [show 3*(W+3*e)-(2*W-9*e) = 2*W+d by linear_combination -hq] at v3
        obtain ⟨k,hk,⟨_,_,r1⟩|⟨_,r2⟩|r3⟩ := prev_state j _ _ v3 (by omega)
        · exact q1 ⟨k,r1⟩
        · rw [show 2*(2*W-9*e)-(2*W+d) = W-2*d by linear_combination hq] at r2
          exact first k (lt_trans hk (lt_trans hj hm)) r2
        · obtain ⟨l,u⟩ := q3 ⟨k,r3⟩
          obtain ⟨j1,j2⟩ := r3
          exact hc k W d D hw wo h3 odd l u ⟨e,hq,eo,he⟩ hd cube (by omega) j2.symm

private theorem duplicate (B : ℕ) (f : ℕ → ℕ) (hf : ∀ i ≤ B+1, f i ≤ B) :
    ∃ i j : ℕ, i < j ∧ j ≤ B+1 ∧ f i = f j := by
  by_contra miss
  have maps : Set.MapsTo f (Finset.range (B+2) : Set ℕ) (Finset.range (B+1) : Set ℕ) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
    exact Nat.lt_succ_of_le (hf i (by omega))
  have one : Set.InjOn f (Finset.range (B+2) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with u|u|u
    · exact (miss ⟨i,j,u,by omega,he⟩).elim
    · exact u
    · exact (miss ⟨j,i,u,by omega,he.symm⟩).elim
  have le := Finset.card_le_card_of_injOn f maps one
  simp at le

end

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a069198_R1_H1_R1.H2 := by
  intro ha hb hc
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let weight (q : ℕ × ℕ) : ℕ := 2 * q.1 + 3 * q.2
  let sub (q : ℕ × ℕ) : ℤ := (q.1 : ℤ) - q.2
  let state (n : ℕ) := (a (n+1), a (n+2))
  intro n
  let s (i : ℕ) := (G^[i]) (state n)
  let W := weight (state n)
  change ∃ j : ℕ, j ≤ W / 2 + 1 ∧ weight (s j) ≠ W
  by_contra! same
  have recur (j : ℕ) : s (j+1) = G (s j) := by
    simp only [s, Function.iterate_succ_apply']
  have onseq (j : ℕ) : ∃ t : ℕ, s j = state t := by
    induction j with
    | zero => exact ⟨n,rfl⟩
    | succ j ih =>
      obtain ⟨t,ht⟩ := ih
      rw [recur, ht]
      unfold G
      split
      · exact ⟨t+3,rfl⟩
      · exact ⟨t+4,rfl⟩
  have small (i : ℕ) (hi : i ≤ W/2+1) : (s i).1 ≤ W/2 := by
    have := same i hi
    unfold weight at this
    omega
  obtain ⟨i,j,lt,le,hx⟩ := duplicate (W/2) (fun k => (s k).1) small
  have eq : s i = s j := by
    apply Prod.ext hx
    have hi := same i (by omega)
    have hj := same j le
    unfold weight at hi hj
    omega
  have go (k : ℕ) (a1 : i ≤ k) (a2 : k < j) : weight (G (s k)) = W := by
    rw [← recur]; exact same _ (by omega)
  have law (k : ℕ) (a1 : i ≤ k) (a2 : k < j) :
      0 < (W : ℤ) ∧ (W : ℤ)%3 ≠ 0 ∧ sub (s k)%2 = 1 ∧
        -(W : ℤ) ≤ sub (s k) ∧ sub (s k) ≤ (W : ℤ) ∧
        (sub (s k) = -9*sub (s (k+1)) ∨
          ((W : ℤ)%2 = 1 ∧ (W : ℤ)+sub (s k) = 18*sub (s (k+1)))) := by
    have hg : weight (G (G (s k))) = W := by
      rw [← recur]
      by_cases last : k+1 = j
      · rw [last,← eq]
        exact go i le_rfl lt
      exact go (k+1) (by omega) (by omega)
    have hw := same k (by omega)
    have h1 := (go k a1 a2).trans hw.symm
    have h2 := hg.trans hw.symm
    obtain ⟨t,ht⟩ := onseq k
    rw [recur,← hw,ht]
    rw [ht] at h1 h2
    exact hb t h1 h2
  let D (z : ℤ) := ∃ k : ℕ, i ≤ k ∧ k < j ∧ sub (s k) = z
  have base : ∀ z, D z → -(W : ℤ) ≤ z ∧ z ≤ (W : ℤ) ∧ z%2 = 1 ∧
      (D (-9*z) ∨ D (18*z-(W : ℤ))) := by
    rintro z ⟨k,l,u,rfl⟩
    obtain ⟨_,_,p,r,t,_⟩ := law k l u
    refine ⟨r,t,p,?_⟩
    obtain ⟨b,bl,bu,hb'⟩ : ∃ b : ℕ, i ≤ b ∧ b < j ∧ s (b+1) = s k := by
      by_cases first : k = i
      · exact ⟨j-1,by omega,by omega,by rw [show j-1+1 = j by omega,first,eq]⟩
      exact ⟨k-1,by omega,by omega,by rw [show k-1+1 = k by omega]⟩
    have rel := (law b bl bu).2.2.2.2.2
    rw [hb'] at rel
    rcases rel with h|h
    · exact Or.inl ⟨b,bl,bu,h⟩
    · exact Or.inr ⟨b,bl,bu,by omega⟩
  obtain ⟨hw,h3,_⟩ := law i le_rfl lt
  obtain ⟨t,ht⟩ := onseq i
  have mem : D (sub (s i)) := ⟨i,le_rfl,lt,rfl⟩
  apply descent ha hc hw h3 base t _ mem
  all_goals
    have wi := same i (by omega)
    rw [ht] at wi ⊢
    dsimp only [weight,sub,state] at wi ⊢
    omega

end OMA.R_oeis_a069198_R1_H1_R1_H2_R1
