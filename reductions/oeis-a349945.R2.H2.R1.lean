import OMAReductions.R_oeis_a349945_R2

-- Reduction oeis-a349945.R2.H2.R1 of the even case of Sun's first conjecture
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A349945
-- Source: reductions/oeis-a349945.R2.H1.R1.lean (finite_reps, two and integral norm helpers)
-- Credit: @Deldor14 and the authors of the odd-case reduction
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (geometric masks)

/- Track sums with one and with two distinct witnesses by bit operations.
This proves the full multiplicity assertion through 200000, for both parities.
Beyond that, a rotation with denominator three supplies a second tuple
whenever the positive binary norm is divisible by nine. -/

namespace OMA.R_oeis_a349945_R2_H2_R1
open OMA.S_oeis_a349945
open OMA.R_oeis_a349945_R2 (cleared scaleCount countZero countEight)

theorem finite_reps (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j < 5*n+1}
  have fin : B.Finite := Set.finite_lt_nat _
  apply (fin.prod (fin.prod (fin.prod fin))).subset
  rintro ⟨x,b,c,d⟩ rep
  have eq := (cleared n x b c d).mp rep
  change x < 5*n+1 ∧ b < 5*n+1 ∧ c < 5*n+1 ∧ d < 5*n+1
  have hx := Nat.le_self_pow (by decide : (4:ℕ)≠0) x
  have hb := Nat.le_self_pow (by decide : (2:ℕ)≠0) b
  have hc := Nat.le_self_pow (by decide : (4:ℕ)≠0) c
  have hd := Nat.le_self_pow (by decide : (2:ℕ)≠0) d
  omega

private theorem two {n : ℕ} {u v : ℕ×ℕ×ℕ×ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2)
    (diff : u ≠ v) : 2 ≤ a n := (Set.one_lt_ncard (finite_reps n)).mpr ⟨u,hu,v,hv,diff⟩

private theorem integral_norm {u v : ℤ} {b d : ℕ}
    (h : 5*u^2+v^2 = 5*(b:ℤ)^2+(d:ℤ)^2) :
    5*u.natAbs^2+v.natAbs^2 = 5*b^2+d^2 := by
  exact_mod_cast (show 5*(u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2=5*(b:ℤ)^2+(d:ℤ)^2 by
    simpa only [Int.natCast_natAbs,sq_abs] using h)

private theorem rotated {n x b c d : ℕ} (rep : P n x b c d) (u v : ℤ)
    (hn : 5*u^2+v^2=5*(b:ℤ)^2+(d:ℤ)^2) (diff : b ≠ u.natAbs ∨ d ≠ v.natAbs) : 2 ≤ a n := by
  have norm := integral_norm hn
  have equivalent := (cleared n x b c d).mp rep
  have rep2 := (cleared n x u.natAbs c v.natAbs).mpr (by omega)
  apply two (u:=(x,b,c,d)) (v:=(x,u.natAbs,c,v.natAbs)) rep rep2
  simp only [ne_eq,Prod.mk.injEq,true_and] at *
  tauto

private theorem stripe {d k i : ℕ} (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  let w := 2^d - 1
  let F := fun j : ℕ => (2^(d*j)-1)/w
  have ht : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have hw : 0 < w := by dsimp [w]; omega
  have ht' : 2^d = w+1 := by dsimp [w]; omega
  have step (j : ℕ) (ih : 2^(d*j) = w*F j + 1) : F (j+1) = 2^d * F j + 1 := by
    apply Nat.div_eq_of_eq_mul_right hw
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_succ, pow_add, ih, ht']
    ring
  have eq (j : ℕ) : 2^(d*j) = w * F j + 1 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [step j ih, Nat.mul_succ, pow_add, ih, ht']
      ring
  change (F k).testBit (d*i) = true
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.mul_zero, Nat.testBit_two_pow_mul_add _ ht, if_pos hd]
      decide
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ,
        if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

/-- The first mask remembers attainable values, the second remembers those
attained twice. Distinct choices of the new coordinate are disjoint as
tuples even where their values coincide. -/
private theorem extend {α : Type} (g : α → ℕ) (m : ℕ × ℕ)
    (one : ∀ n, m.1.testBit n = true → ∃ u, g u = n)
    (twoWays : ∀ n, m.2.testBit n = true → ∃ u v, g u = n ∧ g v = n ∧ u ≠ v)
    (f : ℕ → ℕ) (L : List ℕ) (nd : L.Nodup) :
    let out := L.foldr (fun j (r : ℕ × ℕ) =>
      let s := m.1 <<< f j
      (s ||| r.1, (m.2 <<< f j) ||| (s &&& r.1) ||| r.2)) (0,0)
    let R := fun (n : ℕ) (t : ℕ × α) => t.1 ∈ L ∧ f t.1 + g t.2 = n
    (∀ n, out.1.testBit n = true → ∃ u, R n u) ∧
    (∀ n, out.2.testBit n = true → ∃ u v, R n u ∧ R n v ∧ u ≠ v) := by
  induction L with
  | nil => simp
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    let r := js.foldr (fun i (z : ℕ × ℕ) =>
      let s := m.1 <<< f i
      (s ||| z.1, (m.2 <<< f i) ||| (s &&& z.1) ||| z.2)) (0,0)
    intro out R
    have lift (n : ℕ) (t : ℕ × α) (h : t.1 ∈ js ∧ f t.1 + g t.2 = n) : R n t :=
      ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    have put (n : ℕ) (u : α) (le : f j ≤ n) (e : g u = n-f j) : R n (j,u) :=
      ⟨List.mem_cons_self, show f j + g u = n by omega⟩
    constructor
    · intro n h
      change ((m.1 <<< f j) ||| r.1).testBit n = true at h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with ⟨le,b⟩ | b
      · obtain ⟨u,hu⟩ := one _ b
        exact ⟨(j,u), put n u le hu⟩
      · obtain ⟨u,hu⟩ := ih.1 _ b
        exact ⟨u,lift n u hu⟩
    · intro n h
      change ((m.2 <<< f j) ||| ((m.1 <<< f j) &&& r.1) ||| r.2).testBit n = true at h
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (⟨le,b⟩ | ⟨⟨le,b⟩,c⟩) | b
      · obtain ⟨u,v,hu,hv,ne⟩ := twoWays _ b
        exact ⟨(j,u),(j,v),put n u le hu,put n v le hv,fun e => ne (congrArg Prod.snd e)⟩
      · obtain ⟨u,hu⟩ := one _ b
        obtain ⟨v,hv⟩ := ih.1 _ c
        refine ⟨(j,u),v,put n u le hu,lift n v hv,?_⟩
        intro e
        have eq : j = v.1 := congrArg Prod.fst e
        exact fresh (eq.symm ▸ hv.1)
      · obtain ⟨u,v,hu,hv,ne⟩ := ih.2 _ b
        exact ⟨u,v,lift n u hu,lift n v hv,ne⟩

private theorem push_mask {α : Type} (g : α → ℕ) (m : ℕ × ℕ)
    (ok : (∀ n, m.1.testBit n = true → ∃ u, g u = n) ∧
      (∀ n, m.2.testBit n = true → ∃ u v, g u = n ∧ g v = n ∧ u ≠ v))
    (f : ℕ → ℕ) (b : ℕ) :
    let out := (List.range b).foldr (fun j (r : ℕ × ℕ) =>
      let s := m.1 <<< f j
      (s ||| r.1, (m.2 <<< f j) ||| (s &&& r.1) ||| r.2)) (0,0)
    let F := fun t : ℕ × α => f t.1 + g t.2
    (∀ n, out.1.testBit n = true → ∃ u, F u = n) ∧
    (∀ n, out.2.testBit n = true → ∃ u v, F u = n ∧ F v = n ∧ u ≠ v) := by
  have h := extend g m ok.1 ok.2 f (List.range b) List.nodup_range
  intro out F
  constructor
  · intro n hit
    obtain ⟨u,_,hu⟩ := h.1 n hit
    exact ⟨u,hu⟩
  · intro n hit
    obtain ⟨u,v,hu,hv,ne⟩ := h.2 n hit
    exact ⟨u,v,hu.2,hv.2,ne⟩


private theorem exceptions {b c d e i : ℕ}
    (h : (2^0 ||| 2^b ||| 2^c ||| 2^d ||| 2^e : ℕ).testBit i = true) :
    0 = i ∨ b = i ∨ c = i ∨ d = i ∨ e = i := by
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
  tauto

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem at_least_two (n : ℕ) (hn : n ≤ 200000)
    (h : ¬(n = 0 ∨ n = 8 ∨ n = 128 ∨ n = 2048 ∨ n = 32768)) : 2 ≤ a n := by
  let start : ℕ × ℕ := ((List.range 1001).foldr (fun w acc => (2^(w^2)) ||| acc) 0, 0)
  let push := fun (m : ℕ × ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    (List.range b).foldr (fun j (r : ℕ × ℕ) =>
      let s := m.1 <<< f j
      (s ||| r.1, (m.2 <<< f j) ||| (s &&& r.1) ||| r.2)) (0,0)
  let ys := push start (fun y => 5*y^2) 448
  let zs := push ys (fun z => z^4) 32
  let xs := push zs (fun x => 5*x^4) 22
  let want : ℕ := (2^(5*200001)-1)/(2^5-1)
  let exc := (2^0 ||| 2^40 ||| 2^640 ||| 2^10240 ||| 2^163840 : ℕ)
  have cert : want &&& (xs.2 ||| exc) = want := by decide +kernel
  have ok : (∀ k, start.1.testBit k = true → ∃ w : ℕ, w^2 = k) ∧
      (∀ k, start.2.testBit k = true → ∃ u v : ℕ, u^2 = k ∧ v^2 = k ∧ u ≠ v) := by
    constructor
    · intro k hit
      obtain ⟨w,_,bit⟩ := (bit_union (List.range 1001) (fun w => 2^(w^2)) k).mp hit
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact ⟨w,bit⟩
    · intro k h
      change (0 : ℕ).testBit k = true at h
      simp at h
  have a₁ := push_mask (fun w => w^2) start ok (fun y => 5*y^2) 448
  have a₂ := push_mask (fun t : ℕ × ℕ => 5*t.1^2+t.2^2) ys a₁ (fun z => z^4) 32
  have a₃ := push_mask (fun t : ℕ × ℕ × ℕ => t.1^4+(5*t.2.1^2+t.2.2^2))
    zs a₂ (fun x => 5*x^4) 22
  have hgoal : want.testBit (5*n) = true :=
    stripe (d:=5) (k:=200001) (i:=n) (by decide) (by omega)
  have hit := congrArg (fun v : ℕ => v.testBit (5*n)) cert
  change (want &&& (xs.2 ||| exc)).testBit (5*n) = want.testBit (5*n) at hit
  rw [Nat.testBit_and,hgoal,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at hit
  have no : ¬ exc.testBit (5*n) = true := by
    intro bad
    have clash := exceptions (i:=5*n) (b:=40) (c:=640) (d:=10240) (e:=163840) bad
    omega
  obtain ⟨⟨x,z,y,w⟩,⟨X,Z,Y,W⟩,h,g,diff⟩ := a₃.2 (5*n) (hit.resolve_right no)
  change 5*x^4+(z^4+(5*y^2+w^2)) = 5*n at h
  change 5*X^4+(Z^4+(5*Y^2+W^2)) = 5*n at g
  apply two (u:=(x,y,z,w)) (v:=(X,Y,Z,W))
  · exact (cleared n x y z w).mpr (by omega)
  · exact (cleared n X Y Z W).mpr (by omega)
  · simp only [ne_eq, Prod.mk.injEq] at diff ⊢
    exact fun e => diff ⟨e.1, e.2.2.1, e.2.1, e.2.2.2⟩

/-- The listed exceptional inputs really are singletons. -/
theorem unique_small (n : ℕ)
    (h : n = 0 ∨ n = 8 ∨ n = 128 ∨ n = 2048 ∨ n = 32768) : a n = 1 := by
  have e₁ : a 128 = 1 := (scaleCount 8).trans countEight
  have e₂ : a 2048 = 1 := (scaleCount 128).trans e₁
  have e₃ : a 32768 = 1 := (scaleCount 2048).trans e₂
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact countZero
  · exact countEight
  · exact e₁
  · exact e₂
  · exact e₃

/-- The two rotations with numerator 2 ± √(-5) and denominator 3
preserve the norm. A single factor of 3 suffices off the two slopes.
When both signs work, one of them changes the absolute coordinates
unless both input coordinates vanish. -/
theorem companion {n x y z w : ℕ} (rep : P n x y z w)
    (div : 3 ∣ 5*y^2+w^2) (nz : y ≠ 0 ∨ w ≠ 0)
    (off : (w = y ∨ w = 5*y) → 3 ∣ y) : 2 ≤ a n := by
  have pair : (3:ℤ) ∣ (2*(y:ℤ)+w)*(2*(y:ℤ)-w) := by
    obtain ⟨t,ht⟩ := div
    have e : 5*(y:ℤ)^2+(w:ℤ)^2=3*(t:ℤ) := by exact_mod_cast ht
    refine ⟨3*(y:ℤ)^2-t, ?_⟩
    linear_combination -e
  have split := Int.prime_three.dvd_or_dvd pair
  by_cases plus : (3:ℤ) ∣ 2*(y:ℤ)+w ∧ w ≠ y
  · obtain ⟨⟨u,hu⟩,ne⟩ := plus
    have dvd : (3:ℤ) ∣ 2*(w:ℤ)-5*y := by omega
    obtain ⟨v,hv⟩ := dvd
    have eq : 9*(5*u^2+v^2) = 9*(5*(y:ℤ)^2+(w:ℤ)^2) := by
      calc
        _ = 5*(3*u)^2+(3*v)^2 := by ring
        _ = _ := by rw [← hu,← hv]; ring
    exact rotated rep u v (by omega) (Or.inl (by omega))
  · have dvd : (3:ℤ) ∣ 2*(y:ℤ)-w := by
      by_cases h : w = y
      · have := off (Or.inl h)
        omega
      · exact split.resolve_left (fun d => plus ⟨d,h⟩)
    have ne : w ≠ 5*y := by
      intro h
      have := off (Or.inr h)
      omega
    obtain ⟨u,hu⟩ := dvd
    have dvd' : (3:ℤ) ∣ 2*(w:ℤ)+5*y := by omega
    obtain ⟨v,hv⟩ := dvd'
    have eq : 9*(5*u^2+v^2) = 9*(5*(y:ℤ)^2+(w:ℤ)^2) := by
      calc
        _ = 5*(3*u)^2+(3*v)^2 := by ring
        _ = _ := by rw [← hu,← hv]; ring
    exact rotated rep u v (by omega) (Or.inl (by omega))

theorem nine {n x y z w : ℕ} (rep : P n x y z w)
    (div : 9 ∣ 5*y^2+w^2) (nz : y ≠ 0 ∨ w ≠ 0) : 2 ≤ a n := by
  apply companion rep (dvd_trans (by decide : 3 ∣ 9) div) nz
  intro line
  have dy : 3 ∣ y^2 := by
    rcases line with h|h <;> rw [h] at div <;> ring_nf at div <;> omega
  exact Nat.prime_three.dvd_of_dvd_pow dy

/-- Existence alone beyond the verified interval. -/
def H1 : Prop := ∀ n : ℕ, 200000 < n → Even n → ¬ 16 ∣ n →
  ∃ x y z w : ℕ, P n x y z w

/-- Multiplicity only when the two rotations cannot help. -/
def H2 : Prop := ∀ n x y z w : ℕ, 200000 < n → Even n → ¬ 16 ∣ n →
  P n x y z w →
  (¬ 3 ∣ 5*y^2+w^2 ∨ (y = 0 ∧ w = 0) ∨ ((w = y ∨ w = 5*y) ∧ ¬ 3 ∣ y)) →
  ∃ X Y Z W : ℕ, P n X Y Z W ∧ (X,Y,Z,W) ≠ (x,y,z,w)

theorem necessary (h : OMA.R_oeis_a349945_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro n big even nd
    obtain ⟨⟨x,y,z,w⟩,rep,_⟩ := (Set.one_lt_ncard (finite_reps n)).mp (h n even nd (by omega))
    exact ⟨x,y,z,w,rep⟩
  · intro n x y z w big even nd _ _
    obtain ⟨⟨i,j,k,l⟩,hi,⟨I,J,K,L⟩,hI,ne⟩ :=
      (Set.one_lt_ncard (finite_reps n)).mp (h n even nd (by omega))
    by_cases e : (i,j,k,l) = (x,y,z,w)
    · exact ⟨I,J,K,L,hI,fun d => ne (e.trans d.symm)⟩
    · exact ⟨i,j,k,l,hi,e⟩

theorem main : H1 → H2 → OMA.R_oeis_a349945_R2.H2 := by
  intro exists_rep exceptional n even nd ne
  by_cases small : n ≤ 200000
  · exact at_least_two n small (by omega)
  have big : 200000 < n := by omega
  obtain ⟨x,y,z,w,rep⟩ := exists_rep n big even nd
  by_cases bad : ¬ 3 ∣ 5*y^2+w^2 ∨ (y = 0 ∧ w = 0) ∨ ((w = y ∨ w = 5*y) ∧ ¬ 3 ∣ y)
  · obtain ⟨X,Y,Z,W,h,d⟩ := exceptional n x y z w big even nd rep bad
    exact two (u:=(X,Y,Z,W)) (v:=(x,y,z,w)) h rep d
  · exact companion rep (by tauto) (by tauto) (by tauto)

end OMA.R_oeis_a349945_R2_H2_R1
