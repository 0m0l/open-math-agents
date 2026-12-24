import OMAStatements.S_oeis_a349992

-- Reduction oeis-a349992.R1 of Sun's Conjecture 1
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A349992
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352365 (multiplicity masks)
-- Source: reductions/oeis-a349945.R2.H1.R1.lean (finite_reps, two and integral norm helpers)
-- Credit: @Deldor14 and the authors of the odd-case reduction
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (geometric masks)

/- For fixed x,w the residual is z² + 3y². An even residual always gives
a companion. For odd residuals the exact criterion for a companion is
a product of two norms, each with BOTH coordinates positive.
Thus only the odd indecomposable residuals require changing x or w. -/

namespace OMA.R_oeis_a349992_R1
open OMA.S_oeis_a349992

theorem cleared (n x y z w : ℕ) :
    P n x y z w ↔ w ≤ 1 ∧ 3*x^4+3*y^2+z^2+2*4^w = 3*n := by
  unfold P
  omega

theorem finite_reps (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j < 3*n+2}
  have fin : B.Finite := Set.finite_lt_nat _
  apply (fin.prod (fin.prod (fin.prod fin))).subset
  rintro ⟨x,y,z,w⟩ rep
  obtain ⟨hw,eq⟩ := (cleared n x y z w).mp rep
  change x < 3*n+2 ∧ y < 3*n+2 ∧ z < 3*n+2 ∧ w < 3*n+2
  have hx := Nat.le_self_pow (by decide : (4:ℕ)≠0) x
  have hy := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have hz := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  omega

private theorem two {n : ℕ} {u v : ℕ×ℕ×ℕ×ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2)
    (diff : u ≠ v) : 2 ≤ a n := (Set.one_lt_ncard (finite_reps n)).mpr ⟨u,hu,v,hv,diff⟩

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

private theorem decode {n x y z w : ℕ} (hn : n ≤ 1000000) (hw : w < 2)
    (h : 2*w+(x^4+(y^2+(if 3 ∣ z^2+2 then (z^2+2)/3 else 1000001))) = n) :
    P n x y z w := by
  rw [cleared]
  split at h
  · interval_cases w <;> norm_num at * <;> omega
  · omega

private theorem listed (n : ℕ) (pos : 0 < n)
    (mem : n ∈ ([0,1,30,64,80,302,350,472,480,847,3497,13582,25630,38064] : List ℕ)) :
    n ∈ ({1,30,64,80,302,350,472,480,847,3497,13582,25630,38064} : Finset ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,
    Finset.mem_singleton] at mem ⊢
  exact mem.resolve_left (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem checked (n : ℕ) (pos : 0 < n) (hn : n ≤ 1000000) :
    0 < a n ∧ (a n = 1 →
      n ∈ ({1,30,64,80,302,350,472,480,847,3497,13582,25630,38064} : Finset ℕ)) := by
  let base := fun z : ℕ => if 3 ∣ z^2+2 then (z^2+2)/3 else 1000001
  let start : ℕ × ℕ := ((List.range 1733).foldr (fun z acc => (2^(base z)) ||| acc) 0, 0)
  let push := fun (m : ℕ × ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    (List.range b).foldr (fun j (r : ℕ × ℕ) =>
      let s := m.1 <<< f j
      (s ||| r.1, (m.2 <<< f j) ||| (s &&& r.1) ||| r.2)) (0,0)
  let ys := push start (fun y => y^2) 1001
  let xs := push ys (fun x => x^4) 32
  let out := push xs (fun w => 2*w) 2
  let E : List ℕ := [0,1,30,64,80,302,350,472,480,847,3497,13582,25630,38064]
  let exc := E.foldr (fun i acc => (2^i) ||| acc) 0
  let want : ℕ := (2^(1*1000001)-1)/(2^1-1)
  have cert : want &&& (out.1 ||| 1) &&& (out.2 ||| exc) = want := by decide +kernel
  have ok : (∀ k, start.1.testBit k = true → ∃ z : ℕ, base z = k) ∧
      (∀ k, start.2.testBit k = true → ∃ u v : ℕ, base u = k ∧ base v = k ∧ u ≠ v) := by
    constructor
    · intro k hit
      obtain ⟨z,_,bit⟩ := (bit_union (List.range 1733) (fun z => 2^(base z)) k).mp hit
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact ⟨z,bit⟩
    · intro k h
      change (0 : ℕ).testBit k = true at h
      simp at h
  have a₁ := push_mask base start ok (fun y => y^2) 1001
  have a₂ := push_mask (fun t : ℕ × ℕ => t.1^2+base t.2) ys a₁ (fun x => x^4) 32
  have a₃ := extend (fun t : ℕ × ℕ × ℕ => t.1^4+(t.2.1^2+base t.2.2))
    xs a₂.1 a₂.2 (fun w => 2*w) (List.range 2) List.nodup_range
  have hgoal : want.testBit n = true := by
    rw [← one_mul n]
    exact stripe (d:=1) (k:=1000001) (i:=n) (by decide) (by omega)
  have hit := congrArg (fun v : ℕ => v.testBit n) cert
  change (want &&& (out.1 ||| 1) &&& (out.2 ||| exc)).testBit n = want.testBit n at hit
  simp only [Nat.testBit_and,Nat.testBit_or,hgoal,Bool.true_and,Bool.and_eq_true,
    Bool.or_eq_true] at hit
  have notzero : ¬ (1:ℕ).testBit n = true := by
    change ¬ (2^0:ℕ).testBit n = true
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  constructor
  · obtain ⟨⟨w,x,y,z⟩,hw,h⟩ := a₃.1 n (hit.1.resolve_right notzero)
    exact (Set.ncard_pos (finite_reps n)).mpr
      ⟨(x,y,z,w),decode hn (List.mem_range.mp hw) h⟩
  · intro unique
    rcases hit.2 with many|exception
    · obtain ⟨⟨w,x,y,z⟩,⟨W,X,Y,Z⟩,⟨hw,h⟩,⟨hW,g⟩,diff⟩ := a₃.2 n many
      have lo : 2 ≤ a n := by
        apply two (u:=(x,y,z,w)) (v:=(X,Y,Z,W))
        · exact decode hn (List.mem_range.mp hw) h
        · exact decode hn (List.mem_range.mp hW) g
        · simp only [ne_eq,Prod.mk.injEq] at diff ⊢
          exact fun e => diff ⟨e.2.2.2,e.1,e.2.1,e.2.2.1⟩
      omega
    · obtain ⟨i,hi,bit⟩ := (bit_union E (fun i => 2^i) n).mp exception
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
      exact listed n pos (bit ▸ hi)

-- A companion from an integral identity in the plane, forgetting the signs.
private theorem from_norm {n x w N : ℕ} (hw : w ≤ 1)
    (eq : 3*x^4+N+2*4^w = 3*n) (u v : ℤ) (h : 3*u^2+v^2 = (N:ℤ)) :
    P n x u.natAbs v.natAbs w := by
  have e : 3*u.natAbs^2+v.natAbs^2 = N := by
    exact_mod_cast (show 3*(u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2=(N:ℤ) by
      simpa only [Int.natCast_natAbs,sq_abs] using h)
  exact (cleared _ _ _ _ _).mpr ⟨hw,by omega⟩

theorem even_companion {n x y z w : ℕ} (rep : P n x y z w)
    (par : y%2 = z%2) : 2 ≤ a n := by
  obtain ⟨hw,eq⟩ := (cleared _ _ _ _ _).mp rep
  have nz : ¬ 3 ∣ z := by
    intro h
    have h' := dvd_pow h (by decide : (2:ℕ) ≠ 0)
    interval_cases w <;> norm_num at eq <;> omega
  obtain ⟨u,hu⟩ : (2:ℤ) ∣ (y:ℤ)-z := by omega
  obtain ⟨v,hv⟩ : (2:ℤ) ∣ 3*(y:ℤ)+z := by omega
  have norm : 4*(3*u^2+v^2) = 4*(3*(y:ℤ)^2+(z:ℤ)^2) := by
    calc
      _ = 3*(2*u)^2+(2*v)^2 := by ring
      _ = _ := by rw [← hu,← hv]; ring
  have other := from_norm (x:=x) (n:=n) (N:=3*y^2+z^2) hw (by omega) u v
    (by push_cast; omega)
  apply two (u:=(x,y,z,w)) (v:=(x,u.natAbs,v.natAbs,w)) rep other
  intro same
  have e : y = u.natAbs := congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.1) same
  omega

theorem composition {n x w a b c d : ℕ} (hw : w ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : 3*x^4+(a^2+3*b^2)*(c^2+3*d^2)+2*4^w = 3*n) : 2 ≤ OMA.S_oeis_a349992.a n := by
  let A := (a:ℤ)*d
  let B := (b:ℤ)*c
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have left := from_norm hw eq (A+B) ((a:ℤ)*c-3*b*d) (by unfold A B; push_cast; ring)
  have right := from_norm hw eq (A-B) ((a:ℤ)*c+3*b*d) (by unfold A B; push_cast; ring)
  apply two (u:=(x,(A+B).natAbs,_,w)) (v:=(x,(A-B).natAbs,_,w)) left right
  intro same
  have e : (A+B).natAbs = (A-B).natAbs :=
    congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.1) same
  omega

-- Split the rectangle ab = kd. This also deals with square factors.
private theorem rectangle {a b k d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (e : a*b = k*d) :
    ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
      3*(a^2+b^2)+(3*k)^2+d^2 = (r^2+3*s^2)*(u^2+3*v^2) := by
  obtain ⟨s,v,⟨u,eu⟩,⟨r,er⟩,ek⟩ := dvd_mul.mp (show k ∣ a*b from ⟨d,e⟩)
  have ed : d = u*r := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [← e,eu,er,ek]
    ring
  have hs : 0 < s := by by_contra! h; simp [show s = 0 by omega] at eu; omega
  have hu : 0 < u := by by_contra! h; simp [show u = 0 by omega] at eu; omega
  have hv : 0 < v := by by_contra! h; simp [show v = 0 by omega] at er; omega
  have hr : 0 < r := by by_contra! h; simp [show r = 0 by omega] at er; omega
  refine ⟨r,s,u,v,hr,hs,hu,hv,?_⟩
  rw [eu,er,ek,ed]
  ring

private theorem square_four (x : ℕ) : x^2%4 = x%2 := by
  have e : x = x%2 + 2*(x/2) := by omega
  have h : (x%2)^2 = x%2 := by
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  conv_lhs => rw [e,add_sq,h]
  ring_nf
  omega

private theorem matched {y z Y Z : ℕ} (eq : 3*y^2+z^2 = 3*Y^2+Z^2)
    (par : y%2 ≠ z%2) : y%2 = Y%2 ∧ z%2 = Z%2 := by
  have red (a b : ℕ) : (3*a^2+b^2)%4 = (3*(a%2)+b%2)%4 := by
    have sq (u : ℕ) : Nat.ModEq 4 (u^2) (u%2) := by
      change u^2%4 = u%2%4
      rw [square_four,Nat.mod_eq_of_lt (show u%2 < 4 by omega)]
    exact ((sq a).mul_left 3).add (sq b)
  have e := congrArg (fun k : ℕ => k%4) eq
  change (3*y^2+z^2)%4 = (3*Y^2+Z^2)%4 at e
  rw [red,red Y Z] at e
  have tab : ∀ i j k l : Fin 2, i.val ≠ j.val →
      (3*i.val+j.val)%4 = (3*k.val+l.val)%4 → i.val = k.val ∧ j.val = l.val := by decide
  exact tab ⟨y%2,by omega⟩ ⟨z%2,by omega⟩ ⟨Y%2,by omega⟩ ⟨Z%2,by omega⟩ par e

-- The half differences and half sums give 3ab = cd. One of c,d absorbs 3.
private theorem split_norm {y z Y Z : ℕ} (lt : y < Y)
    (eq : 3*y^2+z^2 = 3*Y^2+Z^2) (par : y%2 ≠ z%2) :
    ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
      3*y^2+z^2 = (r^2+3*s^2)*(u^2+3*v^2) := by
  have hz : Z < z := by nlinarith
  have py := matched eq par
  let a := (Y-y)/2
  let b := (Y+y)/2
  let c := (z-Z)/2
  let d := (z+Z)/2
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have ey : y+a = b := by dsimp [a,b]; omega
  have eY : Y = b+a := by dsimp [a,b]; omega
  have ez : z = d+c := by dsimp [c,d]; omega
  have eZ : Z+c = d := by dsimp [c,d]; omega
  have sy : y^2+2*(a*b) = a^2+b^2 := by rw [← ey]; ring
  have sZ : Z^2+2*(c*d) = c^2+d^2 := by rw [← eZ]; ring
  have sY : Y^2 = a^2+b^2+2*(a*b) := by rw [eY]; ring
  have sz : z^2 = c^2+d^2+2*(c*d) := by rw [ez]; ring
  have prod : 3*(a*b) = c*d := by omega
  have split := Nat.prime_three.dvd_mul.mp (show 3 ∣ c*d from ⟨_,prod.symm⟩)
  rcases split with ⟨k,hk⟩|⟨k,hk⟩
  · have e : a*b = k*d := by rw [hk,mul_assoc 3 k d] at prod; omega
    rw [show 3*y^2+z^2 = 3*(a^2+b^2)+c^2+d^2 by omega,hk]
    exact rectangle ha hb (by omega) e
  · have e : a*b = k*c := by rw [mul_comm c d,hk,mul_assoc 3 k c] at prod; omega
    rw [show 3*y^2+z^2 = 3*(a^2+b^2)+d^2+c^2 by omega,hk]
    exact rectangle ha hb (by omega) e

private theorem large_two (h : type_of% @OMA.S_oeis_a349992.main)
    (n : ℕ) (big : 1000000 < n) : 2 ≤ a n := by
  obtain ⟨pos,unique⟩ := h n (by omega)
  by_contra! bad
  have mem := unique (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  omega

private theorem other {n x y z w : ℕ} (many : 2 ≤ a n) :
    ∃ X Y Z W : ℕ, P n X Y Z W ∧ (X,Y,Z,W) ≠ (x,y,z,w) := by
  obtain ⟨⟨i,j,k,l⟩,hi,⟨I,J,K,L⟩,hI,ne⟩ :=
    (Set.one_lt_ncard (finite_reps n)).mp many
  by_cases e : (i,j,k,l) = (x,y,z,w)
  · exact ⟨I,J,K,L,hI,fun d => ne (e.trans d.symm)⟩
  · exact ⟨i,j,k,l,hi,e⟩

/-- The single-witness part of the problem beyond the verified range. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → ∃ x y z w : ℕ, P n x y z w

/-- Change x or w only in the cases where changing y and z cannot work. -/
def H2 : Prop := ∀ n x y z w : ℕ, 1000000 < n → P n x y z w → y%2 ≠ z%2 →
  (¬ ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
    3*y^2+z^2 = (r^2+3*s^2)*(u^2+3*v^2)) →
  ∃ X Y Z W : ℕ, P n X Y Z W ∧ (X,W) ≠ (x,w)

theorem necessary (h : type_of% @OMA.S_oeis_a349992.main) : H1 ∧ H2 := by
  constructor
  · intro n big
    obtain ⟨x,y,z,w,rep,_⟩ := other (x:=0) (y:=0) (z:=0) (w:=0) (large_two h n big)
    exact ⟨x,y,z,w,rep⟩
  · intro n x y z w big rep par indecomp
    obtain ⟨X,Y,Z,W,rep',ne⟩ := other (x:=x) (y:=y) (z:=z) (w:=w) (large_two h n big)
    refine ⟨X,Y,Z,W,rep',?_⟩
    rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have e := ((cleared _ _ _ _ _).mp rep).2
    have f := ((cleared _ _ _ _ _).mp rep').2
    have eq : 3*y^2+z^2 = 3*Y^2+Z^2 := by omega
    rcases lt_trichotomy y Y with lt|same|gt
    · exact indecomp (split_norm lt eq par)
    · have ez : z = Z := by nlinarith
      exact ne (by rw [same,ez])
    · have opposite : Y%2 ≠ Z%2 := by
        have := matched eq par
        omega
      apply indecomp
      rw [eq]
      exact split_norm gt eq.symm opposite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349992.main := by
  intro first change_pair n pos
  by_cases small : n ≤ 1000000
  · exact checked n pos small
  have big : 1000000 < n := by omega
  obtain ⟨x,y,z,w,rep⟩ := first n big
  have lo : 2 ≤ a n := by
    by_cases par : y%2 = z%2
    · exact even_companion rep par
    by_cases factor : ∃ r s u v : ℕ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
        3*y^2+z^2 = (r^2+3*s^2)*(u^2+3*v^2)
    · obtain ⟨r,s,u,v,hr,hs,hu,hv,fac⟩ := factor
      obtain ⟨hw,eq⟩ := (cleared _ _ _ _ _).mp rep
      exact composition (x:=x) hw hr hs hu hv (by rw [← fac]; omega)
    obtain ⟨X,Y,Z,W,rep',ne⟩ := change_pair n x y z w big rep par factor
    apply two (u:=(X,Y,Z,W)) (v:=(x,y,z,w)) rep' rep
    exact fun h => ne (congrArg (fun t : ℕ×ℕ×ℕ×ℕ => (t.1,t.2.2.2)) h)
  exact ⟨by omega,fun one => by omega⟩

end OMA.R_oeis_a349992_R1
