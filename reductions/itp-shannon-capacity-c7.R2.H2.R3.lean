import OMAReductions.R_itp_shannon_capacity_c7_R2

/-!
# Forward matchings in strong powers of odd cycles

Given a code of size s, pick a coordinate and join x to y when that letter
advances by two steps and every other letter stays or moves by one step.
For A a set of starting words, N(A) its forward neighborhood, and a the
independence number one dimension below, the Hall inequality is

    |A| + 2s ≤ |N(A)| + m a.

For three consecutive letters retain A on the first, the full middle and
the complement of N(A) on the third. Project, then sum over the cycle.
This gives a permutation with at most m a − 2s unsuccessful steps.

A shortest code exceeding a proposed bound of base at least m³/(2m²+6)
therefore admits a permutation per coordinate with failure fraction below
6/m². For m ≥ 9, either every pair commutes on more than a third of the
words via genuine steps, or some pair gives different endpoints on more
than a third via genuine steps. Both resulting rate estimates remain open.
The two cases can overlap. The reduction works at unrestricted lengths.
-/
-- Credit: @connoranderson
namespace OMA.R_itp_shannon_capacity_c7_R2_H2_R3

open SimpleGraph Finset OMA.S_itp_shannon_capacity_c7

open scoped Classical

/-- Hall's theorem with a defect budget, completed to a permutation. -/
theorem perm_of_defect {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] (D : ℕ)
    (h : ∀ A : Finset α, A.card ≤ (univ.filter (fun y => ∃ x ∈ A, r x y)).card + D) :
    ∃ p : Equiv.Perm α, (univ.filter fun x => ¬ r x (p x)).card ≤ D := by
  let R (x : α) (y : α ⊕ Fin D) := Sum.elim (r x) (fun _ => True) y
  have hR : ∀ A : Finset α, A.card ≤ (univ.filter (fun y => ∃ x ∈ A, R x y)).card := by
    intro A
    rcases A.eq_empty_or_nonempty with he | ⟨z,hz⟩
    · simp [he]
    have aux (d : Fin D) : ∃ x ∈ A, R x (.inr d) := ⟨z,hz,trivial⟩
    rw [card_filter,Fintype.sum_sum_type]
    have hA := h A
    rw [card_filter] at hA
    simp only [aux,if_true,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    apply hA.trans
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro y _
    exact le_of_eq (if_congr (by simp [R]) rfl rfl)
  obtain ⟨f,hf,rel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hR
  let B := {x : α // ∃ y, f x = Sum.inl y}
  let g (x : B) := x.property.choose
  have hg (x : B) : f x.val = Sum.inl (g x) := x.property.choose_spec
  have ig : Function.Injective g := by
    intro x y e
    exact Subtype.ext (hf ((hg x).trans ((congrArg Sum.inl e).trans (hg y).symm)))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun x : B => x.val) g
    Subtype.val_injective ig
  refine ⟨p,?_⟩
  let T : Finset (α ⊕ Fin D) := univ.image Sum.inr
  have le : T.card ≤ D := by
    exact card_image_le.trans (by simp)
  refine le.trans' (card_le_card_of_injOn f ?_ hf.injOn)
  intro x hx
  have bad := (mem_filter.mp hx).2
  cases e : f x with
  | inr d => exact mem_image.mpr ⟨d,mem_univ _,rfl⟩
  | inl y =>
    let b : B := ⟨x,y,e⟩
    have hr := rel x
    rw [show f x = Sum.inl (g b) from hg b] at hr
    have ep : p x = g b := hp b
    exact (bad (by rw [ep];exact hr)).elim

/-- Delete one coordinate from a subfamily separated on the rest. -/
theorem project {α : Type} {m d : ℕ} (w : α → Fin (d+1) → Fin m)
    (i : Fin (d+1)) (A : Finset α)
    (h : ∀ x ∈ A, ∀ y ∈ A,
      (∀ j, j ≠ i → w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → x = y) :
    A.card ≤ (strongPow (cycleGraph m) d).indepNum := by
  let p (x : α) (j : Fin d) := w x (i.succAbove j)
  have aux (x y : α) (hx : x ∈ A) (hy : y ∈ A)
      (e : ∀ j, p x j = p y j ∨ (cycleGraph m).Adj (p x j) (p y j)) : x = y := by
    apply h x hx y hy
    intro j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact e l
  have hp : Set.InjOn p A := by
    intro x hx y hy e
    exact aux x y hx hy (fun j => Or.inl (congrFun e j))
  have hi : (strongPow (cycleGraph m) d).IsIndepSet (A.image p : Set _) := by
    intro u hu v hv ne adj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ne (congrArg p (aux x y hx hy adj.2))
  exact (card_image_of_injOn hp).symm.le.trans hi.card_le_indepNum

theorem cycle_step {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    (cycleGraph m).Adj a (a+1) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [Nat.add_comm] at hn
  subst m
  rw [cycleGraph_adj]
  exact Or.inr (by abel)

theorem two_steps {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    a ≠ a+1+1 := by
  intro e
  have bad : (0 : Fin m) = 1 + 1 := by
    apply add_left_cancel (a := a)
    rw [add_zero,← add_assoc]
    exact e
  have h : 0 = (1 % m + 1 % m) % m := congrArg Fin.val bad
  rw [Nat.mod_eq_of_lt (show 1 < m by omega)] at h
  rw [Nat.mod_eq_of_lt hm] at h
  omega

/-- In the three consecutive slices, keep the prescribed left part, the entire middle,
and every right point outside the forward neighborhood. The projection is independent. -/
theorem three_slices {α : Type} [Fintype α] {m d : ℕ} [NeZero m] (hm : 3 ≤ m)
    (w : α → Fin (d+1) → Fin m)
    (sep : ∀ x y, (∀ j, w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → x = y)
    (i : Fin (d+1)) (A B : Finset α)
    (avoid : ∀ x ∈ A, ∀ y ∈ B, w y i = w x i + 1 + 1 →
      (∀ j, j ≠ i → w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → False)
    (a : Fin m) :
    (A.filter fun x => w x i = a).card +
      (univ.filter fun x => w x i = a+1).card +
      (B.filter fun x => w x i = a+1+1).card ≤ (strongPow (cycleGraph m) d).indepNum := by
  let L := A.filter fun x => w x i = a
  let M := univ.filter fun x => w x i = a+1
  let R := B.filter fun x => w x i = a+1+1
  have l (x) (hx : x ∈ L) := (mem_filter.mp hx).2
  have mid (x) (hx : x ∈ M) := (mem_filter.mp hx).2
  have r (x) (hx : x ∈ R) := (mem_filter.mp hx).2
  have e := cycle_step hm a
  have f := cycle_step hm (a+1)
  have dis : Disjoint L M := disjoint_left.mpr fun x hx hy =>
    e.ne ((l x hx).symm.trans (mid x hy))
  have dis' : Disjoint (L ∪ M) R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with h|h
    · exact two_steps hm a ((l x h).symm.trans (r x hy))
    · exact f.ne ((mid x h).symm.trans (r x hy))
  change L.card + M.card + R.card ≤ _
  rw [← card_union_of_disjoint dis,← card_union_of_disjoint dis']
  apply project w i
  intro x hx y hy h
  have lift (u v : α) (h' : ∀ j, j ≠ i → w u j = w v j ∨ (cycleGraph m).Adj (w u j) (w v j))
      (p : w u i = w v i ∨ (cycleGraph m).Adj (w u i) (w v i)) : u = v :=
    sep u v fun j => if hj : j = i then hj.symm ▸ p else h' j hj
  rw [mem_union,mem_union] at hx hy
  rcases hx with (hx|hx)|hx <;> rcases hy with (hy|hy)|hy
  · exact lift x y h (.inl ((l x hx).trans (l y hy).symm))
  · exact lift x y h (.inr (by rw [l x hx,mid y hy];exact e))
  · exact (avoid x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (by rw [r y hy,l x hx]) h).elim
  · exact lift x y h (.inr (by rw [mid x hx,l y hy];exact e.symm))
  · exact lift x y h (.inl ((mid x hx).trans (mid y hy).symm))
  · exact lift x y h (.inr (by rw [mid x hx,r y hy];exact f))
  · exact (avoid y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 (by rw [r x hx,l y hy])
      (fun j hj => (h j hj).imp Eq.symm (fun a => a.symm))).elim
  · exact lift x y h (.inr (by rw [r x hx,mid y hy];exact f.symm))
  · exact lift x y h (.inl ((r x hx).trans (r y hy).symm))

/-- Summing the three-slice bounds gives one Hall inequality on the whole code. -/
theorem slice_sum {α : Type} [Fintype α] {m d : ℕ} [NeZero m] (hm : 3 ≤ m)
    (w : α → Fin (d+1) → Fin m)
    (sep : ∀ x y, (∀ j, w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → x = y)
    (i : Fin (d+1)) (A B : Finset α)
    (avoid : ∀ x ∈ A, ∀ y ∈ B, w y i = w x i + 1 + 1 →
      (∀ j, j ≠ i → w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → False) :
    A.card + Fintype.card α + B.card ≤ m * (strongPow (cycleGraph m) d).indepNum := by
  have total (S : Finset α) (e : Equiv.Perm (Fin m)) :
      (∑ a, (S.filter fun x => w x i = e a).card) = S.card := by
    rw [Equiv.sum_comp e (fun a => (S.filter fun x => w x i = a).card)]
    exact (card_eq_sum_card_fiberwise (f := fun x => w x i) (by simp)).symm
  have h := sum_le_sum (s := univ) (fun a _ => three_slices hm w sep i A B avoid a)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  have ha := total A (Equiv.refl _)
  have hb := total B ((Equiv.addRight 1).trans (Equiv.addRight 1))
  have hc := total univ (Equiv.addRight 1)
  simp only [Equiv.refl_apply,Equiv.trans_apply,Equiv.coe_addRight,card_univ] at ha hb hc
  rw [← ha,← hb,← hc]
  exact h

theorem budget {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] (M : ℕ)
    (bound : ∀ A B : Finset α, (∀ x ∈ A, ∀ y ∈ B, ¬ r x y) →
      A.card + Fintype.card α + B.card ≤ M) :
    ∃ p : Equiv.Perm α,
      (univ.filter fun x => ¬ r x (p x)).card + 2 * Fintype.card α ≤ M := by
  let N (A : Finset α) := univ.filter fun y => ∃ x ∈ A, r x y
  have h (A : Finset α) : A.card + 2 * Fintype.card α ≤ (N A).card + M := by
    have av (x) (hx : x ∈ A) (y) (hy : y ∈ (N A)ᶜ) : ¬ r x y :=
      fun he => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,x,hx,he⟩)
    have h₁ := bound A (N A)ᶜ av
    have h₂ := card_add_card_compl (N A)
    omega
  have hn : N ∅ = ∅ := by ext; simp [N]
  have hd := h ∅
  rw [hn,card_empty] at hd
  obtain ⟨p,hp⟩ := perm_of_defect r (M - 2 * Fintype.card α)
    (fun A => show A.card ≤ (N A).card + _ from by have := h A; omega)
  have hd' : 2 * Fintype.card α ≤ M := by omega
  have he := (Nat.add_le_add_right hp (2 * Fintype.card α)).trans (Nat.sub_add_cancel hd').le
  exact ⟨p,he⟩

/-- A matching of forward two-step contacts, with a defect budget in terms
of the preceding independence number. -/
theorem contact_perm {α : Type} [Fintype α] {m d : ℕ} [NeZero m] (hm : 3 ≤ m)
    (w : α → Fin (d+1) → Fin m)
    (sep : ∀ x y, (∀ j, w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)) → x = y)
    (i : Fin (d+1)) :
    ∃ p : Equiv.Perm α,
      (univ.filter fun x => ¬ (w (p x) i = w x i + 1 + 1 ∧
        ∀ j, j ≠ i → w x j = w (p x) j ∨ (cycleGraph m).Adj (w x j) (w (p x) j))).card +
      2 * Fintype.card α ≤ m * (strongPow (cycleGraph m) d).indepNum := by
  let r (x y : α) := w y i = w x i + 1 + 1 ∧
    ∀ j, j ≠ i → w x j = w y j ∨ (cycleGraph m).Adj (w x j) (w y j)
  have hs (A B : Finset α) (av : ∀ x ∈ A, ∀ y ∈ B, ¬ r x y) :=
    slice_sum hm w sep i A B (fun x hx y hy u v => av x hx y hy ⟨u,v⟩)
  obtain ⟨p,hp⟩ := budget r _ hs
  exact ⟨p,hp⟩

/-- A concrete threshold leaving fewer than six defects per m² words. -/
theorem theta_margin {m : ℕ} (hm : 9 ≤ m) :
    (m:ℝ)^3 / (2*(m:ℝ)^2+6) < lovaszThetaOddCycle m := by
  have hr : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hq : Real.pi^2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  let c := Real.cos (Real.pi / m)
  have hc : 1 - 5 / (m:ℝ)^2 ≤ c := by
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := Real.pi / m))
    rw [div_pow]
    field_simp
    linarith
  have hsq : (81:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have hi : (m:ℝ)^2 < ((m:ℝ)^2 + 6) * c := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (m:ℝ)^2 + 6))
    field_simp
    nlinarith
  have hc' : 0 < c := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (m:ℝ)^2 + 6) he]
  change _ < (m:ℝ) * c / (1+c)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hi hp]

theorem sparse_errors {m d e s a : ℕ} (hm : 9 ≤ m)
    {b : ℝ} (hb : (m:ℝ)^3 / (2*(m:ℝ)^2+6) ≤ b)
    (large : b^(d+1) < (s:ℝ)) (prev : (a:ℝ) ≤ b^d) (budget' : e+2*s ≤ m*a) :
    m^2*e < 6*s := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h := (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ)^2+6)).mp hb
  have h₁ : (m:ℝ)^2*(e+2*(s:ℝ)) ≤ (m:ℝ)^3 * a := by
    have c : (e:ℝ)+2*s ≤ (m:ℝ)*a := by exact_mod_cast budget'
    nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (m:ℝ))]
  have h₂ : (m:ℝ)^3 * a < (2*(m:ℝ)^2+6)*s := by
    calc
      _ ≤ (m:ℝ)^3 * b^d := by gcongr
      _ ≤ (b * (2*(m:ℝ)^2+6)) * b^d := by gcongr
      _ = (2*(m:ℝ)^2+6)*b^(d+1) := by ring
      _ < _ := by gcongr
  have h₃ : (m:ℝ)^2*e < 6*(s:ℝ) := by linarith
  exact_mod_cast h₃

/-- If an exponential bound fails, use its shortest violation. Every coordinate
then has its own high-coverage contact permutation. -/
theorem shortest {m : ℕ} [NeZero m] (hm : 9 ≤ m)
    {b : ℝ} (hb : (m:ℝ)^3 / (2*(m:ℝ)^2+6) ≤ b)
    (bad : ∃ t : ℕ, b^t < ((strongPow (cycleGraph m) t).indepNum : ℝ)) :
    ∃ (n : ℕ) (C : Finset (Fin n → Fin m)) (T : Fin n → Equiv.Perm C),
      (strongPow (cycleGraph m) n).IsIndepSet (C : Set _) ∧ b^n < C.card ∧
      (∀ t < n, (strongPow (cycleGraph m) t).indepNum ^ n ≤ C.card ^ t) ∧
      ∀ i, m^2 * (univ.filter fun x : C => ¬ ((T i x).val i = x.val i + 1 + 1 ∧
        ∀ j, j ≠ i → x.val j = (T i x).val j ∨
            (cycleGraph m).Adj (x.val j) ((T i x).val j))).card < 6*C.card := by
  have big := Nat.find_spec bad
  obtain ⟨C,hC⟩ := (strongPow (cycleGraph m) (Nat.find bad)).exists_isNIndepSet_indepNum
  have ind := hC.1
  have ec := hC.2
  rw [← ec] at big
  have min' := @Nat.find_min _ _ bad
  generalize Nat.find bad = n at *
  cases n with
  | zero =>
    have h : C.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    rw [pow_zero] at big
    exact (not_lt_of_ge (by exact_mod_cast h : (C.card:ℝ) ≤ 1) big).elim
  | succ d =>
    have sep (x y : C) (he : ∀ j, x.val j = y.val j ∨
        (cycleGraph m).Adj (x.val j) (y.val j)) : x = y := by
      apply Subtype.ext
      by_contra h
      exact ind x.property y.property h ⟨h,he⟩
    have prev : ((strongPow (cycleGraph m) d).indepNum : ℝ) ≤ b^d :=
      le_of_not_gt (min' (Nat.lt_succ_self d))
    choose T hT using contact_perm (by omega : 3 ≤ m) (fun x : C => x.val) sep
    have bp : 0 < b := lt_of_lt_of_le (by have : 0 < m := (by omega); positivity) hb
    have record' (t : ℕ) (ht : t < d+1) :
        (strongPow (cycleGraph m) t).indepNum ^ (d+1) ≤ C.card ^ t := by
      have bound : ((strongPow (cycleGraph m) t).indepNum : ℝ) ≤ b^t := le_of_not_gt (min' ht)
      have h : ((strongPow (cycleGraph m) t).indepNum : ℝ)^(d+1) ≤ (C.card:ℝ)^t := by
        calc
          _ ≤ (b^t)^(d+1) := pow_le_pow_left₀ (by positivity) bound _
          _ = (b^(d+1))^t := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) big.le _
      exact_mod_cast h
    refine ⟨d+1,C,T,ind,big,record',fun i => ?_⟩
    have he := hT i
    rw [Fintype.card_coe] at he
    exact sparse_errors hm hb big prev he

/-- More than two thirds of the starting words support both orders of the two
prescribed moves. Count actual two-step paths, excluding all uses of the fillers. -/
theorem squares {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 9 ≤ m)
    (p q : Equiv.Perm α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : m^2 * (univ.filter fun x => ¬ P x).card < 6 * Fintype.card α)
    (hq : m^2 * (univ.filter fun x => ¬ Q x).card < 6 * Fintype.card α) :
    Fintype.card α < 3 * (univ.filter fun x =>
      P x ∧ Q x ∧ Q (p x) ∧ P (q x) ∧ p (q x) = q (p x)).card ∨
    Fintype.card α < 3 * (univ.filter fun x =>
      P x ∧ Q x ∧ Q (p x) ∧ P (q x) ∧ p (q x) ≠ q (p x)).card := by
  have conv (e : Equiv.Perm α) (S : α → Prop) [DecidablePred S] :
      (univ.filter (fun x => ¬ S (e x))).card = (univ.filter (fun x => ¬ S x)).card := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp e (fun x => if ¬ S x then 1 else 0)
  have h (x : α) : 1 ≤
      (if ¬ P x then 1 else 0) + (if ¬ Q x then 1 else 0) +
      (if ¬ Q (p x) then 1 else 0) + (if ¬ P (q x) then 1 else 0) +
      (if P x ∧ Q x ∧ Q (p x) ∧ P (q x) ∧ p (q x) = q (p x) then 1 else 0) +
      (if P x ∧ Q x ∧ Q (p x) ∧ P (q x) ∧ p (q x) ≠ q (p x) then 1 else 0) := by
    by_cases a : P x
    · by_cases b : Q x
      · by_cases c : Q (p x)
        · by_cases d : P (q x)
          · by_cases e : p (q x) = q (p x) <;> simp [a,b,c,d,e]
          · simp [a,b,c,d]
        · simp [a,b,c]
      · simp [a,b]; omega
    · simp [a]; omega
  have count := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,← card_filter] at count
  rw [conv p Q,conv q P] at count
  have bound {e : ℕ} (he : m^2 * e < 6 * Fintype.card α) :
      81 * e < 6 * Fintype.card α := lt_of_le_of_lt
    (Nat.mul_le_mul_right e (show 81 ≤ m^2 by nlinarith)) he
  have a := bound hp
  have b := bound hq
  omega

/-- Every pair of shifts has many genuine commuting squares. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2*k+1) ∧
    let m := 2*k+1
    ∀ (n : ℕ) (C : Finset (Fin n → Fin m)) (T : Fin n → Equiv.Perm C),
      (strongPow (cycleGraph m) n).IsIndepSet (C : Set _) →
      (∀ t < n, (strongPow (cycleGraph m) t).indepNum ^ n ≤ C.card ^ t) →
      (let good := fun (i : Fin n) (x : C) =>
           (T i x).val i = x.val i + 1 + 1 ∧
           ∀ j, j ≠ i → x.val j = (T i x).val j ∨
             (cycleGraph m).Adj (x.val j) ((T i x).val j)
       (∀ i, m^2 * (univ.filter fun x : C => ¬ good i x).card < 6*C.card) →
       (∀ i j, C.card < 3 * (univ.filter fun x : C =>
         good i x ∧ good j x ∧ good j (T i x) ∧ good i (T j x) ∧
         T i (T j x) = T j (T i x)).card) →
       (C.card : ℝ) ≤ a^n)

/-- Some pair of shifts has many genuine paths with distinct endpoints. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2*k+1) ∧
    let m := 2*k+1
    ∀ (n : ℕ) (C : Finset (Fin n → Fin m)) (T : Fin n → Equiv.Perm C),
      (strongPow (cycleGraph m) n).IsIndepSet (C : Set _) →
      (∀ t < n, (strongPow (cycleGraph m) t).indepNum ^ n ≤ C.card ^ t) →
      (let good := fun (i : Fin n) (x : C) =>
           (T i x).val i = x.val i + 1 + 1 ∧
           ∀ j, j ≠ i → x.val j = (T i x).val j ∨
             (cycleGraph m).Adj (x.val j) ((T i x).val j)
       (∀ i, m^2 * (univ.filter fun x : C => ¬ good i x).card < 6*C.card) →
       (∃ i j, C.card < 3 * (univ.filter fun x : C =>
         good i x ∧ good j x ∧ good j (T i x) ∧ good i (T j x) ∧
         T i (T j x) ≠ T j (T i x)).card) →
       (C.card : ℝ) ≤ a^n)

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨a,ha,hat,flat⟩ := h₁ k hk
  obtain ⟨c,hc,hct,split⟩ := h₂ k hk
  let m := 2*k+1
  have hm : 9 ≤ m := by dsimp [m];omega
  let b := max (max a c) ((m:ℝ)^3 / (2*(m:ℝ)^2+6))
  have hab : a ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcb : c ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbt : b < lovaszThetaOddCycle m :=
    max_lt (max_lt hat hct) (theta_margin hm)
  have all (d : ℕ) : ((strongPow (cycleGraph m) d).indepNum : ℝ) ≤ b^d := by
    by_contra! hd
    obtain ⟨n,C,T,ind,big,rec',small⟩ :=
      shortest hm (show (m:ℝ)^3 / (2*(m:ℝ)^2+6) ≤ b from le_max_right _ _) ⟨d,hd⟩
    have little (i : Fin n) := small i
    simp only [← Fintype.card_coe C] at little
    let good := fun (i : Fin n) (x : C) =>
      (T i x).val i = x.val i + 1 + 1 ∧
      ∀ j, j ≠ i → x.val j = (T i x).val j ∨
        (cycleGraph m).Adj (x.val j) ((T i x).val j)
    have dich (i j : Fin n) :=
      squares hm (T i) (T j) (good i) (good j) (little i) (little j)
    simp only [Fintype.card_coe] at dich
    by_cases h : ∀ i j, C.card < 3 * (univ.filter fun x : C =>
        good i x ∧ good j x ∧ good j (T i x) ∧ good i (T j x) ∧
        T i (T j x) = T j (T i x)).card
    · exact big.not_ge ((flat n C T ind rec' small h).trans (pow_le_pow_left₀ ha.le hab _))
    · push Not at h
      obtain ⟨i,j,hij⟩ := h
      have dis := (dich i j).resolve_left (not_lt_of_ge hij)
      exact big.not_ge ((split n C T ind rec' small ⟨i,j,dis⟩).trans (pow_le_pow_left₀ hc.le hcb _))
  refine ⟨b,ha.trans_le hab,hbt,fun J => ⟨J,le_rfl,?_⟩⟩
  intro C ind _
  exact (Nat.cast_le.mpr ind.card_le_indepNum).trans (all _)

end OMA.R_itp_shannon_capacity_c7_R2_H2_R3
