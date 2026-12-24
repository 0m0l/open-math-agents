import OMAReductions.R_mo_86067_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_86067
open scoped BigOperators

namespace OMA.Hook86067

private def Hook (shape : YoungDiagram) (m : ℕ) : Prop :=
  ∀ i j : ℕ, (i, j) ∈ shape.cells ↔ (i = 0 ∧ j < m) ∨ (i = 1 ∧ j = 0)

variable {shape : YoungDiagram} {m : ℕ}

private def foot (h : Hook shape m) : shape.cells := ⟨(1, 0), (h 1 0).2 (Or.inr ⟨rfl, rfl⟩)⟩
private def corner (h : Hook shape m) (hm : 0 < m) : shape.cells :=
  ⟨(0, 0), (h 0 0).2 (Or.inl ⟨rfl, hm⟩)⟩

private lemma cell_cases (h : Hook shape m) (x : shape.cells) :
    (x.val.1 = 0 ∧ x.val.2 < m) ∨ x = foot h := by
  rcases (h x.val.1 x.val.2).1 (by exact x.property) with p | ⟨p, q⟩
  · exact Or.inl p
  · exact Or.inr (Subtype.ext (Prod.ext p q))

private lemma zero_column (h : Hook shape m) (hm : 0 < m) (x : shape.cells)
    (hx : x.val.2 = 0) : x = corner h hm ∨ x = foot h := by
  rcases cell_cases h x with ⟨p, _⟩ | p
  · exact Or.inl (Subtype.ext (Prod.ext p hx))
  · exact Or.inr p

private lemma eq_of_column_ne_zero (h : Hook shape m) (x y : shape.cells)
    (hxy : x.val.2 = y.val.2) (hx : x.val.2 ≠ 0) : x = y := by
  rcases cell_cases h x with ⟨p, _⟩ | rfl
  · rcases cell_cases h y with ⟨q, _⟩ | rfl
    · exact Subtype.ext (Prod.ext (p.trans q.symm) hxy)
    · exact (hx hxy).elim
  · exact (hx rfl).elim

private lemma row_one (h : Hook shape m) (x : shape.cells) :
    x.val.1 = 1 ↔ x = foot h := by
  rcases cell_cases h x with ⟨p, _⟩ | rfl
  · constructor
    · omega
    · intro e
      have : x.val.1 = 1 := congrArg (fun t : shape.cells => t.val.1) e
      omega
  · simp [foot]

private lemma sameTabloid_iff (h : Hook shape m) {n : ℕ} (T U : Tableau shape n) :
    SameTabloid T U ↔ T (foot h) = U (foot h) := by
  constructor
  · intro hs
    have he : (U.symm (T (foot h))).val.1 = 1 := by
      rw [← hs, T.symm_apply_apply]
      rfl
    exact (U.symm_apply_eq).1 ((row_one h _).1 he)
  · intro he a
    have aux (V : Tableau shape n) : (V.symm a).val.1 = 1 ↔ a = V (foot h) :=
      (row_one h _).trans V.symm_apply_eq
    rcases cell_cases h (T.symm a) with ⟨p, _⟩ | p
    · rcases cell_cases h (U.symm a) with ⟨q, _⟩ | q
      · exact p.trans q.symm
      · have e := (aux T).2 (he ▸ (aux U).1 ((row_one h _).2 q))
        omega
    · have e := (aux U).2 ((aux T).1 ((row_one h _).2 p) |>.trans he)
      exact ((row_one h _).2 p).trans e.symm

private lemma hook_coefficient (h : Hook shape m) (hm : 0 < m) {n : ℕ}
    (T U : Tableau shape n) :
    polytabloidCoefficient T U =
      (if U (foot h) = T (foot h) then 1 else 0) -
      (if U (foot h) = T (corner h hm) then 1 else 0) := by
  classical
  let a := T (corner h hm)
  let b := T (foot h)
  have hab : a ≠ b := by
    intro e
    have e' : corner h hm = foot h := T.injective e
    have : (0 : ℕ) = 1 := congrArg (fun x : shape.cells => x.val.1) e'
    omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  let P (σ : Equiv.Perm (Fin n)) :=
    ∀ x : Fin n, (T.symm (σ x)).val.2 = (T.symm x).val.2
  have ca : (T.symm a).val.2 = 0 := by simp [a, corner]
  have cb : (T.symm b).val.2 = 0 := by simp [b, foot]
  have τa : τ a = b := Equiv.swap_apply_left a b
  have τb : τ b = a := Equiv.swap_apply_right a b
  have τne : τ ≠ Equiv.refl _ := by
    intro e
    exact hab ((congrArg (fun σ : Equiv.Perm (Fin n) => σ a) e).symm.trans τa)
  have other (x : Fin n) (ha : x ≠ a) (hb : x ≠ b) : τ x = x :=
    Equiv.swap_apply_of_ne_of_ne ha hb
  have cz {x : Fin n} (hx : (T.symm x).val.2 = 0) : x = a ∨ x = b := by
    rcases zero_column h hm (T.symm x) hx with he | he
    · exact Or.inl (T.symm_apply_eq.mp he)
    · exact Or.inr (T.symm_apply_eq.mp he)
  have pτ : P τ := by
    intro x
    by_cases ha : x = a
    · rw [ha, τa, ca, cb]
    by_cases hb : x = b
    · rw [hb, τb, ca, cb]
    rw [other x ha hb]
  have classify (σ : Equiv.Perm (Fin n)) (p : P σ) : σ = Equiv.refl _ ∨ σ = τ := by
    have fixed (x : Fin n) (ha : x ≠ a) (hb : x ≠ b) : σ x = x := by
      apply T.symm.injective
      exact eq_of_column_ne_zero h _ _ (p x) (by
        rw [p x]
        exact fun hx => (cz hx).elim ha hb)
    have sa := cz ((p a).trans ca)
    have sb := cz ((p b).trans cb)
    rcases sa with sa | sa
    · have sb' : σ b = b := sb.resolve_left (fun e => hab (σ.injective (sa.trans e.symm)))
      left
      apply Equiv.ext
      intro x
      change σ x = x
      by_cases ha : x = a
      · simpa [ha] using sa
      by_cases hb : x = b
      · simpa [hb] using sb'
      exact fixed x ha hb
    · have sb' : σ b = a := sb.resolve_right (fun e => hab (σ.injective (sa.trans e.symm)))
      right
      apply Equiv.ext
      intro x
      by_cases ha : x = a
      · rw [ha, sa, τa]
      by_cases hb : x = b
      · rw [hb, sb', τb]
      rw [fixed x ha hb, other x ha hb]
  let f (σ : Equiv.Perm (Fin n)) : ℤ :=
    if P σ ∧ SameTabloid (T.trans σ) U then (Equiv.Perm.sign σ : ℤ) else 0
  change (∑ σ, f σ) = _
  have split (σ : Equiv.Perm (Fin n)) :
      f σ = (if σ = Equiv.refl _ then f (Equiv.refl _) else 0) +
            (if σ = τ then f τ else 0) := by
    by_cases e : σ = Equiv.refl _
    · subst σ
      simp [Ne.symm τne]
    by_cases e' : σ = τ
    · subst σ
      simp [τne]
    have np : ¬ P σ := fun hp => (classify σ hp).elim e e'
    simp [f, np, e, e']
  rw [Finset.sum_congr rfl (fun σ _ => split σ), Finset.sum_add_distrib,
    Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  have pe : P (Equiv.refl _) := fun _ => rfl
  have te : (T.trans (Equiv.refl _)) (foot h) = b := rfl
  have ts : (T.trans τ) (foot h) = a := τb
  have sgn : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  have sgn₁ : Equiv.Perm.sign (Equiv.refl (Fin n)) = 1 := map_one Equiv.Perm.sign
  simp only [f, pe, pτ, true_and, sameTabloid_iff h, te, ts, sgn, sgn₁]
  change (if b = U (foot h) then (1 : ℤ) else 0) +
      (if a = U (foot h) then (-1 : ℤ) else 0) =
      (if U (foot h) = b then 1 else 0) - (if U (foot h) = a then 1 else 0)
  simp only [eq_comm (a := b) (b := U (foot h)), eq_comm (a := a) (b := U (foot h))]
  split_ifs <;> norm_num

private lemma standard_with_foot (h : Hook shape m) (hm : 0 < m)
    (T : Tableau shape (m + 1)) (b : Fin (m + 1)) (hb : b ≠ 0) :
    ∃ S : StandardTableau shape (m + 1), S.val (foot h) = b ∧ S.val (corner h hm) = 0 := by
  classical
  let f (x : shape.cells) : Fin (m + 1) :=
    if hx : x.val.2 < m then
      if x.val.1 = 0 then b.succAbove ⟨x.val.2, hx⟩ else b
    else b
  have top (x : shape.cells) (hx : x.val.1 = 0 ∧ x.val.2 < m) :
      f x = b.succAbove ⟨x.val.2, hx.2⟩ := by simp [f, hx.1, hx.2]
  have bot : f (foot h) = b := by simp [f, foot]
  have cr : f (corner h hm) = 0 := by
    have hb' : (0 : Fin (m + 1)) < b := bot_lt_iff_ne_bot.mpr hb
    rw [top _ ⟨rfl, hm⟩, Fin.succAbove_of_castSucc_lt _ _ (by exact hb')]
    rfl
  have inj : Function.Injective f := by
    intro x y e
    rcases cell_cases h x with hx | rfl <;> rcases cell_cases h y with hy | rfl
    · rw [top x hx, top y hy] at e
      have hcol := congrArg Fin.val ((Fin.strictMono_succAbove b).injective e)
      exact Subtype.ext (Prod.ext (hx.1.trans hy.1.symm) hcol)
    · rw [top x hx, bot] at e
      exact (Fin.ne_succAbove _ _ e.symm).elim
    · rw [bot, top y hy] at e
      exact (Fin.ne_succAbove _ _ e).elim
    · rfl
  let S : Tableau shape (m + 1) :=
    Equiv.ofBijective f ⟨inj, (Finite.injective_iff_surjective_of_equiv T).1 inj⟩
  refine ⟨⟨S, ?_, ?_⟩, bot, cr⟩
  · intro x y hr hc
    change f x < f y
    rcases cell_cases h x with hx | rfl <;> rcases cell_cases h y with hy | rfl
    · rw [top x hx, top y hy]
      exact Fin.strictMono_succAbove b hc
    · change x.val.1 = 1 at hr
      have := hx.1
      omega
    · change 1 = y.val.1 at hr
      have := hy.1
      omega
    · exact (lt_irrefl _ hc).elim
  · intro x y hc hr
    change f x < f y
    rcases cell_cases h x with hx | rfl <;> rcases cell_cases h y with hy | rfl
    · have := hx.1
      have := hy.1
      omega
    · have ex : x = corner h hm := Subtype.ext (Prod.ext hx.1 hc)
      rw [ex, cr, bot]
      exact bot_lt_iff_ne_bot.mpr hb
    · change 1 < y.val.1 at hr
      have := hy.1
      omega
    · exact (lt_irrefl _ hr).elim

private lemma hook_straighten (h : Hook shape m) (hm : 0 < m)
    (T : Tableau shape (m + 1)) :
    ∃ c : StandardTableau shape (m + 1) → ℤ,
      (∀ U : Tableau shape (m + 1), polytabloidCoefficient T U = straightenedCoefficient c U) ∧
      ∀ S : StandardTableau shape (m + 1), |c S| ≤ 1 := by
  classical
  let : Fintype (StandardTableau shape (m + 1)) := Fintype.ofFinite _
  let w (b : Fin (m + 1)) (S : StandardTableau shape (m + 1)) : ℤ :=
    if hb : b ≠ 0 then if S = (standard_with_foot h hm T b hb).choose then 1 else 0 else 0
  have wsum (b : Fin (m + 1)) (U : Tableau shape (m + 1)) :
      (∑ S, w b S * polytabloidCoefficient S.val U) =
        (if U (foot h) = b then 1 else 0) - (if U (foot h) = 0 then 1 else 0) := by
    by_cases hb : b = 0
    · simp [w, hb]
    · simp only [w, dif_pos hb, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
      rw [hook_coefficient h hm, (standard_with_foot h hm T b hb).choose_spec.1,
        (standard_with_foot h hm T b hb).choose_spec.2]
  refine ⟨fun S => w (T (foot h)) S - w (T (corner h hm)) S, ?_, ?_⟩
  · intro U
    rw [hook_coefficient h hm]
    unfold straightenedCoefficient
    simp only [sub_mul, Finset.sum_sub_distrib, wsum]
    abel
  · intro S
    have wb (b : Fin (m + 1)) : 0 ≤ w b S ∧ w b S ≤ 1 := by
      by_cases hb : b ≠ 0
      · simp only [w, dif_pos hb]
        split <;> norm_num
      · simp only [w, dif_neg hb]
        norm_num
    have hlo := wb (T (foot h))
    have hhi := wb (T (corner h hm))
    change |w (T (foot h)) S - w (T (corner h hm)) S| ≤ 1
    apply abs_le.mpr
    omega

end OMA.Hook86067

open OMA.Hook86067 in
theorem OMA.solution : OMA.R_mo_86067_R1.H1 := by
  intro n hn shape h T
  cases n with
  | zero => omega
  | succ m =>
    have hh : Hook shape m := by simpa [Hook] using h
    exact hook_straighten hh (by omega) T
