import OMAReductions.R_oeis_a239273_R1

/-! A pair of adjacent seam cells can be joined whenever their old partners
are adjacent. Bounded vertical drift guarantees such a pair in every three
consecutive row pairs. Using four columns and eight rows at a time gives
independent seam switches, with a bounded amount of information lost per switch. -/

namespace A239273Seam

open OMA.S_oeis_a239273

private def patch {α : Type} [DecidableEq α] (f : α → α) (x y u : α) : α :=
  if u = x then y else if u = y then x else
    if u = f x then f y else if u = f y then f x else f u

private theorem patch_left {α : Type} [DecidableEq α] (f : α → α) (x y : α) :
    patch f x y x = y := by simp [patch]

private theorem patch_right {α : Type} [DecidableEq α] (f : α → α) {x y : α}
    (hne : x ≠ y) : patch f x y y = x := by simp [patch, Ne.symm hne]

private theorem patch_spec {α : Type} [DecidableEq α] (R : α → α → Prop)
    {f : α → α} (hf : Function.Involutive f) (hn : ∀ u, f u ≠ u)
    (hr : ∀ u, R u (f u)) (hs : ∀ {u v}, R u v → R v u) {x y : α} (hxy : x ≠ y)
    (hR : R x y) (hR' : R (f x) (f y)) :
    Function.Involutive (patch f x y) ∧
      (∀ u, patch f x y u ≠ u) ∧ (∀ u, R u (patch f x y u)) := by
  by_cases h : f x = y
  · have hy : f y = x := by rw [← h, hf]
    have he : patch f x y = f := by
      funext u
      by_cases hx : u = x
      · subst u; simpa [patch] using h.symm
      by_cases hu : u = y
      · subst u; simp [patch, hx, hy]
      simp [patch, hx, hu, h, hy]
    rw [he]
    exact ⟨hf, hn, hr⟩
  have hy : f y ≠ x := fun he => h (by rw [← he, hf])
  have hff : f x ≠ f y := fun he => hxy (hf.injective he)
  have hpx : patch f x y x = y := patch_left ..
  have hpy : patch f x y y = x := patch_right f hxy
  have hpfx : patch f x y (f x) = f y := by simp [patch, hn x, h]
  have hpfy : patch f x y (f y) = f x := by simp [patch, hy, hn y, Ne.symm hff]
  have hall (u : α) : patch f x y (patch f x y u) = u ∧
      patch f x y u ≠ u ∧ R u (patch f x y u) := by
    by_cases hux : u = x
    · subst u; rw [hpx, hpy]; exact ⟨rfl, Ne.symm hxy, hR⟩
    by_cases huy : u = y
    · subst u; rw [hpy, hpx]; exact ⟨rfl, hxy, hs hR⟩
    by_cases hufx : u = f x
    · subst u; rw [hpfx, hpfy]; exact ⟨rfl, Ne.symm hff, hR'⟩
    by_cases hufy : u = f y
    · subst u; rw [hpfy, hpfx]; exact ⟨rfl, hff, hs hR'⟩
    have hfx : f u ≠ x := fun e => hufx (by rw [← e, hf])
    have hfy : f u ≠ y := fun e => hufy (by rw [← e, hf])
    have hffx : f u ≠ f x := fun e => hux (hf.injective e)
    have hffy : f u ≠ f y := fun e => huy (hf.injective e)
    simp [patch, hux, huy, hufx, hufy, hfx, hfy, hffx, hffy, hf u, hn u, hr u]
  exact ⟨fun u => (hall u).1, fun u => (hall u).2.1, fun u => (hall u).2.2⟩

-- If either the site or its partner is outside the patch window, its edge is retained.
private theorem patch_frozen {α : Type} [DecidableEq α] {W : α → Prop}
    {f : α → α} (hf : Function.Involutive f) {x y : α}
    (hx : W x) (hy : W y) (hfx : W (f x)) (hfy : W (f y)) (u : α)
    (hu : ¬ (W u ∧ W (f u))) : patch f x y u = f u := by
  have hux : u ≠ x := fun e => hu (e ▸ ⟨hx, hfx⟩)
  have huy : u ≠ y := fun e => hu (e ▸ ⟨hy, hfy⟩)
  have hufx : u ≠ f x := fun e => hu (e ▸ ⟨hfx, by rw [hf]; exact hx⟩)
  have hufy : u ≠ f y := fun e => hu (e ▸ ⟨hfy, by rw [hf]; exact hy⟩)
  simp [patch, hux, huy, hufx, hufy]

private theorem near_pair (r : ℕ → ℕ) (i : ℕ)
    (h : ∀ k, Nat.dist (r k) k ≤ 1) :
    ∃ j, i ≤ j ∧ j ≤ i + 2 ∧ Nat.dist (r j) (r (j+1)) ≤ 1 := by
  by_contra! hbad
  have a := hbad i le_rfl (by omega)
  have b := hbad (i+1) (by omega) (by omega)
  have c := hbad (i+2) (by omega) le_rfl
  have d := h i
  have e := h (i+1)
  have f := h (i+2)
  have g := h (i+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b c d e f g
  unfold Nat.dist at a b c d e f g
  omega

private theorem near_pair_on (r : ℕ → ℕ) (i : ℕ)
    (h : ∀ k, i ≤ k → k ≤ i+3 → Nat.dist (r k) k ≤ 1) :
    ∃ j, i ≤ j ∧ j ≤ i + 2 ∧ Nat.dist (r j) (r (j+1)) ≤ 1 := by
  let r' (k : ℕ) := if i ≤ k ∧ k ≤ i+3 then r k else k
  obtain ⟨j, h₁, h₂, hj⟩ := near_pair r' i (fun k => by
    by_cases hk : i ≤ k ∧ k ≤ i+3
    · simpa [r', hk] using h k hk.1 hk.2
    · simp [r', hk])
  have hj₁ : i ≤ j ∧ j ≤ i+3 := ⟨h₁, by omega⟩
  have hj₂ : i ≤ j+1 ∧ j+1 ≤ i+3 := ⟨by omega, by omega⟩
  exact ⟨j, h₁, h₂, by simpa [r', hj₁, hj₂] using hj⟩


private abbrev Board (n : ℕ) := Cell (2*n)
private def Near {n : ℕ} (u v : Cell n) : Prop :=
  Nat.dist u.1.val v.1.val ≤ 1 ∧ Nat.dist u.2.val v.2.val ≤ 1

private theorem near_symm {n : ℕ} {u v : Cell n} (h : Near u v) : Near v u := by
  simpa only [Near, Nat.dist_comm v.1.val u.1.val, Nat.dist_comm v.2.val u.2.val] using h

private abbrev Match (n : ℕ) := {f : Cell n → Cell n //
  Function.Involutive f ∧ ∀ u, f u ≠ u ∧ Near u (f u)}

private theorem card_match (n : ℕ) : Nat.card (Match n) = tilingCount n := by
  unfold tilingCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  constructor <;> rintro ⟨hf, hh⟩ <;> refine ⟨hf, fun u => ?_⟩
  all_goals obtain ⟨h₁,h₂,h₃⟩ := hh u
  all_goals exact ⟨h₁, by simpa only [Nat.dist_comm] using h₂, by simpa only [Nat.dist_comm] using h₃⟩

private def Quadrant {n : ℕ} (u v : Board n) : Prop :=
  (u.1.val < 2*n ↔ v.1.val < 2*n) ∧ (u.2.val < 2*n ↔ v.2.val < 2*n)

private def Window {n : ℕ} (j : ℕ) (u : Board n) : Prop :=
  8*j ≤ u.1.val ∧ u.1.val < 8*j+8 ∧ 2*n ≤ u.2.val+2 ∧ u.2.val < 2*n+2

private theorem window_disjoint {n i j : ℕ} {u : Board n} (hi : Window i u) (hj : Window j u) : i = j := by
  unfold Window at hi hj
  omega

private def Allowed {n : ℕ} (k : ℕ) (u v : Board n) : Prop :=
  Quadrant u v ∨ ∃ j < k, Window j u ∧ Window j v

private theorem allow_symm {n k : ℕ} {u v : Board n} : Allowed k u v → Allowed k v u := by
  rintro (⟨a,b⟩ | ⟨j,hj,h₁,h₂⟩)
  · exact Or.inl ⟨a.symm,b.symm⟩
  · exact Or.inr ⟨j,hj,h₂,h₁⟩

private theorem allow_mono {n k l : ℕ} (h : k ≤ l) {u v : Board n} :
    Allowed k u v → Allowed l u v := by
  rintro (hq | ⟨j,hj,hu,hv⟩)
  · exact Or.inl hq
  · exact Or.inr ⟨j,hj.trans_le h,hu,hv⟩

private abbrev Admits {n : ℕ} (k : ℕ) (f : Match (2*n)) : Prop := ∀ u, Allowed k u (f.val u)
private abbrev Admitted (n k : ℕ) := {f : Match (2*n) // Admits k f}

private def seam {n : ℕ} (hn : 4 ≤ n) (right : Bool) (row : ℕ) : Board n :=
  (⟨row % (2*(2*n)), Nat.mod_lt _ (by omega)⟩,
   ⟨if right then 2*n else 2*n-1, by split <;> omega⟩)

private theorem seam_row {n : ℕ} (hn : 4 ≤ n) (right : Bool) {r : ℕ} (hr : r < 2*(2*n)) :
    (seam hn right r).1.val = r := Nat.mod_eq_of_lt hr

private theorem seam_col {n : ℕ} (hn : 4 ≤ n) (right : Bool) (r : ℕ) :
    (seam hn right r).2.val = if right then 2*n else 2*n-1 := rfl

private theorem window_info {n j r : ℕ} (hn : 4 ≤ n) (hj : j < n/4)
    (f : Admitted n j) (right : Bool) (hr : 8*j+1 ≤ r ∧ r ≤ 8*j+6) :
    let x := seam hn right r
    Window j x ∧ Window j (f.val.val x) ∧ Quadrant x (f.val.val x) := by
  intro x
  have hroom : 8*j+8 ≤ 2*n := by omega
  have hxrow : x.1.val = r := seam_row hn right (by omega)
  have hxcol : x.2.val = if right then 2*n else 2*n-1 := seam_col hn right r
  have hw : Window j x := by unfold Window; cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hxcol <;> omega
  have hq : Quadrant x (f.val.val x) := by
    rcases f.property x with hq | ⟨i, hi, hx, _⟩
    · exact hq
    · exact False.elim ((Nat.ne_of_lt hi) (window_disjoint hx hw))
  refine ⟨hw, ?_, hq⟩
  have hnbr := (f.val.property.2 x).2
  unfold Near Nat.dist at hnbr
  unfold Window
  obtain ⟨_, hcol⟩ := hq
  cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hxcol <;> omega

private theorem window_rowPair {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4)
    (f : Admitted n j) (right : Bool) {i : ℕ} (hi : 8*j+1 ≤ i ∧ i+3 ≤ 8*j+6) :
    ∃ r, i ≤ r ∧ r ≤ i+2 ∧
      Near (f.val.val (seam hn right r)) (f.val.val (seam hn right (r+1))) := by
  have hroom : 8*j+8 ≤ 2*n := by omega
  let row (r : ℕ) := (f.val.val (seam hn right r)).1.val
  obtain ⟨r, hr₁, hr₂, hr⟩ := near_pair_on row i (fun r hr₁ hr₂ => by
    have h := (f.val.property.2 (seam hn right r)).2.1
    rw [seam_row hn right (by omega)] at h
    exact (Nat.dist_comm _ _) ▸ h)
  refine ⟨r, hr₁, hr₂, hr, ?_⟩
  obtain ⟨_, h₁, _, hs₁⟩ := window_info hn hj f right (r := r) (by omega)
  obtain ⟨_, h₂, _, hs₂⟩ := window_info hn hj f right (r := r+1) (by omega)
  have hc₁ := seam_col hn right r
  have hc₂ := seam_col hn right (r+1)
  unfold Window at h₁ h₂
  unfold Nat.dist
  cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hc₁ hc₂ <;> omega


private theorem force_window_pair {n j r : ℕ} (hn : 4 ≤ n) (hj : j < n/4)
    (f : Admitted n j) (right : Bool) (hr : 8*j+1 ≤ r ∧ r+1 ≤ 8*j+6)
    (hp : Near (f.val.val (seam hn right r)) (f.val.val (seam hn right (r+1)))) :
    ∃ g : Admitted n j,
      g.val.val (seam hn right r) = seam hn right (r+1) ∧
      g.val.val (seam hn right (r+1)) = seam hn right r ∧
      (∀ u, ¬ (Window j u ∧ Window j (f.val.val u)) → g.val.val u = f.val.val u) ∧
      (∀ u, (u.2.val < 2*n ↔ right = true) → g.val.val u = f.val.val u) := by
  let x := seam hn right r
  let y := seam hn right (r+1)
  have hroom : 8*j+8 ≤ 2*n := by omega
  have xr : x.1.val = r := seam_row hn right (by omega)
  have yr : y.1.val = r+1 := seam_row hn right (by omega)
  have xc : x.2.val = if right then 2*n else 2*n-1 := seam_col hn right r
  have yc : y.2.val = if right then 2*n else 2*n-1 := seam_col hn right (r+1)
  have hxy : x ≠ y := by intro e; have h := congrArg (fun u : Board n => u.1.val) e; omega
  obtain ⟨wx, wfx, qx⟩ := window_info hn hj f right (r := r) (by omega)
  obtain ⟨wy, wfy, qy⟩ := window_info hn hj f right (r := r+1) (by omega)
  have q : Quadrant x y := by unfold Quadrant; rw [xr, yr, xc, yc]; constructor <;> omega
  have qp : Quadrant (f.val.val x) (f.val.val y) :=
    ⟨qx.1.symm.trans (q.1.trans qy.1), qx.2.symm.trans (q.2.trans qy.2)⟩
  have nh : Near x y := by unfold Near; rw [xr, yr, xc, yc]; simp [Nat.dist]
  let R (u v : Board n) := Near u v ∧ Allowed j u v
  obtain ⟨inv, fix, rel⟩ := patch_spec R f.val.property.1 (fun u => (f.val.property.2 u).1)
    (fun u => ⟨(f.val.property.2 u).2, f.property u⟩)
    (fun h => ⟨near_symm h.1, allow_symm h.2⟩) hxy ⟨nh, Or.inl q⟩ ⟨hp, Or.inl qp⟩
  refine ⟨⟨⟨patch f.val.val x y, inv, fun u => ⟨fix u, (rel u).1⟩⟩,
    fun u => (rel u).2⟩, patch_left .., patch_right _ hxy,
    fun u hu => patch_frozen f.val.property.1 wx wy wfx wfy u hu, ?_⟩
  intro u hu
  let W (v : Board n) := (v.2.val < 2*n ↔ right = false)
  have hWx : W x := by unfold W; rw [xc]; cases right <;> simp <;> omega
  have hWy : W y := by unfold W; rw [yc]; cases right <;> simp <;> omega
  have hWfx : W (f.val.val x) := qx.2.symm.trans hWx
  have hWfy : W (f.val.val y) := qy.2.symm.trans hWy
  apply patch_frozen f.val.property.1 hWx hWy hWfx hWfy u
  intro h
  have hh := h.1
  change (u.2.val < 2*n ↔ right = false) at hh
  cases right <;> simp_all

private theorem switch_window {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4)
    (f : Admitted n j) :
    ∃ g : Admitted n (j+1), ¬ Admits j g.val ∧
      ∀ u, ¬ (Window j u ∧ Window j (f.val.val u)) → g.val.val u = f.val.val u := by
  have hroom : 8*j+8 ≤ 2*n := by omega
  obtain ⟨r, hr₁, hr₂, hrl⟩ := window_rowPair hn hj f false (i := 8*j+2) (by omega)
  obtain ⟨s, hs₁, hs₂, hsr⟩ := window_rowPair hn hj f true (i := r-1) (by omega)
  let a := seam hn false r
  let b := seam hn false (r+1)
  let c := seam hn true s
  let d := seam hn true (s+1)
  have ar : a.1.val = r := seam_row hn false (by omega)
  have br : b.1.val = r+1 := seam_row hn false (by omega)
  have cr : c.1.val = s := seam_row hn true (by omega)
  have dr : d.1.val = s+1 := seam_row hn true (by omega)
  have ac : a.2.val = 2*n-1 := rfl
  have bc : b.2.val = 2*n-1 := rfl
  have cc : c.2.val = 2*n := rfl
  have dc : d.2.val = 2*n := rfl
  have hw (u : Board n) (hrow : 8*j ≤ u.1.val ∧ u.1.val < 8*j+8)
      (hcol : u.2.val = 2*n-1 ∨ u.2.val = 2*n) : Window j u := by
    unfold Window; omega
  have wa : Window j a := hw a (by omega) (Or.inl ac)
  have wb : Window j b := hw b (by omega) (Or.inl bc)
  have wc : Window j c := hw c (by omega) (Or.inr cc)
  have wd : Window j d := hw d (by omega) (Or.inr dc)
  obtain ⟨f₁, f₁a, f₁b, f₁frozen, f₁right⟩ := force_window_pair hn hj f false (r := r) (by omega) hrl
  have f₁c : f₁.val.val c = f.val.val c := f₁right c (by simp [cc])
  have f₁d : f₁.val.val d = f.val.val d := f₁right d (by simp [dc])
  have hsr' : Near (f₁.val.val c) (f₁.val.val d) := by rwa [f₁c, f₁d]
  obtain ⟨f₂, f₂c, f₂d, f₂frozen, f₂left⟩ := force_window_pair hn hj f₁ true (r := s) (by omega) hsr'
  have f₂a : f₂.val.val a = b := (f₂left a (by simp [ac]; omega)).trans f₁a
  have hac : a ≠ c := by intro e; have h := congrArg (fun u : Board n => u.2.val) e; omega
  have near_ac : Near a c := by unfold Near; rw [ar, cr, ac, cc]; unfold Nat.dist; omega
  have near_bd : Near b d := by unfold Near; rw [br, dr, bc, dc]; unfold Nat.dist; omega
  let R (u v : Board n) := Near u v ∧ Allowed (j+1) u v
  have A₁ : R a c := ⟨near_ac, Or.inr ⟨j, by omega, wa, wc⟩⟩
  have A₂ : R (f₂.val.val a) (f₂.val.val c) := by
    change R (f₂.val.val a) (f₂.val.val (seam hn true s))
    rw [f₂a, f₂c]
    exact ⟨near_bd, Or.inr ⟨j, by omega, wb, wd⟩⟩
  obtain ⟨inv, fix, rel⟩ := patch_spec R f₂.val.property.1 (fun u => (f₂.val.property.2 u).1)
    (fun u => ⟨(f₂.val.property.2 u).2, allow_mono (Nat.le_succ j) (f₂.property u)⟩)
    (fun h => ⟨near_symm h.1, allow_symm h.2⟩) hac A₁ A₂
  let g : Admitted n (j+1) := ⟨⟨patch f₂.val.val a c, inv, fun u => ⟨fix u, (rel u).1⟩⟩,
    fun u => (rel u).2⟩
  refine ⟨g, ?_, ?_⟩
  · intro hg
    have h := hg a
    change Allowed j a (patch f₂.val.val a c a) at h
    rw [patch_left] at h
    rcases h with q | ⟨i, hi, wi, _⟩
    · have h' := q.2; rw [ac, cc] at h'; omega
    · exact (Nat.ne_of_lt hi) (window_disjoint wi wa)
  · intro u hu
    have hu₁ : ¬ (Window j u ∧ Window j (f₁.val.val u)) := by rwa [f₁frozen u hu]
    have hu₂ : ¬ (Window j u ∧ Window j (f₂.val.val u)) := by rwa [f₂frozen u hu₁, f₁frozen u hu]
    have wfa : Window j (f₂.val.val a) := f₂a ▸ wb
    have wfc : Window j (f₂.val.val c) := by change Window j (f₂.val.val (seam hn true s)); rwa [f₂c]
    change patch f₂.val.val a c u = f.val.val u
    rw [patch_frozen f₂.val.property.1 wa wc wfa wfc u hu₂, f₂frozen u hu₁, f₁frozen u hu]


private abbrev Slot := Fin 8 × Fin 4
private abbrev Code := Slot → Option Slot

private def slot {n j : ℕ} (u : Board n) (hu : Window j u) : Slot :=
  (⟨u.1.val - 8*j, by unfold Window at hu; omega⟩,
   ⟨u.2.val + 2 - 2*n, by unfold Window at hu; omega⟩)

private def place {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4) (u : Slot) : Board n :=
  (⟨8*j+u.1.val, by have := u.1.isLt; omega⟩,
   ⟨2*n-2+u.2.val, by have := u.2.isLt; omega⟩)

private theorem place_slot {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4) (u : Board n)
    (hu : Window j u) : place hn hj (slot u hu) = u := by
  unfold Window at hu
  apply Prod.ext <;> apply Fin.ext
  · change 8*j+(u.1.val-8*j) = u.1.val
    omega
  · change 2*n-2+(u.2.val+2-2*n) = u.2.val
    omega

private noncomputable def encode {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4) (f : Admitted n j) : Code := by
  classical
  exact fun u => if h : Window j (f.val.val (place hn hj u)) then
    some (slot _ h) else none

private theorem encode_inj {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4) {f f' : Admitted n j}
    {g : Admitted n (j+1)}
    (hf : ∀ u, ¬ (Window j u ∧ Window j (f.val.val u)) → g.val.val u = f.val.val u)
    (hf' : ∀ u, ¬ (Window j u ∧ Window j (f'.val.val u)) → g.val.val u = f'.val.val u)
    (he : encode hn hj f = encode hn hj f') : f = f' := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  funext u
  by_cases hu : Window j u
  · have hcode := congrFun he (slot u hu)
    unfold encode at hcode
    rw [place_slot hn hj] at hcode
    by_cases h : Window j (f.val.val u) <;> by_cases h' : Window j (f'.val.val u)
    · rw [dif_pos h, dif_pos h'] at hcode
      exact (place_slot hn hj _ h).symm.trans
        ((congrArg (place hn hj) (Option.some.inj hcode)).trans (place_slot hn hj _ h'))
    · rw [dif_pos h, dif_neg h'] at hcode
      contradiction
    · rw [dif_neg h, dif_pos h'] at hcode
      contradiction
    · exact (hf u (fun h₀ => h h₀.2)).symm.trans (hf' u (fun h₀ => h' h₀.2))
  · exact (hf u (fun h₀ => hu h₀.1)).symm.trans (hf' u (fun h₀ => hu h₀.1))

private theorem card_step {n j : ℕ} (hn : 4 ≤ n) (hj : j < n/4) :
    (1 + 1 / (Nat.card Code : ℝ)) * (Nat.card (Admitted n j) : ℝ) ≤ Nat.card (Admitted n (j+1)) := by
  classical
  let Old := {f : Admitted n (j+1) // Admits j f.val}
  let New := {f : Admitted n (j+1) // ¬ Admits j f.val}
  let e : Old ≃ Admitted n j :=
    ⟨fun f => ⟨f.val.val, f.property⟩,
      fun f => ⟨⟨f.val, fun u => allow_mono (Nat.le_succ j) (f.property u)⟩, f.property⟩,
      fun f => rfl, fun f => rfl⟩
  have hadd : Nat.card (Admitted n j) + Nat.card New = Nat.card (Admitted n (j+1)) := by
    rw [← Nat.card_congr e, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun f : Admitted n (j+1) => Admits j f.val))
  have hcount : Nat.card (Admitted n j) ≤ Nat.card New * Nat.card Code := by
    choose g hnew hfrozen using switch_window hn hj
    let pack (f : Admitted n j) : New × Code := (⟨g f, hnew f⟩, encode hn hj f)
    have hp : Function.Injective pack := by
      intro f f' hp
      have hg : g f = g f' := congrArg (fun x : New × Code => x.1.val) hp
      have he := congrArg Prod.snd hp
      exact encode_inj hn hj (hfrozen f) (hg ▸ hfrozen f') he
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective pack hp
  have K : 0 < (Nat.card Code : ℝ) := by exact_mod_cast (Finite.card_pos (α := Code))
  have hr : (Nat.card (Admitted n j) : ℝ) ≤ (Nat.card New : ℝ) * Nat.card Code := by exact_mod_cast hcount
  have hd : (Nat.card (Admitted n j) : ℝ) + (Nat.card New : ℝ) = Nat.card (Admitted n (j+1)) := by
    exact_mod_cast hadd
  rw [← hd, add_mul, one_mul, one_div, ← div_eq_inv_mul]
  exact add_le_add_right ((div_le_iff₀ K).mpr hr) _

-- The block embedding is the one used for gluing in the parent reduction
-- (@perturbedmuffin), here retaining the information that no seam is crossed.
private theorem card_base (n : ℕ) : tilingCount n ^ 4 ≤ Nat.card (Admitted n 0) := by
  let side : Fin 2 × Fin (2*n) ≃ Fin (2*(2*n)) := finProdFinEquiv
  let cells : (Fin 2 × Fin 2) × Cell n ≃ Board n :=
    (Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin (2*n)) (Fin (2*n))).trans
      (Equiv.prodCongr side side)
  let mate (tiles : (Fin 2 × Fin 2) → Match n) (u : Board n) : Board n :=
    let (b, v) := cells.symm u
    cells (b, (tiles b).val v)
  have hblock (tiles : (Fin 2 × Fin 2) → Match n) (b : Fin 2 × Fin 2) (v : Cell n) :
      mate tiles (cells (b,v)) = cells (b,(tiles b).val v) := by simp [mate]
  have hquad₁ (b : Fin 2 × Fin 2) (v : Cell n) :
      (cells (b,v)).1.val < 2*n ↔ b.1.val = 0 := by
    change v.1.val + 2*n*b.1.val < 2*n ↔ b.1.val = 0
    have hb := b.1.isLt
    have hv := v.1.isLt
    constructor <;> intro h
    · by_contra hb0
      have hb1 : b.1.val = 1 := by omega
      rw [hb1, Nat.mul_one] at h
      omega
    · rw [h, Nat.mul_zero, Nat.add_zero]
      exact hv
  have hquad₂ (b : Fin 2 × Fin 2) (v : Cell n) :
      (cells (b,v)).2.val < 2*n ↔ b.2.val = 0 := by
    change v.2.val + 2*n*b.2.val < 2*n ↔ b.2.val = 0
    have hb := b.2.isLt
    have hv := v.2.isLt
    constructor <;> intro h
    · by_contra hb0
      have hb1 : b.2.val = 1 := by omega
      rw [hb1, Nat.mul_one] at h
      omega
    · rw [h, Nat.mul_zero, Nat.add_zero]
      exact hv
  let glue (tiles : (Fin 2 × Fin 2) → Match n) : Admitted n 0 := by
    refine ⟨⟨mate tiles, ?_, ?_⟩, ?_⟩
    · intro u
      obtain ⟨⟨b,v⟩, rfl⟩ := cells.surjective u
      change mate tiles (mate tiles (cells (b,v))) = cells (b,v)
      rw [congrArg (mate tiles) (hblock tiles b v), hblock, (tiles b).property.1]
    · intro u
      obtain ⟨⟨b,v⟩, rfl⟩ := cells.surjective u
      rw [hblock]
      obtain ⟨hne, hr, hc⟩ := (tiles b).property.2 v
      refine ⟨fun he => hne (congrArg Prod.snd (cells.injective he)), ?_, ?_⟩
      · change Nat.dist (v.1.val+2*n*b.1.val) (((tiles b).val v).1.val+2*n*b.1.val) ≤ 1
        rwa [Nat.dist_add_add_right]
      · change Nat.dist (v.2.val+2*n*b.2.val) (((tiles b).val v).2.val+2*n*b.2.val) ≤ 1
        rwa [Nat.dist_add_add_right]
    · intro u
      obtain ⟨⟨b,v⟩, rfl⟩ := cells.surjective u
      change Allowed 0 (cells (b,v)) (mate tiles (cells (b,v)))
      rw [hblock]
      exact Or.inl ⟨(hquad₁ b v).trans (hquad₁ b _).symm, (hquad₂ b v).trans (hquad₂ b _).symm⟩
  have hg : Function.Injective glue := by
    intro t t' he
    funext b
    apply Subtype.ext
    funext v
    have h := congrArg (fun r : Admitted n 0 => r.val.val (cells (b,v))) he
    change mate t (cells (b,v)) = mate t' (cells (b,v)) at h
    rw [hblock, hblock] at h
    exact congrArg Prod.snd (cells.injective h)
  have hc := Nat.card_le_card_of_injective glue hg
  simpa only [Nat.card_fun, Nat.card_prod, Nat.card_fin, card_match, Nat.reduceMul] using hc

private theorem card_positive (n : ℕ) : 0 < tilingCount n := by
  rw [← card_match]
  refine Finite.card_pos_iff.mpr ⟨?_⟩
  let flip (u : Fin (2*n)) : Fin (2*n) := ⟨if u.val % 2 = 0 then u.val+1 else u.val-1, by
    have := u.isLt; split <;> omega⟩
  let mate (u : Cell n) : Cell n := (u.1, flip u.2)
  refine ⟨mate, ?_, ?_⟩
  · intro u
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (flip (flip u.2)).val = u.2.val
      unfold flip
      dsimp only
      split <;> split <;> omega
  · intro u
    refine ⟨?_, by simp [mate], ?_⟩
    · intro h
      have he := congrArg (fun t : Cell n => t.2.val) h
      change (flip u.2).val = u.2.val at he
      unfold flip at he
      dsimp only at he
      split at he <;> omega
    · change Nat.dist u.2.val (flip u.2).val ≤ 1
      unfold flip Nat.dist
      dsimp only
      split <;> omega

private theorem growth {n : ℕ} (hn : 4 ≤ n) :
    (tilingCount n : ℝ)^4 * (1 + 1 / (Nat.card Code : ℝ))^(n/4) ≤ tilingCount (2*n) := by
  let q : ℝ := 1 + 1 / (Nat.card Code : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have go : ∀ j ≤ n/4, (tilingCount n : ℝ)^4 * q^j ≤ Nat.card (Admitted n j) := by
    intro j
    induction j with
    | zero => intro _; simpa using (show (tilingCount n : ℝ)^4 ≤ Nat.card (Admitted n 0) by exact_mod_cast card_base n)
    | succ j ih =>
      intro hj
      have hs := card_step hn (by omega : j < n/4)
      change q * (Nat.card (Admitted n j) : ℝ) ≤ Nat.card (Admitted n (j+1)) at hs
      refine le_trans ?_ hs
      calc
        (tilingCount n : ℝ)^4 * q^(j+1) = q * ((tilingCount n : ℝ)^4 * q^j) := by rw [pow_succ q j]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) hq
  refine (go (n/4) le_rfl).trans ?_
  rw [← card_match]
  exact_mod_cast Nat.card_le_card_of_injective Subtype.val (Subtype.val_injective :
    Function.Injective (Subtype.val : Admitted n (n/4) → Match (2*n)))

end A239273Seam

open A239273Seam OMA.S_oeis_a239273 in
theorem OMA.solution : OMA.R_oeis_a239273_R1.H1 := by
  let q : ℝ := 1 + 1 / (Nat.card Code : ℝ)
  have hk : 0 < (Nat.card Code : ℝ) := by exact_mod_cast (Finite.card_pos (α := Code))
  have hq : 1 < q := by dsimp [q]; linarith [one_div_pos.mpr hk]
  have hlog : 0 < Real.log q := Real.log_pos hq
  refine ⟨Real.log q / 8, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with n hn
  have h := growth (n := n) (by omega)
  change (tilingCount n : ℝ)^4 * q^(n/4) ≤ tilingCount (2*n) at h
  have hpos : 0 < (tilingCount n : ℝ) := by exact_mod_cast card_positive n
  have hqpos : 0 < q := by linarith
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  have hn4 : n ≤ 8*(n/4) := by omega
  have hcast : (n : ℝ) ≤ 8*((n/4 : ℕ) : ℝ) := by exact_mod_cast hn4
  nlinarith [mul_le_mul_of_nonneg_right hcast hlog.le]
