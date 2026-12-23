import OMAReductions.R_oeis_a144743_R1_H2_R1

-- Step oeis-a144743.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a144743.R1.H2.R1
-- Credit: @josephabickel

namespace OMA.A144743H1

private def A10 : ℕ := 1289945435110188556306864515543318032062222475996363053491720822112770145357470972152185855827528594264826564973381222318980053348335105689644095491528500045465378014333336747376691744257190361340953655807490193168214425632808346296149643361493685536097197309849557774012872798873156971133290889942499577951562004116853681619

private def TOP : ℕ := 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770573

private lemma a10_eq : OMA.S_oeis_a144743.a 10 = (A10 : ℤ) := by
  decide +kernel

private def stepL (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1, t.2.2, Nat.sub (Nat.mul (Nat.mul 2 t.1) t.2.2) t.2.1)

private def stepR (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.2.1, t.2.2, Nat.sub (Nat.mul (Nat.mul 2 t.2.1) t.2.2) t.1)

private def rootT (k : ℕ) : ℕ × ℕ × ℕ :=
  (k, k + 1, Nat.sub (Nat.mul (Nat.mul 2 k) (k + 1)) 1)

private def evalPath : List Bool → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | [], t => t
  | false :: p, t => evalPath p (stepL t)
  | true :: p, t => evalPath p (stepR t)

private def OrdT (t : ℕ × ℕ × ℕ) : Prop :=
  2 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

private def Dom (t1 t2 : ℕ × ℕ × ℕ) : Prop :=
  OrdT t1 ∧ OrdT t2 ∧ t1.1 ≤ t2.1 ∧
  t1.2.1 - t1.1 ≤ t2.2.1 - t2.1 ∧
  t1.2.2 - t1.2.1 ≤ t2.2.2 - t2.2.1

private lemma ord_stepL {t : ℕ × ℕ × ℕ} (h : OrdT t) : OrdT (stepL t) := by
  rcases t with ⟨x, y, z⟩
  dsimp [OrdT, stepL] at h ⊢
  rcases h with ⟨hx, hxy, hyz⟩
  refine ⟨hx, lt_trans hxy hyz, ?_⟩
  have h1 : 4 * z ≤ 2 * x * z := Nat.mul_le_mul_right z (by omega)
  omega

private lemma ord_stepR {t : ℕ × ℕ × ℕ} (h : OrdT t) : OrdT (stepR t) := by
  rcases t with ⟨x, y, z⟩
  dsimp [OrdT, stepR] at h ⊢
  rcases h with ⟨hx, hxy, hyz⟩
  refine ⟨by omega, hyz, ?_⟩
  have h1 : 4 * z ≤ 2 * y * z := Nat.mul_le_mul_right z (by omega)
  omega

private lemma dom_coords {t1 t2 : ℕ × ℕ × ℕ} (h : Dom t1 t2) :
    t1.1 ≤ t2.1 ∧ t1.2.1 ≤ t2.2.1 ∧ t1.2.2 ≤ t2.2.2 := by
  rcases t1 with ⟨x1, y1, z1⟩
  rcases t2 with ⟨x2, y2, z2⟩
  dsimp [Dom, OrdT] at h ⊢
  rcases h with ⟨⟨_, h1xy, h1yz⟩, ⟨_, h2xy, h2yz⟩, hx, hd1, hd2⟩
  omega

private lemma dom_stepL {t1 t2 : ℕ × ℕ × ℕ} (h : Dom t1 t2) : Dom (stepL t1) (stepL t2) := by
  have hc := dom_coords h
  have h1' := ord_stepL h.1
  have h2' := ord_stepL h.2.1
  rcases t1 with ⟨x1, y1, z1⟩
  rcases t2 with ⟨x2, y2, z2⟩
  dsimp [Dom, OrdT, stepL] at h hc h1' h2' ⊢
  rcases h with ⟨⟨hx1, hxy1, hyz1⟩, ⟨hx2, hxy2, hyz2⟩, hx, hd1, hd2⟩
  refine ⟨h1', h2', hx, by omega, ?_⟩
  have hmul : (2 * x1 - 2) * z1 ≤ (2 * x2 - 2) * z2 :=
    Nat.mul_le_mul (by omega) hc.2.2
  have h2x1 : 2 * z1 ≤ 2 * x1 * z1 := Nat.mul_le_mul_right z1 (by omega)
  have hsub1 : (2 * x1 - 2) * z1 = 2 * x1 * z1 - 2 * z1 := Nat.sub_mul (2 * x1) 2 z1
  have h2x2 : 2 * z2 ≤ 2 * x2 * z2 := Nat.mul_le_mul_right z2 (by omega)
  have hsub2 : (2 * x2 - 2) * z2 = 2 * x2 * z2 - 2 * z2 := Nat.sub_mul (2 * x2) 2 z2
  omega

private lemma dom_stepR {t1 t2 : ℕ × ℕ × ℕ} (h : Dom t1 t2) : Dom (stepR t1) (stepR t2) := by
  have hc := dom_coords h
  have h1' := ord_stepR h.1
  have h2' := ord_stepR h.2.1
  rcases t1 with ⟨x1, y1, z1⟩
  rcases t2 with ⟨x2, y2, z2⟩
  dsimp [Dom, OrdT, stepR] at h hc h1' h2' ⊢
  rcases h with ⟨⟨hx1, hxy1, hyz1⟩, ⟨hx2, hxy2, hyz2⟩, hx, hd1, hd2⟩
  refine ⟨h1', h2', hc.2.1, hd2, ?_⟩
  have hmul : (2 * y1 - 2) * z1 ≤ (2 * y2 - 2) * z2 :=
    Nat.mul_le_mul (by omega) hc.2.2
  have h2y1 : 2 * z1 ≤ 2 * y1 * z1 := Nat.mul_le_mul_right z1 (by omega)
  have hsub1 : (2 * y1 - 2) * z1 = 2 * y1 * z1 - 2 * z1 := Nat.sub_mul (2 * y1) 2 z1
  have h2y2 : 2 * z2 ≤ 2 * y2 * z2 := Nat.mul_le_mul_right z2 (by omega)
  have hsub2 : (2 * y2 - 2) * z2 = 2 * y2 * z2 - 2 * z2 := Nat.sub_mul (2 * y2) 2 z2
  omega

private lemma ord_root {k : ℕ} (hk : 2 ≤ k) : OrdT (rootT k) := by
  dsimp [OrdT, rootT]
  refine ⟨hk, by omega, ?_⟩
  have h1 : 4 * (k + 1) ≤ 2 * k * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
  omega

private lemma dom_root {k1 k2 : ℕ} (hk1 : 2 ≤ k1) (hle : k1 ≤ k2) :
    Dom (rootT k1) (rootT k2) := by
  have hr1 := ord_root hk1
  have hr2 := ord_root (le_trans hk1 hle)
  dsimp [Dom, rootT] at ⊢
  refine ⟨hr1, hr2, hle, by omega, ?_⟩
  have h1 : 4 * (k1 + 1) ≤ 2 * k1 * (k1 + 1) := Nat.mul_le_mul_right (k1 + 1) (by omega)
  have h2 : 4 * (k2 + 1) ≤ 2 * k2 * (k2 + 1) := Nat.mul_le_mul_right (k2 + 1) (by omega)
  have hmul : (2 * k1 - 1) * (k1 + 1) ≤ (2 * k2 - 1) * (k2 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs1 : (2 * k1 - 1) * (k1 + 1) = 2 * k1 * (k1 + 1) - (k1 + 1) := by
    rw [Nat.sub_mul, one_mul]
  have hs2 : (2 * k2 - 1) * (k2 + 1) = 2 * k2 * (k2 + 1) - (k2 + 1) := by
    rw [Nat.sub_mul, one_mul]
  omega

private lemma evalPath_z_ge : ∀ (p : List Bool) {t : ℕ × ℕ × ℕ}, OrdT t →
    t.2.2 ≤ (evalPath p t).2.2
  | [], _, _ => le_refl _
  | false :: p, t, ht => by
    have hL := ord_stepL ht
    have h1 : t.2.2 ≤ (stepL t).2.2 := le_of_lt hL.2.2
    exact le_trans h1 (evalPath_z_ge p hL)
  | true :: p, t, ht => by
    have hR := ord_stepR ht
    have h1 : t.2.2 ≤ (stepR t).2.2 := le_of_lt hR.2.2
    exact le_trans h1 (evalPath_z_ge p hR)

private def checkSingle : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, y, z =>
    if Nat.blt A10 z then true
    else if Nat.blt z A10 then
      match checkSingle fuel x z (Nat.sub (Nat.mul (Nat.mul 2 x) z) y) with
      | true => checkSingle fuel y z (Nat.sub (Nat.mul (Nat.mul 2 y) z) x)
      | false => false
    else false

private def checkInterval : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, xl, yl, zl, xh, yh, zh =>
    if Nat.blt A10 zl then true
    else if Nat.blt zh A10 then
      match checkInterval fuel xl zl (Nat.sub (Nat.mul (Nat.mul 2 xl) zl) yl)
          xh zh (Nat.sub (Nat.mul (Nat.mul 2 xh) zh) yh) with
      | true => checkInterval fuel yl zl (Nat.sub (Nat.mul (Nat.mul 2 yl) zl) xl)
          yh zh (Nat.sub (Nat.mul (Nat.mul 2 yh) zh) xh)
      | false => false
    else false

private lemma checkSingle_sound : ∀ (fuel x y z : ℕ),
    checkSingle fuel x y z = true → OrdT (x, y, z) →
    ∀ p : List Bool, (evalPath p (x, y, z)).2.2 ≠ A10
  | 0, _, _, _, h, _, _ => by simp [checkSingle] at h
  | fuel + 1, x, y, z, h, hord, p => by
    unfold checkSingle at h
    by_cases hgt : Nat.blt A10 z = true
    · have hlt : A10 < z := Nat.blt_eq.mp hgt
      have hge := evalPath_z_ge p hord
      dsimp at hge
      omega
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hltb : Nat.blt z A10 = true
      · have hlt : z < A10 := Nat.blt_eq.mp hltb
        simp only [hltb, ↓reduceIte] at h
        cases hL : checkSingle fuel x z (2 * x * z - y) with
        | false =>
          rw [show Nat.sub (Nat.mul (Nat.mul 2 x) z) y = 2 * x * z - y from rfl, hL] at h
          cases h
        | true =>
          rw [show Nat.sub (Nat.mul (Nat.mul 2 x) z) y = 2 * x * z - y from rfl, hL] at h
          cases p with
          | nil => exact ne_of_lt hlt
          | cons b rest =>
            cases b with
            | false => exact checkSingle_sound fuel _ _ _ hL (ord_stepL hord) rest
            | true => exact checkSingle_sound fuel _ _ _ h (ord_stepR hord) rest
      · simp [hltb] at h

private lemma checkInterval_sound : ∀ (fuel xl yl zl xh yh zh : ℕ),
    checkInterval fuel xl yl zl xh yh zh = true →
    ∀ t : ℕ × ℕ × ℕ, Dom (xl, yl, zl) t → Dom t (xh, yh, zh) →
    ∀ p : List Bool, (evalPath p t).2.2 ≠ A10
  | 0, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkInterval] at h
  | fuel + 1, xl, yl, zl, xh, yh, zh, h, t, hlo, hhi, p => by
    unfold checkInterval at h
    by_cases hgt : Nat.blt A10 zl = true
    · have hlt : A10 < zl := Nat.blt_eq.mp hgt
      have hc := dom_coords hlo
      have hge := evalPath_z_ge p hlo.2.1
      dsimp at hc
      omega
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hltb : Nat.blt zh A10 = true
      · have hlt : zh < A10 := Nat.blt_eq.mp hltb
        simp only [hltb, ↓reduceIte] at h
        cases hL : checkInterval fuel xl zl (2 * xl * zl - yl) xh zh (2 * xh * zh - yh) with
        | false =>
          rw [show Nat.sub (Nat.mul (Nat.mul 2 xl) zl) yl = 2 * xl * zl - yl from rfl,
              show Nat.sub (Nat.mul (Nat.mul 2 xh) zh) yh = 2 * xh * zh - yh from rfl, hL] at h
          cases h
        | true =>
          rw [show Nat.sub (Nat.mul (Nat.mul 2 xl) zl) yl = 2 * xl * zl - yl from rfl,
              show Nat.sub (Nat.mul (Nat.mul 2 xh) zh) yh = 2 * xh * zh - yh from rfl, hL] at h
          cases p with
          | nil =>
            have hc := dom_coords hhi
            dsimp [evalPath] at hc ⊢
            omega
          | cons b rest =>
            cases b with
            | false =>
              exact checkInterval_sound fuel _ _ _ _ _ _ hL (stepL t) (dom_stepL hlo) (dom_stepL hhi) rest
            | true =>
              exact checkInterval_sound fuel _ _ _ _ _ _ h (stepR t) (dom_stepR hlo) (dom_stepR hhi) rest
      · simp [hltb] at h

private def checkOne (lo hi : ℕ) : Bool :=
  if lo = hi then
    checkSingle 600 lo (lo + 1) (Nat.sub (Nat.mul (Nat.mul 2 lo) (lo + 1)) 1)
  else
    checkInterval 600 lo (lo + 1) (Nat.sub (Nat.mul (Nat.mul 2 lo) (lo + 1)) 1)
      hi (hi + 1) (Nat.sub (Nat.mul (Nat.mul 2 hi) (hi + 1)) 1)

private lemma checkOne_sound {lo hi : ℕ} (hlo2 : 2 ≤ lo) (hle : lo ≤ hi)
    (hc : checkOne lo hi = true) :
    ∀ k : ℕ, lo ≤ k → k ≤ hi → ∀ p : List Bool, (evalPath p (rootT k)).2.2 ≠ A10 := by
  intro k hlk hkh p
  unfold checkOne at hc
  by_cases heq : lo = hi
  · simp only [heq, ↓reduceIte] at hc
    have hk : k = hi := by omega
    subst hk
    exact checkSingle_sound 600 k (k + 1) _ (by simpa [heq] using hc) (ord_root (by omega)) p
  · simp only [heq, ↓reduceIte] at hc
    exact checkInterval_sound 600 _ _ _ _ _ _ hc (rootT k)
      (dom_root hlo2 hlk) (dom_root (le_trans hlo2 hlk) hkh) p

private def checkRange : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | cur, lim, [] => decide (lim ≤ cur)
  | cur, lim, (lo, hi) :: rest =>
    if lo = cur ∧ lo ≤ hi then
      match checkOne lo hi with
      | true => checkRange (hi + 1) lim rest
      | false => false
    else false

private lemma checkRange_sound : ∀ (xs : List (ℕ × ℕ)) (cur lim : ℕ),
    2 ≤ cur → checkRange cur lim xs = true →
    ∀ k : ℕ, cur ≤ k → k < lim → ∀ p : List Bool, (evalPath p (rootT k)).2.2 ≠ A10
  | [], cur, lim, _, h, k, hck, hkl, _ => by
    unfold checkRange at h
    have hlc : lim ≤ cur := of_decide_eq_true h
    omega
  | (lo, hi) :: rest, cur, lim, hcur2, h, k, hck, hkl, p => by
    unfold checkRange at h
    by_cases hcond : lo = cur ∧ lo ≤ hi
    · rw [if_pos hcond] at h
      cases h1 : checkOne lo hi with
      | false =>
        rw [h1] at h
        cases h
      | true =>
        rw [h1] at h
        by_cases hkh : k ≤ hi
        · exact checkOne_sound (by omega) hcond.2 h1 k (by omega) hkh p
        · exact checkRange_sound rest (hi + 1) lim (by omega) h k (by omega) hkl p
    · rw [if_neg hcond] at h
      cases h

private lemma high_k_sound {k : ℕ} (hk : TOP ≤ k) (p : List Bool) :
    (evalPath p (rootT k)).2.2 ≠ A10 := by
  have htop : 2 ≤ TOP := by decide +kernel
  have hroot : A10 < (rootT TOP).2.2 := by decide +kernel
  have hdom : Dom (rootT TOP) (rootT k) := dom_root htop hk
  have hc := dom_coords hdom
  have hge := evalPath_z_ge p hdom.2.1
  omega

private def IsTriple (x y z : ℕ) : Prop :=
  2 ≤ x ∧ x ≤ y ∧ y ≤ z ∧
  (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (x : ℤ) * (y : ℤ) * (z : ℤ) + 2

private lemma triple_strict {x y z : ℕ} (h : IsTriple x y z) : x < y ∧ y < z := by
  rcases h with ⟨hx, hxy, hyz, heq⟩
  have hne1 : x ≠ y := by
    intro h1; subst h1
    have hx2 : (2 : ℤ) ≤ x := by exact_mod_cast hx
    have hsq : ((z : ℤ) - (x : ℤ) ^ 2) ^ 2 = ((x : ℤ) ^ 2 - 1) ^ 2 + 1 := by nlinarith
    have hpos : (x : ℤ) ^ 2 - 1 ≥ 3 := by nlinarith
    have hcases : (z : ℤ) - (x : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 - 1 ∨ (x : ℤ) ^ 2 ≤ (z : ℤ) - (x : ℤ) ^ 2 := by omega
    rcases hcases with hle | hge
    · have hcases2 : -((x : ℤ) ^ 2 - 1) ≤ (z : ℤ) - (x : ℤ) ^ 2 ∨ (z : ℤ) - (x : ℤ) ^ 2 ≤ -((x : ℤ) ^ 2) := by omega
      rcases hcases2 with hmid | hneg
      · nlinarith
      · nlinarith
    · nlinarith
  have hne2 : y ≠ z := by
    intro h2; subst h2
    have hy2 : (2 : ℤ) ≤ y := by exact_mod_cast (le_trans hx hxy)
    have hsq : ((x : ℤ) - (y : ℤ) ^ 2) ^ 2 = ((y : ℤ) ^ 2 - 1) ^ 2 + 1 := by nlinarith
    have hpos : (y : ℤ) ^ 2 - 1 ≥ 3 := by nlinarith
    have hcases : (x : ℤ) - (y : ℤ) ^ 2 ≤ (y : ℤ) ^ 2 - 1 ∨ (y : ℤ) ^ 2 ≤ (x : ℤ) - (y : ℤ) ^ 2 := by omega
    rcases hcases with hle | hge
    · have hcases2 : -((y : ℤ) ^ 2 - 1) ≤ (x : ℤ) - (y : ℤ) ^ 2 ∨ (x : ℤ) - (y : ℤ) ^ 2 ≤ -((y : ℤ) ^ 2) := by omega
      rcases hcases2 with hmid | hneg
      · nlinarith
      · nlinarith
    · nlinarith
  omega

private lemma evalPath_append (p q : List Bool) (t : ℕ × ℕ × ℕ) :
    evalPath (p ++ q) t = evalPath q (evalPath p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | false => exact ih (stepL t)
    | true => exact ih (stepR t)

private lemma vieta_descent : ∀ z x y : ℕ, IsTriple x y z →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ p : List Bool, evalPath p (rootT k) = (x, y, z) := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro x y ht
    have ⟨hxy, hyz⟩ := triple_strict ht
    rcases ht with ⟨hx, _, _, heq⟩
    have hxZ : (2 : ℤ) ≤ x := by exact_mod_cast hx
    have hxyZ : (x : ℤ) < y := by exact_mod_cast hxy
    have hyzZ : (y : ℤ) < z := by exact_mod_cast hyz
    have hz'_pos : (0 : ℤ) < 2 * (x : ℤ) * (y : ℤ) - (z : ℤ) := by
      have hprod : (2 * (x : ℤ) * (y : ℤ) - (z : ℤ)) * (z : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 - 2 := by linarith
      nlinarith
    have hz'_lt_y : 2 * (x : ℤ) * (y : ℤ) - (z : ℤ) < (y : ℤ) := by
      by_contra hge
      have hge' : (y : ℤ) ≤ 2 * (x : ℤ) * (y : ℤ) - (z : ℤ) := le_of_not_gt hge
      have h1 : ((z : ℤ) - (y : ℤ)) * (2 * (x : ℤ) * (y : ℤ) - (y : ℤ) - (z : ℤ)) ≥ 0 := by nlinarith
      nlinarith
    have hle_z : z ≤ 2 * x * y := by
      have : (z : ℤ) ≤ (2 * x * y : ℕ) := by push_cast; linarith
      exact_mod_cast this
    set z' : ℕ := (2 * x * y - z) with hz'def
    have hz'Z : (z' : ℤ) = 2 * (x : ℤ) * (y : ℤ) - (z : ℤ) := by
      rw [hz'def, Nat.cast_sub hle_z]
      push_cast
      rfl
    have hz'_ge1 : 1 ≤ z' := by omega
    have hz'_lt_yN : z' < y := by omega
    have heq' : (z' : ℤ) ^ 2 + (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (z' : ℤ) * (x : ℤ) * (y : ℤ) + 2 := by
      nlinarith
    by_cases h1 : z' = 1
    · have hy_eq : y = x + 1 := by
        have hsq : ((y : ℤ) - (x : ℤ)) ^ 2 = 1 := by
          rw [h1] at heq'
          push_cast at heq'
          linarith
        nlinarith
      have hz_eq : z = 2 * x * (x + 1) - 1 := by
        have : (z : ℤ) = 2 * (x : ℤ) * ((x : ℤ) + 1) - 1 := by
          have hyZ : (y : ℤ) = (x : ℤ) + 1 := by exact_mod_cast hy_eq
          rw [h1] at hz'Z
          push_cast at hz'Z
          nlinarith
        have h2x : 1 ≤ 2 * x * (x + 1) := by nlinarith
        have hcast : ((2 * x * (x + 1) - 1 : ℕ) : ℤ) = 2 * (x : ℤ) * ((x : ℤ) + 1) - 1 := by
          rw [Nat.cast_sub h2x]
          push_cast
          rfl
        exact_mod_cast (this.trans hcast.symm)
      refine ⟨x, hx, [], ?_⟩
      change (x, x + 1, 2 * x * (x + 1) - 1) = (x, y, z)
      rw [hy_eq, hz_eq]
    · have hz'2 : 2 ≤ z' := by omega
      by_cases hzx : z' ≤ x
      · have ht' : IsTriple z' x y := ⟨hz'2, hzx, le_of_lt hxy, heq'⟩
        obtain ⟨k, hk, p, hp⟩ := ih y hyz z' x ht'
        refine ⟨k, hk, p ++ [true], ?_⟩
        rw [evalPath_append, hp]
        change (x, y, 2 * x * y - z') = (x, y, z)
        have : 2 * x * y - z' = z := by omega
        rw [this]
      · have hxz : x ≤ z' := by omega
        have ht' : IsTriple x z' y := ⟨hx, hxz, le_of_lt hz'_lt_yN, by linarith⟩
        obtain ⟨k, hk, p, hp⟩ := ih y hyz x z' ht'
        refine ⟨k, hk, p ++ [false], ?_⟩
        rw [evalPath_append, hp]
        change (x, y, 2 * x * y - z') = (x, y, z)
        have : 2 * x * y - z' = z := by omega
        rw [this]

set_option maxHeartbeats 8000000 in
private lemma chunk_0_ok :
    checkRange 2 5 [(2, 2), (3, 3), (4, 4)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_1_ok :
    checkRange 5 12 [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_2_ok :
    checkRange 12 23 [(12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_3_ok :
    checkRange 23 38 [(23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (37, 37)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_4_ok :
    checkRange 38 57 [(38, 38), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (49, 49), (50, 50), (51, 51), (52, 52), (53, 53), (54, 54), (55, 55), (56, 56)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_5_ok :
    checkRange 57 78 [(57, 57), (58, 58), (59, 59), (60, 60), (61, 61), (62, 62), (63, 63), (64, 64), (65, 65), (66, 67), (68, 68), (69, 69), (70, 70), (71, 71), (72, 72), (73, 74), (75, 75), (76, 76), (77, 77)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_6_ok :
    checkRange 78 104 [(78, 79), (80, 80), (81, 82), (83, 83), (84, 85), (86, 86), (87, 88), (89, 89), (90, 91), (92, 92), (93, 95), (96, 96), (97, 98), (99, 99), (100, 102), (103, 103)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_7_ok :
    checkRange 104 150 [(104, 106), (107, 107), (108, 111), (112, 112), (113, 115), (116, 116), (117, 120), (121, 121), (122, 125), (126, 126), (127, 130), (131, 131), (132, 136), (137, 137), (138, 142), (143, 143), (144, 148), (149, 149)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_8_ok :
    checkRange 150 253 [(150, 155), (156, 156), (157, 162), (163, 163), (164, 170), (171, 171), (172, 178), (179, 179), (180, 186), (187, 187), (188, 195), (196, 196), (197, 205), (206, 206), (207, 216), (217, 227), (228, 228), (229, 238), (239, 239), (240, 251), (252, 252)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_9_ok :
    checkRange 253 574 [(253, 265), (266, 266), (267, 279), (280, 280), (281, 295), (296, 296), (297, 312), (313, 313), (314, 330), (331, 331), (332, 349), (350, 350), (351, 370), (371, 371), (372, 393), (394, 417), (418, 418), (419, 443), (444, 444), (445, 472), (473, 473), (474, 503), (504, 504), (505, 537), (538, 538), (539, 573)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_10_ok :
    checkRange 574 2429 [(574, 574), (575, 613), (614, 614), (615, 657), (658, 658), (659, 704), (705, 705), (706, 756), (757, 757), (758, 813), (814, 814), (815, 876), (877, 877), (878, 944), (945, 945), (946, 1020), (1021, 1021), (1022, 1104), (1105, 1105), (1106, 1196), (1197, 1197), (1198, 1298), (1299, 1299), (1300, 1412), (1413, 1413), (1414, 1538), (1539, 1539), (1540, 1678), (1679, 1679), (1680, 1835), (1836, 1836), (1837, 2010), (2011, 2011), (2012, 2207), (2208, 2208), (2209, 2428)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_11_ok :
    checkRange 2429 395697 [(2429, 2429), (2430, 2677), (2678, 2678), (2679, 2958), (2959, 2959), (2960, 3276), (3277, 3277), (3278, 3638), (3639, 3639), (3640, 4049), (4050, 4050), (4051, 4519), (4520, 4520), (4521, 5057), (5058, 5058), (5059, 5675), (5676, 5676), (5677, 6388), (6389, 6389), (6390, 7211), (7212, 7212), (7213, 8166), (8167, 8167), (8168, 9278), (9279, 9279), (9280, 10578), (10579, 10579), (10580, 12102), (12103, 12103), (12104, 13897), (13898, 13898), (13899, 16019), (16020, 16020), (16021, 18540), (18541, 18541), (18542, 21547), (21548, 21548), (21549, 25151), (25152, 25152), (25153, 29492), (29493, 29493), (29494, 34747), (34748, 34748), (34749, 41142), (41143, 41143), (41144, 48967), (48968, 48968), (48969, 58599), (58600, 58600), (58601, 70526), (70527, 70527), (70528, 85390), (85391, 85391), (85392, 104037), (104038, 104038), (104039, 127592), (127593, 127593), (127594, 157568), (157569, 157569), (157570, 196006), (196007, 196007), (196008, 245697), (245698, 310479), (310480, 310480), (310481, 395696)] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma chunk_12_ok :
    checkRange 395697 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770573 [(395697, 508851), (508852, 508852), (508853, 660606), (660607, 660607), (660608, 866271), (866272, 866272), (866273, 1148104), (1148105, 1148105), (1148106, 1538869), (1538870, 1538870), (1538871, 2087443), (2087444, 2087444), (2087445, 2867773), (2867774, 2867774), (2867775, 3993414), (3993415, 3993415), (3993416, 5641518), (5641519, 5641519), (5641520, 8093132), (8093133, 8093133), (8093134, 11802143), (11802144, 11802144), (11802145, 17515632), (17515633, 17515633), (17515634, 26488400), (26488401, 26488401), (26488402, 40874087), (40874088, 40874088), (40874089, 64455507), (64455508, 64455508), (64455509, 104043795), (104043796, 104043796), (104043797, 172233412), (172233413, 172233413), (172233414, 292988868), (292988869, 292988869), (292988870, 513337952), (513337953, 513337953), (513337954, 928694554), (928694555, 928694555), (928694556, 1739753386), (1739753387, 1739753387), (1739753388, 3385513813), (3385513814, 3385513814), (3385513815, 6868035732), (6868035733, 6868035733), (6868035734, 14583453122), (14583453123, 14583453123), (14583453124, 32560423792), (32560423793, 32560423793), (32560423794, 76838158306), (76838158307, 76838158307), (76838158308, 192796268243), (192796268244, 192796268244), (192796268245, 517862541348), (517862541349, 517862541349), (517862541350, 1500856901025), (1500856901026, 1500856901026), (1500856901027, 4736243887165), (4736243887166, 16448263698830), (16448263698831, 16448263698831), (16448263698832, 63653492364945), (63653492364946, 63653492364946), (63653492364947, 278581250311393), (278581250311394, 278581250311394), (278581250311395, 1403270826604268), (1403270826604269, 1403270826604269), (1403270826604270, 8309025104300481), (8309025104300482, 8309025104300482), (8309025104300483, 59328697160801684), (59328697160801685, 59328697160801685), (59328697160801686, 527031708714899353), (527031708714899354, 527031708714899354), (527031708714899355, 6053483695536557847), (6053483695536557848, 6053483695536557848), (6053483695536557849, 94339829674020804546), (94339829674020804547, 94339829674020804547), (94339829674020804548, 2120362395216054110796), (2120362395216054110797, 2120362395216054110797), (2120362395216054110798, 74340802098355740382677), (74340802098355740382678, 74340802098355740382678), (74340802098355740382679, 4505142874715799414016052), (4505142874715799414016053, 4505142874715799414016053), (4505142874715799414016054, 541090757412612771341240632), (541090757412612771341240633, 541090757412612771341240633), (541090757412612771341240634, 155215026050119888886512686999), (155215026050119888886512687000, 155215026050119888886512687000), (155215026050119888886512687001, 138079796367791296889480122189049), (138079796367791296889480122189050, 138079796367791296889480122189050), (138079796367791296889480122189051, 555524843981893040697819512800098694), (555524843981893040697819512800098695, 555524843981893040697819512800098695), (555524843981893040697819512800098696, 17800006925846512682262571757757443643814), (17800006925846512682262571757757443643815, 11053109713253786504756192837255615259983740040), (11053109713253786504756192837255615259983740041, 585558415514709925512097796623638663728179694262457318), (585558415514709925512097796623638663728179694262457319, 38132060329941421250840275406967873524904998081387076996886495724), (38132060329941421250840275406967873524904998081387076996886495725, 633680493120367637676929575268030424860460540938397438857824929477181274264797007), (633680493120367637676929575268030424860460540938397438857824929477181274264797008, 685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227068), (685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227069, 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770572)] = true := by
  decide +kernel

private lemma all_k_sound (k : ℕ) (hk : 2 ≤ k) (p : List Bool) :
    (evalPath p (rootT k)).2.2 ≠ A10 := by
  by_cases h0 : k < 5
  · exact checkRange_sound [(2, 2), (3, 3), (4, 4)] 2 5 (by decide) chunk_0_ok k hk h0 p
  by_cases h1 : k < 12
  · exact checkRange_sound [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11)] 5 12 (by decide) chunk_1_ok k (by omega) h1 p
  by_cases h2 : k < 23
  · exact checkRange_sound [(12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22)] 12 23 (by decide) chunk_2_ok k (by omega) h2 p
  by_cases h3 : k < 38
  · exact checkRange_sound [(23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (37, 37)] 23 38 (by decide) chunk_3_ok k (by omega) h3 p
  by_cases h4 : k < 57
  · exact checkRange_sound [(38, 38), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (49, 49), (50, 50), (51, 51), (52, 52), (53, 53), (54, 54), (55, 55), (56, 56)] 38 57 (by decide) chunk_4_ok k (by omega) h4 p
  by_cases h5 : k < 78
  · exact checkRange_sound [(57, 57), (58, 58), (59, 59), (60, 60), (61, 61), (62, 62), (63, 63), (64, 64), (65, 65), (66, 67), (68, 68), (69, 69), (70, 70), (71, 71), (72, 72), (73, 74), (75, 75), (76, 76), (77, 77)] 57 78 (by decide) chunk_5_ok k (by omega) h5 p
  by_cases h6 : k < 104
  · exact checkRange_sound [(78, 79), (80, 80), (81, 82), (83, 83), (84, 85), (86, 86), (87, 88), (89, 89), (90, 91), (92, 92), (93, 95), (96, 96), (97, 98), (99, 99), (100, 102), (103, 103)] 78 104 (by decide) chunk_6_ok k (by omega) h6 p
  by_cases h7 : k < 150
  · exact checkRange_sound [(104, 106), (107, 107), (108, 111), (112, 112), (113, 115), (116, 116), (117, 120), (121, 121), (122, 125), (126, 126), (127, 130), (131, 131), (132, 136), (137, 137), (138, 142), (143, 143), (144, 148), (149, 149)] 104 150 (by decide) chunk_7_ok k (by omega) h7 p
  by_cases h8 : k < 253
  · exact checkRange_sound [(150, 155), (156, 156), (157, 162), (163, 163), (164, 170), (171, 171), (172, 178), (179, 179), (180, 186), (187, 187), (188, 195), (196, 196), (197, 205), (206, 206), (207, 216), (217, 227), (228, 228), (229, 238), (239, 239), (240, 251), (252, 252)] 150 253 (by decide) chunk_8_ok k (by omega) h8 p
  by_cases h9 : k < 574
  · exact checkRange_sound [(253, 265), (266, 266), (267, 279), (280, 280), (281, 295), (296, 296), (297, 312), (313, 313), (314, 330), (331, 331), (332, 349), (350, 350), (351, 370), (371, 371), (372, 393), (394, 417), (418, 418), (419, 443), (444, 444), (445, 472), (473, 473), (474, 503), (504, 504), (505, 537), (538, 538), (539, 573)] 253 574 (by decide) chunk_9_ok k (by omega) h9 p
  by_cases h10 : k < 2429
  · exact checkRange_sound [(574, 574), (575, 613), (614, 614), (615, 657), (658, 658), (659, 704), (705, 705), (706, 756), (757, 757), (758, 813), (814, 814), (815, 876), (877, 877), (878, 944), (945, 945), (946, 1020), (1021, 1021), (1022, 1104), (1105, 1105), (1106, 1196), (1197, 1197), (1198, 1298), (1299, 1299), (1300, 1412), (1413, 1413), (1414, 1538), (1539, 1539), (1540, 1678), (1679, 1679), (1680, 1835), (1836, 1836), (1837, 2010), (2011, 2011), (2012, 2207), (2208, 2208), (2209, 2428)] 574 2429 (by decide) chunk_10_ok k (by omega) h10 p
  by_cases h11 : k < 395697
  · exact checkRange_sound [(2429, 2429), (2430, 2677), (2678, 2678), (2679, 2958), (2959, 2959), (2960, 3276), (3277, 3277), (3278, 3638), (3639, 3639), (3640, 4049), (4050, 4050), (4051, 4519), (4520, 4520), (4521, 5057), (5058, 5058), (5059, 5675), (5676, 5676), (5677, 6388), (6389, 6389), (6390, 7211), (7212, 7212), (7213, 8166), (8167, 8167), (8168, 9278), (9279, 9279), (9280, 10578), (10579, 10579), (10580, 12102), (12103, 12103), (12104, 13897), (13898, 13898), (13899, 16019), (16020, 16020), (16021, 18540), (18541, 18541), (18542, 21547), (21548, 21548), (21549, 25151), (25152, 25152), (25153, 29492), (29493, 29493), (29494, 34747), (34748, 34748), (34749, 41142), (41143, 41143), (41144, 48967), (48968, 48968), (48969, 58599), (58600, 58600), (58601, 70526), (70527, 70527), (70528, 85390), (85391, 85391), (85392, 104037), (104038, 104038), (104039, 127592), (127593, 127593), (127594, 157568), (157569, 157569), (157570, 196006), (196007, 196007), (196008, 245697), (245698, 310479), (310480, 310480), (310481, 395696)] 2429 395697 (by decide) chunk_11_ok k (by omega) h11 p
  by_cases h12 : k < 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770573
  · exact checkRange_sound [(395697, 508851), (508852, 508852), (508853, 660606), (660607, 660607), (660608, 866271), (866272, 866272), (866273, 1148104), (1148105, 1148105), (1148106, 1538869), (1538870, 1538870), (1538871, 2087443), (2087444, 2087444), (2087445, 2867773), (2867774, 2867774), (2867775, 3993414), (3993415, 3993415), (3993416, 5641518), (5641519, 5641519), (5641520, 8093132), (8093133, 8093133), (8093134, 11802143), (11802144, 11802144), (11802145, 17515632), (17515633, 17515633), (17515634, 26488400), (26488401, 26488401), (26488402, 40874087), (40874088, 40874088), (40874089, 64455507), (64455508, 64455508), (64455509, 104043795), (104043796, 104043796), (104043797, 172233412), (172233413, 172233413), (172233414, 292988868), (292988869, 292988869), (292988870, 513337952), (513337953, 513337953), (513337954, 928694554), (928694555, 928694555), (928694556, 1739753386), (1739753387, 1739753387), (1739753388, 3385513813), (3385513814, 3385513814), (3385513815, 6868035732), (6868035733, 6868035733), (6868035734, 14583453122), (14583453123, 14583453123), (14583453124, 32560423792), (32560423793, 32560423793), (32560423794, 76838158306), (76838158307, 76838158307), (76838158308, 192796268243), (192796268244, 192796268244), (192796268245, 517862541348), (517862541349, 517862541349), (517862541350, 1500856901025), (1500856901026, 1500856901026), (1500856901027, 4736243887165), (4736243887166, 16448263698830), (16448263698831, 16448263698831), (16448263698832, 63653492364945), (63653492364946, 63653492364946), (63653492364947, 278581250311393), (278581250311394, 278581250311394), (278581250311395, 1403270826604268), (1403270826604269, 1403270826604269), (1403270826604270, 8309025104300481), (8309025104300482, 8309025104300482), (8309025104300483, 59328697160801684), (59328697160801685, 59328697160801685), (59328697160801686, 527031708714899353), (527031708714899354, 527031708714899354), (527031708714899355, 6053483695536557847), (6053483695536557848, 6053483695536557848), (6053483695536557849, 94339829674020804546), (94339829674020804547, 94339829674020804547), (94339829674020804548, 2120362395216054110796), (2120362395216054110797, 2120362395216054110797), (2120362395216054110798, 74340802098355740382677), (74340802098355740382678, 74340802098355740382678), (74340802098355740382679, 4505142874715799414016052), (4505142874715799414016053, 4505142874715799414016053), (4505142874715799414016054, 541090757412612771341240632), (541090757412612771341240633, 541090757412612771341240633), (541090757412612771341240634, 155215026050119888886512686999), (155215026050119888886512687000, 155215026050119888886512687000), (155215026050119888886512687001, 138079796367791296889480122189049), (138079796367791296889480122189050, 138079796367791296889480122189050), (138079796367791296889480122189051, 555524843981893040697819512800098694), (555524843981893040697819512800098695, 555524843981893040697819512800098695), (555524843981893040697819512800098696, 17800006925846512682262571757757443643814), (17800006925846512682262571757757443643815, 11053109713253786504756192837255615259983740040), (11053109713253786504756192837255615259983740041, 585558415514709925512097796623638663728179694262457318), (585558415514709925512097796623638663728179694262457319, 38132060329941421250840275406967873524904998081387076996886495724), (38132060329941421250840275406967873524904998081387076996886495725, 633680493120367637676929575268030424860460540938397438857824929477181274264797007), (633680493120367637676929575268030424860460540938397438857824929477181274264797008, 685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227068), (685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227069, 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770572)] 395697 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770573 (by decide) chunk_12_ok k (by omega) h12 p
  exact high_k_sound (by unfold TOP; omega) p

theorem main_proof : OMA.R_oeis_a144743_R1_H2_R1.H1 := by
  intro c hc hb hEx
  rcases hEx with ⟨s, hs⟩
  rw [a10_eq] at hb hs
  have hA8 : 8 ≤ A10 := by decide +kernel
  set cN : ℕ := c.toNat with hcNdef
  have hcN_eq : (cN : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hcN2 : 2 ≤ cN := by omega
  have hbN : 2 * cN ^ 2 ≤ A10 := by
    have : (2 * cN ^ 2 : ℤ) ≤ (A10 : ℤ) := by
      rw [← hcN_eq] at hb
      exact_mod_cast hb
    exact_mod_cast this
  set sN : ℕ := s.natAbs with hsNdef
  have hsN_sq : (sN : ℤ) ^ 2 = s ^ 2 := Int.natAbs_sq s
  have hsEq : (sN : ℤ) ^ 2 = ((A10 : ℤ) ^ 2 - 1) * ((cN : ℤ) ^ 2 - 1) + 1 := by
    rw [hsN_sq, hs, ← hcN_eq]
  have hs_lt : sN < A10 * cN := by
    have hdiff : ((A10 : ℤ) * (cN : ℤ)) ^ 2 - (sN : ℤ) ^ 2 = (A10 : ℤ) ^ 2 + (cN : ℤ) ^ 2 - 2 := by linarith
    have hpos : (0 : ℤ) < ((A10 : ℤ) * (cN : ℤ)) ^ 2 - (sN : ℤ) ^ 2 := by nlinarith
    have hnn1 : (0 : ℤ) ≤ (A10 : ℤ) * (cN : ℤ) := by positivity
    have hnn2 : (0 : ℤ) ≤ (sN : ℤ) := by positivity
    have hltZ : (sN : ℤ) < (A10 : ℤ) * (cN : ℤ) := by nlinarith
    exact_mod_cast hltZ
  set w : ℕ := A10 * cN - sN with hwdef
  have hwZ : (w : ℤ) = (A10 : ℤ) * (cN : ℤ) - (sN : ℤ) := by
    rw [hwdef]
    have : sN ≤ A10 * cN := le_of_lt hs_lt
    omega
  have hcubic : (w : ℤ) ^ 2 + (cN : ℤ) ^ 2 + (A10 : ℤ) ^ 2 = 2 * (w : ℤ) * (cN : ℤ) * (A10 : ℤ) + 2 := by
    have hsZ : (sN : ℤ) = (A10 : ℤ) * (cN : ℤ) - (w : ℤ) := by linarith
    rw [hsZ] at hsEq
    linarith
  have hcN_lt_A : cN < A10 := by nlinarith
  have hw_ge2 : 2 ≤ w := by
    have hw_ge1 : 1 ≤ w := by omega
    by_contra hlt2
    have hw1 : w = 1 := by omega
    rw [hw1] at hcubic
    push_cast at hcubic
    have hsq : ((A10 : ℤ) - (cN : ℤ)) ^ 2 = 1 := by linarith
    have hgap : (cN : ℤ) + 2 ≤ (A10 : ℤ) := by nlinarith
    nlinarith
  have hw_lt_A : w < A10 := by
    by_contra hge
    have hle : (A10 : ℤ) ≤ (w : ℤ) := by exact_mod_cast (Nat.le_of_not_lt hge)
    have hsle : (sN : ℤ) ≤ (A10 : ℤ) * ((cN : ℤ) - 1) := by linarith
    have hssq : (sN : ℤ) ^ 2 ≤ ((A10 : ℤ) * ((cN : ℤ) - 1)) ^ 2 := by nlinarith
    have hcZ : (2 : ℤ) ≤ (cN : ℤ) := by exact_mod_cast hcN2
    have hAZ : (cN : ℤ) < (A10 : ℤ) := by exact_mod_cast hcN_lt_A
    nlinarith
  have hTrip : IsTriple (min w cN) (max w cN) A10 := by
    refine ⟨le_min hw_ge2 hcN2, min_le_max, max_le (le_of_lt hw_lt_A) (le_of_lt hcN_lt_A), ?_⟩
    rcases le_total w cN with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hcubic
    · rw [min_eq_right h, max_eq_left h]; linarith
  obtain ⟨k, hk, p, hp⟩ := vieta_descent A10 (min w cN) (max w cN) hTrip
  have hne := all_k_sound k hk p
  rw [hp] at hne
  exact hne rfl

end OMA.A144743H1

theorem OMA.solution : OMA.R_oeis_a144743_R1_H2_R1.H1 := OMA.A144743H1.main_proof
