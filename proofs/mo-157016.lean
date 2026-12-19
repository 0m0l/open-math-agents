import OMAStatements.S_mo_157016

namespace OMA.S_mo_157016

noncomputable section

private abbrev sq := Complex.normSq

private inductive Site
  | low | mid | high
  deriving DecidableEq

private inductive Joint
  | frame (i : Fin 4) (j : Site)
  | slide (i : Fin 3) (large : Bool) (j : Site)
  | pen
  deriving DecidableEq

open Joint Site

private instance : Finite Site := by
  let f : Site → Fin 3
    | low => 0
    | mid => 1
    | high => 2
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> first | rfl | norm_num [f, Fin.ext_iff] at h)

private instance : Finite Joint := by
  let f : Joint → (Fin 4 × Site) ⊕ ((Fin 3 × Bool × Site) ⊕ Unit)
    | frame i j => Sum.inl (i, j)
    | slide i b j => Sum.inr (Sum.inl (i, b, j))
    | pen => Sum.inr (Sum.inr ())
  apply Finite.of_injective f
  intro a b h
  cases a <;> cases b <;> simp_all [f]

private def coordinate : Site → ℝ
  | low => 3
  | mid => 4
  | high => 5

private def radius (large : Bool) : ℝ := if large then 5 else 4

private abbrev Bar := Joint × Joint × ℝ

private def carriage (i : Fin 3) (large : Bool) : List Bar :=
  let a := frame i.castSucc
  let x := slide i large
  let y := frame i.succ (if large then high else mid)
  [(x mid, a mid, radius large), (x low, a low, radius large),
   (x high, a high, radius large), (x high, x mid, 1),
   (x low, x mid, 1), (x low, x high, 2),
   (y, x mid, 4), (y, x high, 5)]

private def stage (i : Fin 3) : List Bar :=
  carriage i false ++ carriage i true ++
  [(slide i true mid, slide i false mid, 1),
   (frame i.succ low, frame i.succ mid, 1),
   (frame i.succ low, frame i.succ high, 2)]

private def stylus : List Bar :=
  [(pen, frame 3 mid, 3), (pen, frame 3 high, 4)]

private def bars (u v : Joint) (r : ℝ) : Prop :=
  (∃ i, (u, v, r) ∈ stage i) ∨ (u, v, r) ∈ stylus

private def pins (v : Joint) (z : ℂ) : Prop :=
  ∃ j, v = frame 0 j ∧ z = ↑(coordinate j)

private def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private def basis (t : ℝ) (i : ℕ) : ℂ := rot ((i : ℝ) * (t / 3))

private def motion (t : ℝ) : Joint → ℂ
  | frame i j => ↑(coordinate j) * basis t i
  | slide i large j => ↑(coordinate j) * basis t i + ↑(radius large) * basis t (i.val + 1)
  | pen => basis t 3

private theorem line (u x : ℂ) (c : ℝ) (hu : sq u = 1)
    (hx : sq x = c ^ 2) (hd : sq (x - u) = (c - 1) ^ 2) :
    x = (c : ℂ) * u := by
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  simp only [sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add] at *
  linear_combination (1 - c) * hx + c * hd + (c ^ 2 - c) * hu

private theorem translate (a u x lo hi y : ℂ) (r : ℝ)
    (hu : sq u = 1)
    (hx : sq (x - a) = r ^ 2)
    (hl : sq (lo - (a - u)) = r ^ 2) (hh : sq (hi - (a + u)) = r ^ 2)
    (hhi : sq (hi - x) = 1) (hlo : sq (lo - x) = 1)
    (hspan : sq (lo - hi) = 4)
    (hy : sq (y - x) = 16) (hyh : sq (y - hi) = 25) :
    y = x - 4 * u := by
  have hmirror := line (hi - x) (lo - x) (-1) hhi (by simpa using hlo)
    (by rw [show lo - x - (hi - x) = lo - hi by ring]; norm_num; exact hspan)
  have hlo' : lo = 2 * x - hi := by push_cast at hmirror; linear_combination hmirror
  have hh' : hi - x = u := by
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    rw [hlo'] at hl
    have htwo : (2 : ℂ) = ↑(2 : ℝ) := by norm_num
    rw [htwo] at hl
    simp only [sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add] at *
    linear_combination (hl + hh) / 2 - hx
  have hy' := line u (y - x) (-4) hu (by norm_num; exact hy) (by
    rw [← hh', show y - x - (hi - x) = y - hi by ring]
    norm_num
    exact hyh)
  push_cast at hy'
  linear_combination hy'

private theorem castSucc_val (i : Fin 3) : (i.castSucc : Fin 4).val = i.val := rfl
private theorem succ_val (i : Fin 3) : (i.succ : Fin 4).val = i.val + 1 := rfl

set_option maxHeartbeats 1500000 in
private theorem stage_constraint {p : Joint → ℂ}
    (hp : ∀ u v r, bars u v r → sq (p u - p v) = r ^ 2)
    (i : Fin 3) (u : ℂ)
    (hu : sq u = 1)
    (ha : p (frame i.castSucc mid) = 4 * u)
    (hl : p (frame i.castSucc low) = 3 * u)
    (hh : p (frame i.castSucc high) = 5 * u) :
    ∃ w : ℂ, sq w = 1 ∧ p (frame i.succ mid) = 4 * w ∧
      p (frame i.succ low) = 3 * w ∧ p (frame i.succ high) = 5 * w := by
  have edge {v w r} (h : (v, w, r) ∈ stage i) :=
    hp v w r (Or.inl ⟨i, h⟩)
  let a := p (frame i.castSucc mid)
  let x := p (slide i false mid)
  let X := p (slide i true mid)
  let w := X - x
  have hw : sq w = 1 := by
    have h := edge (v := slide i true mid) (w := slide i false mid) (r := 1) (by simp [stage])
    simpa [w, X, x] using h
  have attach (large : Bool) :
      p (frame i.succ (if large then high else mid)) = p (slide i large mid) - 4 * u := by
    have lowpos : p (frame i.castSucc low) = a - u := by dsimp [a]; rw [hl, ha]; ring
    have highpos : p (frame i.castSucc high) = a + u := by dsimp [a]; rw [hh, ha]; ring
    apply translate a u _ (p (slide i large low)) (p (slide i large high))
      _ (radius large) hu
    all_goals
      first
      | simpa [a] using edge (v := slide i large mid) (w := frame i.castSucc mid)
          (r := radius large) (by cases large <;> simp [stage, carriage])
      | simpa only [← lowpos] using edge (v := slide i large low) (w := frame i.castSucc low)
          (r := radius large) (by cases large <;> simp [stage, carriage])
      | simpa only [← highpos] using edge (v := slide i large high) (w := frame i.castSucc high)
          (r := radius large) (by cases large <;> simp [stage, carriage])
      | simpa using edge (v := slide i large high) (w := slide i large mid)
          (r := 1) (by cases large <;> simp [stage, carriage])
      | simpa using edge (v := slide i large low) (w := slide i large mid)
          (r := 1) (by cases large <;> simp [stage, carriage])
      | have he := edge (v := slide i large low) (w := slide i large high)
          (r := 2) (by cases large <;> simp [stage, carriage])
        norm_num at he
        exact he
      | have he := edge (v := frame i.succ (if large then high else mid)) (w := slide i large mid)
          (r := 4) (by cases large <;> simp [stage, carriage])
        norm_num at he
        exact he
      | have he := edge (v := frame i.succ (if large then high else mid)) (w := slide i large high)
          (r := 5) (by cases large <;> simp [stage, carriage])
        norm_num at he
        exact he
  have hx : sq (a - x) = 16 := by
    rw [show a - x = -(x - a) by ring, Complex.normSq_neg]
    have he := edge (v := slide i false mid) (w := frame i.castSucc mid)
      (r := 4) (by simp [stage, carriage, radius])
    norm_num at he
    exact he
  have hX : sq (a - X) = 25 := by
    rw [show a - X = -(X - a) by ring, Complex.normSq_neg]
    have he := edge (v := slide i true mid) (w := frame i.castSucc mid)
      (r := 5) (by simp [stage, carriage, radius])
    norm_num at he
    exact he
  have hco := line w (a - x) (-4) hw (by norm_num; exact hx) (by
    rw [show a - x - w = a - X by dsimp [w]; ring]
    norm_num
    exact hX)
  have hm : p (frame i.succ mid) = 4 * w := by
    have ht : p (frame i.succ mid) = x - 4 * u := attach false
    have ha' : a = 4 * u := ha
    push_cast at hco
    linear_combination ht + ha' - hco
  have hp' : p (frame i.succ high) = 5 * w := by
    have ht : p (frame i.succ high) = X - 4 * u := attach true
    have ht' : p (frame i.succ mid) = x - 4 * u := attach false
    dsimp [w] at hm ⊢
    linear_combination ht - ht' + hm
  have hlow := line w (p (frame i.succ low) - p (frame i.succ mid)) (-1) hw
    (by simpa using edge (v := frame i.succ low) (w := frame i.succ mid) (r := 1) (by simp [stage]))
    (by
      rw [show p (frame i.succ low) - p (frame i.succ mid) - w =
        p (frame i.succ low) - p (frame i.succ high) by rw [hm, hp']; ring]
      have he := edge (v := frame i.succ low) (w := frame i.succ high) (r := 2) (by simp [stage])
      norm_num at he ⊢
      exact he)
  push_cast at hlow
  exact ⟨w, hw, hm, by linear_combination hlow + hm, hp'⟩

private theorem constrained {p : Joint → ℂ} (h : Realizes bars pins p) :
    sq (p pen) = 1 := by
  have base (j : Site) := h.1 (frame 0 j) _ ⟨j, rfl, rfl⟩
  have h0 := stage_constraint h.2 0 1 (by norm_num [sq]) (by simpa [coordinate] using base mid)
    (by simpa [coordinate] using base low) (by simpa [coordinate] using base high)
  obtain ⟨u, hu, hm, hl, hh⟩ := h0
  obtain ⟨v, hv, vm, vl, vh⟩ := stage_constraint h.2 1 u hu hm hl hh
  obtain ⟨w, hw, wm, wl, wh⟩ := stage_constraint h.2 2 v hv vm vl vh
  have wm' : p (frame 3 mid) = 4 * w := wm
  have wh' : p (frame 3 high) = 5 * w := wh
  have hp := line w (p pen - p (frame 3 mid)) (-3) hw
    (by simpa using h.2 pen (frame 3 mid) 3 (Or.inr (by simp [stylus])))
    (by
      rw [show p pen - p (frame 3 mid) - w = p pen - p (frame 3 high) by rw [wm', wh']; ring]
      have he := h.2 pen (frame 3 high) 4 (Or.inr (by simp [stylus]))
      norm_num at he ⊢
      exact he)
  push_cast at hp
  have : p pen = w := by linear_combination hp + wm'
  rwa [this]

private theorem norm_rot (t : ℝ) : ‖rot t‖ = 1 := by
  simp [rot, Complex.norm_exp, Complex.mul_re]

private theorem sq_basis (t : ℝ) (i : ℕ) : sq (basis t i) = 1 := by
  rw [← Complex.sq_norm, basis, norm_rot, one_pow]

private theorem basis_step (t : ℝ) (i : ℕ) :
    basis t (i + 1) = basis t i * rot (t / 3) := by
  unfold basis rot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem turn_bound {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    1 / 2 ≤ (rot (t / 3)).re := by
  have hπ := Real.pi_pos
  have ha : |t / 3| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t / 3))
    (by linarith : Real.pi / 3 ≤ Real.pi) ha
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  simpa only [rot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using h

private theorem safe (w x y : ℂ) (hw : sq w = 1)
    (hx : 1 ≤ x.re) (hy : 1 ≤ y.re) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ sq ((↑(1 - s) : ℂ) * (w * x) + (↑s : ℂ) * (w * y)) := by
  rw [show (↑(1 - s) : ℂ) * (w * x) + (↑s : ℂ) * (w * y) =
    w * ((↑(1 - s) : ℂ) * x + (↑s : ℂ) * y) by ring,
    Complex.normSq_mul, hw, one_mul]
  have hr : 1 ≤ (1 - s) * x.re + s * y.re := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx),
      mul_nonneg hs.1 (sub_nonneg.mpr hy)]
  simp only [sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ (1 - s) * x.re + s * y.re + 1),
    sq_nonneg ((1 - s) * x.im + s * y.im)]

set_option maxHeartbeats 1500000 in
private theorem legal (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    {u v r} (hb : bars u v r) :
    0 < r ∧ sq (motion t u - motion t v) = r ^ 2 ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ sq ((↑(1 - s) : ℂ) * motion t u + (↑s : ℂ) * motion t v) := by
  rcases hb with ⟨i, hb⟩ | hb
  · let w := basis t i
    let d := rot (t / 3)
    have hstep : basis t (i.val + 1) = w * d := basis_step t i
    have hw : sq w = 1 := sq_basis t i
    have hd : sq d = 1 := by rw [← Complex.sq_norm, show d = rot (t / 3) from rfl, norm_rot, one_pow]
    have hc : 1 / 2 ≤ d.re := turn_bound ht
    have curr (c : ℂ) : c * basis t i = w * c := mul_comm _ _
    have next (c : ℂ) : c * basis t (i.val + 1) = w * (c * d) := by rw [hstep]; ring
    have sliding (c b : ℂ) :
        c * basis t i + b * basis t (i.val + 1) = w * (c + b * d) := by rw [curr, next, mul_add]
    simp [stage, carriage, radius] at hb
    rcases hb with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    all_goals
      simp only [motion, castSucc_val, succ_val, sliding]
      simp only [curr, next, coordinate, radius, Bool.false_eq_true, if_false, if_true]
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [← mul_sub, Complex.normSq_mul, hw, one_mul]
        simp only [sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
          zero_mul, mul_zero, sub_zero, add_zero, zero_add] at *
        norm_num at hd ⊢ <;> nlinarith only [hd]
      · refine safe w _ _ hw ?_ ?_
        all_goals simp only [sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
          zero_mul, mul_zero, sub_zero, add_zero, zero_add] at * <;> norm_num <;> linarith only [hc]
  · let w := basis t 3
    have hw : sq w = 1 := sq_basis t 3
    have stylus_sq (c : ℝ) : sq (w - (↑c : ℂ) * w) = (c - 1) ^ 2 := by
      rw [show w - (↑c : ℂ) * w = w * (↑(1 - c) : ℂ) by push_cast; ring,
        Complex.normSq_mul, hw, one_mul]
      simp only [sq, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      ring
    have stylus_safe (c : ℝ) (hc : 1 ≤ c) :
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ sq ((↑(1 - s) : ℂ) * w + (↑s : ℂ) * ((↑c : ℂ) * w)) := by
      simpa only [mul_one, mul_comm w (↑c : ℂ)] using
        safe w 1 (↑c : ℂ) hw (by simp) (by simpa using hc)
    simp [stylus] at hb
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by norm_num, by have h := stylus_sq 4; norm_num at h ⊢; exact h,
        stylus_safe 4 (by norm_num)⟩
    · exact ⟨by norm_num, by have h := stylus_sq 5; norm_num at h ⊢; exact h,
        stylus_safe 5 (by norm_num)⟩

private theorem connected :
    Relation.ReflTransGen (fun u v => ∃ r, bars u v r ∨ bars v u r)
      (frame 0 mid) pen := by
  have step (i : Fin 3) : Relation.ReflTransGen (fun u v => ∃ r, bars u v r ∨ bars v u r)
      (frame i.castSucc mid) (frame i.succ mid) := by
    apply Relation.ReflTransGen.tail (b := slide i false mid)
    · exact Relation.ReflTransGen.single ⟨4, Or.inr (Or.inl ⟨i, by simp [stage, carriage, radius]⟩)⟩
    · exact ⟨4, Or.inr (Or.inl ⟨i, by simp [stage, carriage, radius]⟩)⟩
  apply Relation.ReflTransGen.tail (b := frame 3 mid)
  · exact (step 0).trans ((step 1).trans (step 2))
  · exact ⟨3, Or.inr (Or.inr (by simp [stylus]))⟩

end

end OMA.S_mo_157016

open OMA.S_mo_157016
open Joint Site

/-- Three identical stages add their rotations. Each stage has two translating
carriages whose bars force the next frame to rotate about the same virtual center. -/
theorem OMA.solution : type_of% @OMA.S_mo_157016.main := by
  refine ⟨Joint, inferInstance, bars, pins, pen, motion, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v r hb
    exact (legal 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ hb).1
  · exact ⟨frame 0 mid, 4, ⟨mid, rfl, rfl⟩, connected⟩
  · intro v
    cases v <;> simp only [motion, basis, rot] <;> fun_prop
  · intro t ht
    refine ⟨⟨?_, fun u v r h => (legal t ht h).2.1⟩, fun u v r h => (legal t ht h).2.2⟩
    intro v z h
    obtain ⟨j, rfl, rfl⟩ := h
    simp [motion, basis, rot]
  · exact fun _ h => constrained h
  · intro z hz
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have hn : ‖z‖ = 1 := by
      have h := Complex.sq_norm z
      rw [hz] at h
      nlinarith [norm_nonneg z]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hn] at h
    simpa [motion, basis, rot, show (3 : ℝ) * (z.arg / 3) = z.arg by ring] using h

