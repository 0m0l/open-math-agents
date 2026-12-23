import OMAStatements.S_mo_417600

-- MathOverflow 417600. Crossbars and stems in a packing of thin pentagons.
namespace OMA.S_mo_417600

variable {t : ℝ}

private lemma bar (ht : 0 < t) (x : ℝ) (hx : |x| < 5) : pent t x 0 := by
  refine ⟨by linarith, Or.inl ?_⟩
  nlinarith [mul_lt_mul_of_pos_left hx ht]

private lemma stem (ht : 0 < t) (ht' : t < 1) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 3) :
    pent t 0 y := by
  refine ⟨by linarith, Or.inr ?_⟩
  rw [abs_zero, mul_zero, zero_add]
  nlinarith [mul_lt_mul_of_pos_left (show y + t/4 < 8 by linarith) ht]

private def near (a b : Pose) := (a.x - b.x)^2 + (a.y - b.y)^2 < 2

private lemma swap_near {a b : Pose} (h : near a b) : near b a := by
  unfold near at *
  linarith only [h]

private noncomputable def cs (a b : Pose) := a.u * b.u + a.v * b.v
private noncomputable def sn (a b : Pose) := a.u * b.v - a.v * b.u

private lemma circle (a b : Pose) : cs a b ^ 2 + sn a b ^ 2 = 1 := by
  unfold cs sn
  calc
    _ = (a.u ^ 2 + a.v ^ 2) * (b.u ^ 2 + b.v ^ 2) := by ring
    _ = 1 := by rw [a.unit, b.unit, one_mul]

private lemma small {a b : Pose} (h : near a b) :
    |b.ax a.x a.y| < 3 / 2 ∧ |b.tr a.x a.y| < 3 / 2 := by
  have hh : (b.ax a.x a.y)^2 + (b.tr a.x a.y)^2 < 2 := by
    calc
      _ = (b.u^2 + b.v^2) * ((a.x - b.x)^2 + (a.y - b.y)^2) := by
        unfold Pose.ax Pose.tr
        ring
      _ < 2 := by rw [b.unit, one_mul]; exact h
  constructor <;> apply abs_lt_of_sq_lt_sq _ (by norm_num)
  · nlinarith [sq_nonneg (b.tr a.x a.y)]
  · nlinarith [sq_nonneg (b.ax a.x a.y)]

private def meet (t : ℝ) (a b : Pose) : Prop :=
  ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y

private lemma into_bar {a b : Pose} (ht : 0 < t) (h : near a b)
    (x y : ℝ) (hxy : pent t x y) (hl : |x| + |y| ≤ 3)
    (hz : b.ax a.x a.y + sn a b * x + cs a b * y = 0) : meet t a b := by
  let X := a.x - a.v * x + a.u * y
  let Y := a.y + a.u * x + a.v * y
  refine ⟨X, Y, ?_, ?_⟩
  · have tx : a.tr X Y = x := by
      unfold Pose.tr X Y
      linear_combination x * a.unit
    have ay : a.ax X Y = y := by
      unfold Pose.ax X Y
      linear_combination y * a.unit
    unfold covers
    rwa [tx, ay]
  · have ay : b.ax X Y = 0 := by
      unfold Pose.ax X Y
      unfold Pose.ax sn cs at hz
      linarith only [hz]
    have tx : b.tr X Y = b.tr a.x a.y + cs a b * x - sn a b * y := by
      unfold Pose.tr X Y sn cs
      ring
    unfold covers
    rw [ay, tx]
    apply bar ht
    have hc : |cs a b| ≤ 1 := abs_le_of_sq_le_sq (by
      nlinarith [circle a b, sq_nonneg (sn a b)]) (by norm_num)
    have hs : |sn a b| ≤ 1 := abs_le_of_sq_le_sq (by
      nlinarith [circle a b, sq_nonneg (cs a b)]) (by norm_num)
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (abs_add_le ..) ?_
    rw [abs_neg, abs_mul]
    have h1 := abs_add_le (b.tr a.x a.y) (cs a b * x)
    rw [abs_mul] at h1
    linarith [(small h).2, mul_le_mul_of_nonneg_right hc (abs_nonneg x),
      mul_le_mul_of_nonneg_right hs (abs_nonneg y)]

-- A stem can reach the other crossbar when its base is behind that bar.
private lemma forward {a b : Pose} (ht : 0 < t) (ht' : t < 1) (h : near a b)
    (hc : 1 / 2 ≤ cs a b) (ha : b.ax a.x a.y ≤ 0) : meet t a b := by
  have hp : 0 < cs a b := by linarith
  let y := -b.ax a.x a.y / cs a b
  have hy : 0 ≤ y := div_nonneg (neg_nonneg.mpr ha) hp.le
  have hy' : y ≤ 3 := (div_le_iff₀ hp).mpr (by linarith [(abs_lt.mp (small h).1).1])
  apply into_bar ht h 0 y (stem ht ht' y hy hy')
  · rwa [abs_zero, zero_add, abs_of_nonneg hy]
  · unfold y
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hp.ne', add_neg_cancel]

-- Otherwise intersect the two crossbars, unless they are almost parallel.
private lemma local_angle {a b : Pose} (ht : 0 < t) (ht' : t < 1) (h : near a b)
    (hd : ¬ meet t a b) : cs a b < -(1 / 2) := by
  by_contra! hcos
  have htall : 3 * |sn a b| < |b.ax a.x a.y| := by
    by_contra! hh
    by_cases hz : sn a b = 0
    · rw [hz, abs_zero, mul_zero] at hh
      have ha := abs_nonpos_iff.mp hh
      exact hd (into_bar ht h 0 0 (bar ht 0 (by norm_num)) (by norm_num) (by simp [ha]))
    · let x := -b.ax a.x a.y / sn a b
      have hx : |x| ≤ 3 := by
        unfold x
        rw [abs_div, abs_neg]
        exact (div_le_iff₀ (abs_pos.mpr hz)).mpr hh
      apply hd
      apply into_bar ht h x 0 (bar ht x (by linarith))
      · rwa [abs_zero, add_zero]
      · unfold x
        rw [mul_div_cancel₀ _ hz, mul_zero]
        ring
  have hs : |sn a b| < 1 / 2 := by linarith [(small h).1]
  have hc : 1 / 2 ≤ cs a b := by
    have h2 := (sq_lt_sq.mpr (show |sn a b| < |(1 / 2 : ℝ)| by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]))
    nlinarith [circle a b]
  have ha : 0 < b.ax a.x a.y := lt_of_not_ge (fun hh => hd (forward ht ht' h hc hh))
  have hb : 0 < a.ax b.x b.y := by
    by_contra! hn
    have he : cs b a = cs a b := by unfold cs; ring
    obtain ⟨X,Y,H,K⟩ := forward ht ht' (swap_near h) (he.symm ▸ hc : 1 / 2 ≤ cs b a) hn
    exact hd ⟨X,Y,K,H⟩
  have hid : b.ax a.x a.y + cs a b * a.ax b.x b.y = -(sn a b * a.tr b.x b.y) := by
    unfold Pose.ax Pose.tr cs sn
    linear_combination (b.u * (b.x - a.x) + b.v * (b.y - a.y)) * a.unit
  have hn := le_abs_self (-(sn a b * a.tr b.x b.y))
  rw [abs_neg, abs_mul, ← hid] at hn
  rw [abs_of_pos ha] at htall
  nlinarith [mul_le_mul_of_nonneg_left (show |a.tr b.x b.y| ≤ 3 by
    linarith [(small (swap_near h)).2]) (abs_nonneg (sn a b)), mul_pos (by linarith : 0 < cs a b) hb]

private lemma close_coord {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : ⌊x⌋₊ = ⌊y⌋₊) :
    (x - y)^2 < 1 := by
  have hx' := Nat.lt_floor_add_one x
  have hy' := Nat.lt_floor_add_one y
  have lx := Nat.floor_le hx
  have ly := Nat.floor_le hy
  rw [hf] at hx' lx
  nlinarith [show 0 < (1 - (x - y)) * (1 + (x - y)) from
    mul_pos (by linarith) (by linarith)]

private lemma count_bound (ht : 0 < t) (I : Type) [Fintype I] (f : I → Pose)
    (n : ℕ) (h : fits (pent t) n f) (ht' : t < 1) :
    Fintype.card I ≤ 2 * n^2 := by
  classical
  have in_box (i : I) := h.1 i (f i).x (f i).y (by
    simpa [covers, Pose.ax, Pose.tr] using (bar ht 0 (by norm_num)))
  let cell (i : I) : Fin n × Fin n :=
    (⟨⌊(f i).x⌋₊, (Nat.floor_lt (in_box i).1).mpr (in_box i).2.1⟩,
     ⟨⌊(f i).y⌋₊, (Nat.floor_lt (in_box i).2.2.1).mpr (in_box i).2.2.2⟩)
  have pair (i j : I) (hij : i ≠ j) (he : cell i = cell j) :
      cs (f i) (f j) < -(1/2) := by
    apply local_angle ht ht'
    · have h1 := close_coord (in_box i).1 (in_box j).1
        (congrArg (fun z : Fin n × Fin n => z.1.val) he)
      have h2 := close_coord (in_box i).2.2.1 (in_box j).2.2.1
        (congrArg (fun z : Fin n × Fin n => z.2.val) he)
      unfold near
      linarith
    · rintro ⟨X,Y,H,K⟩
      exact h.2 i j hij X Y H K
  have bound (z : Fin n × Fin n) (_ : z ∈ Finset.univ) :
      (Finset.univ.filter (fun i => cell i = z)).card ≤ 2 := by
    by_contra! hbig
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hbig
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
    have ij := pair i j hij (hi.trans hj.symm)
    have ik := pair i k hik (hi.trans hk.symm)
    have jk := pair j k hjk (hj.trans hk.symm)
    unfold cs at ij ik jk
    nlinarith only [ij, ik, jk, (f i).unit, (f j).unit, (f k).unit,
      sq_nonneg ((f i).u + (f j).u + (f k).u), sq_nonneg ((f i).v + (f j).v + (f k).v)]
  have out := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (f := cell)
    (fun i _ => Finset.mem_univ (cell i)) 2 bound
  simpa [Fintype.card_prod, pow_two] using out

-- A square lattice of mesh 2B packs every shape in the open box of radius B.
private lemma grid (P : ℝ → ℝ → Prop) (A : ℝ) (B : ℕ) (hb : 0 < B)
    (hp : ∀ x y, P x y → |x| < B ∧ |y| < B) :
    rate P A (A / (2 * (B : ℝ)) ^ 2) := by
  intro M
  let m := M + 1
  let c (i : Fin m) : ℝ := (2 * (i.val : ℝ) + 1) * B
  let f (z : Fin m × Fin m) : Pose := ⟨c z.1, c z.2, 1, 0, by norm_num⟩
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have hpos : M < 2 * B * m := by
    have : 1 ≤ 2 * B := by omega
    exact lt_of_lt_of_le (Nat.lt_succ_self M) (by simpa [m] using Nat.mul_le_mul_right m this)
  refine ⟨2 * B * m, hpos, Fin m × Fin m, inferInstance, f, ?_, ?_⟩
  · have hh (i : Fin m × Fin m) (X Y : ℝ) (he : covers P (f i) X Y) :
        |X - c i.1| < B ∧ |Y - c i.2| < B := by
      simp only [covers, f, Pose.tr, Pose.ax, one_mul, zero_mul, sub_zero, add_zero] at he
      exact (hp _ _ he).symm
    have bounds (i : Fin m) (x : ℝ) (h : |x - c i| < B) :
        (2 * (i.val : ℝ)) * B < x ∧ x < (2 * (i.val : ℝ) + 2) * B := by
      rw [abs_lt] at h
      unfold c at h
      constructor <;> linarith
    have win (i : Fin m) (x : ℝ) (h : |x - c i| < B) :
        0 ≤ x ∧ x < ((2 * B * m : ℕ) : ℝ) := by
      have hh' := bounds i x h
      have hle : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      push_cast
      exact ⟨le_trans (by positivity) hh'.1.le, by linarith [mul_le_mul_of_nonneg_right hle hb'.le]⟩
    have order (i j : Fin m) (x : ℝ) (hi : |x - c i| < B) (hj : |x - c j| < B) :
        i ≤ j := by
      by_contra! hlt
      have hh' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hlt)
      linarith [(bounds i x hi).1, (bounds j x hj).2, mul_le_mul_of_nonneg_right hh' hb'.le]
    constructor
    · intro i X Y he
      exact ⟨(win _ _ (hh i X Y he).1).1, (win _ _ (hh i X Y he).1).2, win _ _ (hh i X Y he).2⟩
    · intro i j hij X Y hi hj
      obtain ⟨hi1,hi2⟩ := hh i X Y hi
      obtain ⟨hj1,hj2⟩ := hh j X Y hj
      exact hij (Prod.ext (le_antisymm (order _ _ X hi1 hj1) (order _ _ X hj1 hi1))
        (le_antisymm (order _ _ Y hi2 hj2) (order _ _ Y hj2 hi2)))
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    apply le_of_eq
    field_simp

private lemma pent_box (ht : 0 < t) (ht' : t < 1) :
    ∀ x y, pent t x y → |x| < ((16:ℕ) : ℝ) ∧ |y| < ((16:ℕ) : ℝ) := by
  rintro x y ⟨hy,hp⟩
  norm_num
  have hx := abs_nonneg x
  have hsum : t * (|x| + (y + t/4)) < 8 * t := by
    rcases hp with h|h
    · nlinarith [mul_pos (show 0 < 8 - 2*t by linarith) hy]
    · nlinarith [mul_nonneg (show 0 ≤ 8 - 2*t by linarith) hx]
  have hlt : |x| + (y + t/4) < 8 := lt_of_mul_lt_mul_left (by linarith : t * _ < t * 8) ht.le
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma upper (ht : 0 < t) (ht' : t < 1) (d : ℝ) (h : rate (pent t) (16*t) d) :
    d ≤ 32*t := by
  obtain ⟨n,hn,I,inst,f,hf,hd⟩ := h 0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : (Fintype.card I : ℝ) ≤ 2 * (n : ℝ)^2 := by
    exact_mod_cast count_bound ht I f n hf ht'
  apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
  linarith [mul_le_mul_of_nonneg_right hle ht.le]

end OMA.S_mo_417600
open OMA.S_mo_417600

theorem OMA.solution : type_of% @OMA.S_mo_417600.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht ht'
    refine ⟨fun I _ f n hf => count_bound ht I f n hf ht', ?_, upper ht ht'⟩
    have hh := grid (pent t) (16*t) 16 (by decide) (pent_box ht ht')
    convert hh using 1
    norm_num
    ring
  · intro ε he
    let t := min (ε / 64) (1 / 2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht' : t < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    refine ⟨t, ht, ht', fun d hd => lt_of_le_of_lt (upper ht ht' d hd) ?_⟩
    linarith [show t ≤ ε / 64 from min_le_left ..]
  · rintro P A ha ⟨B,hp⟩
    have hl (x y : ℝ) (h : P x y) : |x| < ((B+1:ℕ) : ℝ) ∧ |y| < ((B+1:ℕ) : ℝ) := by
      push_cast
      constructor <;> linarith [(hp _ _ h).1,(hp _ _ h).2]
    exact ⟨_, by positivity, grid P A (B+1) (by omega) hl⟩
