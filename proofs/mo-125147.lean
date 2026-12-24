import OMAStatements.S_mo_125147
open OMA.S_mo_125147
open scoped ContDiff
/- The examples have metric N⁻² times the Euclidean metric plus dF²,
where F is x plus a smooth step of height N in the sum of three cosines.
Two linked squares lie on opposite plateaus. A small quotient diameter
comes from moving along constant-height spirals. Either proposed
coordinate property would place the two squares in disjoint half-spaces
after changing coordinates, contradicting the square-root obstruction. -/
noncomputable section
abbrev P := ℝ × ℝ × ℝ
def lat (z : P) : Prop := (∃ i : ℤ, z.1 = i) ∧ (∃ i : ℤ, z.2.1 = i) ∧ (∃ i : ℤ, z.2.2 = i)
def wave (x : ℝ) := Real.cos (2 * Real.pi * x)
def height (H : ℝ → ℝ) (p : P) := p.1 + H (wave p.1 + wave p.2.1 + wave p.2.2)
def MonoSeg (f : ℝ → ℝ) := MonotoneOn f (Set.Icc 0 1) ∨ AntitoneOn f (Set.Icc 0 1)

open Set in
set_option maxHeartbeats 800000 in
private theorem link_no_root (r : ℝ × ℝ → ℂ)
    (hr : ContinuousOn r (Metric.sphere 0 (1/2)))
    (hsq : ∀ p ∈ Metric.sphere (0 : ℝ × ℝ) (1/2),
      r p ^ 2 = (p.1 : ℂ) - (p.2 : ℂ) * Complex.I) : False := by
  let S := Metric.sphere (0 : ℝ × ℝ) (1/2)
  have hn : ∀ p ∈ S, -p ∈ S := by
    intro p hp
    simpa [S, Metric.mem_sphere] using hp
  have hconn : IsPreconnected S :=
    isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [Module.finrank_prod])) _ _
  have hne : ∀ p ∈ S, r p ≠ 0 := by
    intro p hp hz
    have e := hsq p hp
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at e
    have x := congrArg Complex.re e
    have y := congrArg Complex.im e
    simp at x y
    have h0 : p = 0 := Prod.ext (by simpa using x.symm) (by simpa using y)
    norm_num [S, Metric.mem_sphere, h0] at hp
  have h : EqOn ((fun p => r (-p)) ^ 2) ((fun p => Complex.I * r p) ^ 2) S := by
    intro p hp
    simp only [Pi.pow_apply, mul_pow, Complex.I_sq, hsq p hp, hsq (-p) (hn p hp),
      Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    ring
  obtain ⟨p,hp⟩ : S.Nonempty := by
    refine ⟨(1/2, 0), ?_⟩
    norm_num [S, Metric.mem_sphere, Prod.norm_def]
  rcases hconn.eq_or_eq_neg_of_sq_eq (hr.comp continuous_neg.continuousOn (fun {x} hx => hn x hx))
      (continuousOn_const.mul hr) h (fun {p} hp => mul_ne_zero Complex.I_ne_zero (hne p hp)) with e|e
  all_goals
    have e1 := e hp
    have e2 := e (hn p hp)
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, neg_neg] at e1 e2
    rw [e1] at e2
    simp only [mul_neg, neg_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at e2
    exact hne p hp (CharZero.neg_eq_self_iff.mp e2.symm)

private theorem link_square {x y : ℝ} (h : max |x| |y| = 1/2) :
    -(1/2 : ℝ) ≤ x ∧ x ≤ 1/2 ∧ -(1/2 : ℝ) ≤ y ∧ y ≤ 1/2 ∧
    (x = -(1/2 : ℝ) ∨ x = 1/2 ∨ y = -(1/2 : ℝ) ∨ y = 1/2) := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp h.le
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  refine ⟨h1,h2,h3,h4,?_⟩
  by_contra! he
  exact (not_lt_of_ge h.ge) (max_lt
    (abs_lt.mpr ⟨lt_of_le_of_ne h1 he.1.symm, lt_of_le_of_ne h2 he.2.1⟩)
    (abs_lt.mpr ⟨lt_of_le_of_ne h3 he.2.2.1.symm, lt_of_le_of_ne h4 he.2.2.2⟩))

open Set in
set_option maxHeartbeats 800000 in
theorem linked (f : P → P) (hf : Continuous f) (g : P → P) (hg : Continuous g)
    (hi : Function.LeftInverse g f) (hj : Function.RightInverse g f) (a : ℝ)
    (hhigh : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) → a < (f (x,y,0)).1)
    (hlow : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → -(1/2 : ℝ) ≤ z → z ≤ 1/2 →
      (y = 0 ∨ y = 1 ∨ z = -(1/2 : ℝ) ∨ z = 1/2) → (f (1/2,y+1/2,z)).1 < a) :
    False := by
  let U : Set P := {p | a < p.1}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hc : Convex ℝ U := convex_halfSpace_gt
    (f := fun p : P => p.1) (.mk (by intros; rfl) (by intros; rfl)) _
  have : ContractibleSpace U := hc.contractibleSpace ⟨(a+1,0,0), by
    change a < a + 1
    linarith⟩
  let w : P → ℂ := fun p => ((p.1 - 1/2 : ℝ) : ℂ) +
    ((max |p.2.1 - 1| |p.2.2| - 1/2 : ℝ) : ℂ) * Complex.I
  have hw : Continuous w := by unfold w; fun_prop
  have hz : 0 ∉ (w ∘ g) '' U := by
    rintro ⟨p,hp,he⟩
    have x := congrArg Complex.re he
    have y := congrArg Complex.im he
    simp [w] at x y
    have hx : (g p).1 = 1/2 := by linarith
    have hy : max |(g p).2.1 - 1| |(g p).2.2| = 1/2 := by linarith
    obtain ⟨h1,h2,h3,h4,he'⟩ := link_square hy
    have hl := hlow ((g p).2.1 - 1/2) (g p).2.2 (by linarith) (by linarith) h3 h4
      (by rcases he' with e|e|e|e
          · left; linarith
          · right; left; linarith
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr e)))
    rw [sub_add_cancel, ← hx] at hl
    change (f (g p)).1 < a at hl
    rw [hj p] at hl
    exact (not_lt_of_ge (show a ≤ p.1 from le_of_lt hp)) hl
  obtain ⟨r,hr,hr2⟩ := Complex.exists_continuousOn_pow_eq (U := U)
    (show SimplyConnectedSpace U by infer_instance) hu (hw.comp hg).continuousOn hz (n := 2) (by decide)
  let b : ℝ × ℝ → P := fun p => (p.1 + 1/2,p.2 + 1/2,0)
  have hb : Continuous b := by unfold b; fun_prop
  have hbU : MapsTo (f ∘ b) (Metric.sphere 0 (1/2)) U := by
    intro p hp
    simp only [Metric.mem_sphere, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hp
    obtain ⟨h1,h2,h3,h4,he⟩ := link_square hp
    apply hhigh (p.1 + 1/2) (p.2 + 1/2) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases he with e|e|e|e
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  refine link_no_root (r ∘ (f ∘ b)) (hr.comp (hf.comp hb).continuousOn hbU) ?_
  intro p hp
  simp only [Metric.mem_sphere, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hp
  have hy := (link_square hp).2.2.2.1
  change r (f (b p)) ^ 2 = _
  rw [hr2 (f (b p)), Function.comp_apply, hi (b p)]
  simp only [w,b,abs_zero,max_eq_left (abs_nonneg (p.2 + 1/2 - 1))]
  rw [abs_of_nonpos (show p.2 + 1/2 - 1 ≤ 0 by linarith)]
  push_cast
  ring

open Real in
set_option maxHeartbeats 800000 in
theorem obstruction (N : ℝ) (H : ℝ → ℝ) (hlo : ∀ t, t ≤ -1 → H t = 0)
    (hhi : ∀ t, 1 ≤ t → H t = N) (φ : P ≃ P) (hc : Continuous φ)
    (hi : Continuous φ.symm) (B : ℝ) (hb : 2*B+2 < N)
    (hcorr : ∀ p, |height H (φ p) - height H (φ 0) - p.1| ≤ B) : False := by
  have w0 : wave 0 = 1 := by simp [wave]
  have w1 : wave 1 = 1 := by simp [wave, Real.cos_two_pi]
  have wh : wave (1/2) = -1 := by
    unfold wave
    rw [show 2 * π * (1/2) = π by ring, cos_pi]
  have wn : wave (-(1/2)) = -1 := by
    unfold wave
    rw [mul_neg,cos_neg]
    exact wh
  have wt : wave (1+1/2) = -1 := by
    unfold wave
    rw [show 2 * π * (1 + 1 / 2) = 2 * π + π by ring, cos_add_pi, cos_two_pi]
  have lo (x : ℝ) : -1 ≤ wave x := neg_one_le_cos _
  have up (x : ℝ) : wave x ≤ 1 := cos_le_one _
  have hh (q : P) : |height H q - height H (φ 0) - (φ.symm q).1| ≤ B := by
    simpa only [Equiv.apply_symm_apply] using hcorr (φ.symm q)
  refine linked φ.symm hi φ hc φ.apply_symm_apply φ.symm_apply_apply
    (N/2 - height H (φ 0)) ?_ ?_
  · intro x y hx _ _ _ he
    have big : 1 ≤ wave x + wave y + wave 0 := by
      rcases he with rfl|rfl|rfl|rfl
      · linarith [lo y]
      · linarith [lo y]
      · linarith [lo x]
      · linarith [lo x]
    have b := (abs_le.mp (hh (x,y,0))).2
    have heq : height H (x,y,0) = x + N := congrArg (x + ·) (hhi _ big)
    rw [heq] at b
    linarith
  · intro y z _ _ _ _ he
    have small : wave (1/2) + wave (y+1/2) + wave z ≤ -1 := by
      rcases he with rfl|rfl|rfl|rfl
      · rw [zero_add]; linarith [up z]
      · linarith [up z]
      · linarith [up (y+1/2)]
      · linarith [up (y+1/2)]
    have b := (abs_le.mp (hh (1/2,y+1/2,z))).1
    have heq : height H (1/2,y+1/2,z) = 1/2 + 0 :=
      congrArg (fun u : ℝ => 1/2 + u) (hlo _ small)
    rw [heq] at b
    linarith


namespace CellControl

private noncomputable def bit (x : ℝ) : Bool := decide (⌊x⌋ % 2 = 0)

private theorem halfInt (x y : ℝ) (hx : ∃ i : ℤ, x = i) (hy : ∃ i : ℤ, y = i)
    (he : bit x = bit y) : ∃ i : ℤ, (1/2 : ℝ) * (x-y) = i := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  simp [bit] at he
  have hij : i - j = 2 * ((i-j)/2) := by omega
  refine ⟨(i-j)/2, ?_⟩
  have h' := congrArg (fun n : ℤ => (n : ℝ)) hij
  push_cast at h'
  linarith

private noncomputable def color (z : P) := (bit z.1, bit z.2.1, bit z.2.2)

private theorem halfLat {x y : P} (hx : lat x) (hy : lat y)
    (he : color x = color y) : lat ((1/2 : ℝ) • (x-y)) := by
  simp only [color, Prod.mk.injEq] at he
  exact ⟨halfInt _ _ hx.1 hy.1 he.1, halfInt _ _ hx.2.1 hy.2.1 he.2.1,
    halfInt _ _ hx.2.2 hy.2.2 he.2.2⟩

set_option maxHeartbeats 800000 in
private theorem stepBound (F : P → ℝ) (V : Set P) (D : ℝ)
    (hp : ∀ p z, lat z → F (p+z) = F p + z.1) (hF : Continuous F)
    (h0 : (0:P) ∈ V) (hc : ∀ p, ∃ z, lat z ∧ p - z ∈ V)
    (hv : ∀ p ∈ V, |F p - F 0| ≤ D) (cv : Convex ℝ V)
    (v : P) (vm : v ∈ V) (p : P) : |F (p+v) - F p| ≤ 48 * D := by
  let f : ℝ → ℝ := fun t => F (p + t • v)
  have hf : Continuous f := by unfold f; fun_prop
  let a := min (f 0) (f 1)
  let b := max (f 0) (f 1)
  have hab : a ≤ b := min_le_max
  let r (i : Fin 9) : ℝ := a + (i.val : ℝ) * ((b-a)/8)
  have hr (i : Fin 9) : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = r i := by
    have ri : r i ∈ Set.uIcc (f 0) (f 1) := by
      have hi : (i.val : ℝ) ≤ 8 := by exact_mod_cast (show i.val ≤ 8 by omega)
      change a ≤ r i ∧ r i ≤ b
      unfold r
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hab) (by norm_num)))
      · nlinarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hab)]
    have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hf.continuousOn ri
    rw [Set.uIcc_of_le zero_le_one] at h
    exact h
  choose t ht he using hr
  choose z hz hm using fun i => hc (p + t i • v)
  have hzF (i : Fin 9) : |r i - (z i).1 - F 0| ≤ D := by
    have hh := hp (p + t i • v - z i) (z i) (hz i)
    rw [sub_add_cancel] at hh
    have hhi : r i = F (p + t i • v - z i) + (z i).1 := (he i).symm.trans hh
    rw [hhi, add_sub_cancel_right]
    exact hv _ (hm i)
  have hgap (i j : Fin 9) (hlt : i < j) (hcol : color (z i) = color (z j)) :
      b - a ≤ 48 * D := by
    let u := (1/2 : ℝ) • (z i - z j)
    let w := (1/2 : ℝ) • (t j • v) + (1/2 : ℝ) • (p + t i • v - z i)
    have hw : w ∈ V := cv (cv.smul_mem_of_zero_mem h0 vm (ht j)) (hm i)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hwu : w + u ∈ V := by
      have ee : w + u = (1/2 : ℝ) • (t i • v) + (1/2 : ℝ) • (p + t j • v - z j) := by
        unfold w u
        module
      rw [ee]
      exact cv (cv.smul_mem_of_zero_mem h0 vm (ht i)) (hm j)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have ee := hp w u (halfLat (hz i) (hz j) hcol)
    have ue : u.1 = (1/2 : ℝ) * ((z i).1 - (z j).1) := rfl
    have aux : r j - r i ≤ 6 * D := by
      linarith only [ee, ue, (abs_le.mp (hv _ hw)).2, (abs_le.mp (hv _ hwu)).1,
        (abs_le.mp (hzF i)).1, (abs_le.mp (hzF j)).2]
    have hij : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hlt)
    unfold r at aux
    linarith only [aux, mul_le_mul_of_nonneg_right hij (sub_nonneg.mpr hab)]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => color (z i))
    (by simp [Fintype.card_prod])
  have hba : b - a ≤ 48 * D := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hgap i j hlt heq
    · exact hgap j i hlt heq.symm
  have hrw : b - a = |F (p+v) - F p| := by
    simp only [b, a, f, zero_smul, add_zero, one_smul]
    rcases le_total (F p) (F (p+v)) with hl | hl
    · rw [max_eq_right hl, min_eq_left hl, abs_of_nonneg (sub_nonneg.mpr hl)]
    · rw [max_eq_left hl, min_eq_right hl, abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
  exact hrw ▸ hba

private theorem coordBound (F : P → ℝ) (hb : ∃ B, ∀ p, |F p - p.1| ≤ B)
    (v : P) (L : ℝ) (h : ∀ p, |F (p+v) - F p| ≤ L) : |v.1| ≤ L := by
  let A := Set.range (fun p : P => F p - p.1)
  obtain ⟨B,hB⟩ := hb
  have ha : BddAbove A := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact (abs_le.mp (hB p)).2
  have ne : A.Nonempty := Set.range_nonempty _
  have hu (p : P) : F p - p.1 ≤ sSup A := le_csSup ha ⟨p,rfl⟩
  have hlo : sSup A ≤ sSup A + L + v.1 := by
    refine csSup_le ne ?_
    rintro _ ⟨p,rfl⟩
    have h' := hu (p+v)
    rw [Prod.fst_add] at h'
    linarith only [h', (abs_le.mp (h p)).1]
  have hhi : sSup A ≤ sSup A + L - v.1 := by
    refine csSup_le ne ?_
    rintro _ ⟨p,rfl⟩
    have h' := hu (p-v)
    rw [Prod.fst_sub] at h'
    have hh := (abs_le.mp (h (p-v))).2
    rw [sub_add_cancel] at hh
    linarith only [h', hh]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CellControl

set_option maxHeartbeats 800000 in
theorem controlled (F : P → ℝ) (V : Set P) (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hp : ∀ p z, lat z → F (p+z) = F p + z.1) (hb : ∃ B, ∀ p, |F p - p.1| ≤ B)
    (hF : Continuous F) (h0 : (0:P) ∈ V) (hc : ∀ p, ∃ z, lat z ∧ p - z ∈ V)
    (hv : ∀ p ∈ V, |F p - F 0| ≤ D)
    (h : Convex ℝ V ∨ ∀ v ∈ V, ∀ p, |F (p+v) - F p| ≤ K) :
    ∀ p, |F p - F 0 - p.1| ≤ 100*D + K := by
  intro p
  obtain ⟨z,hz,hm⟩ := hc p
  have hi : |(p-z).1| ≤ 48*D + K := by
    apply CellControl.coordBound F hb
    intro q
    rcases h with cv | hk
    · exact (CellControl.stepBound F V D hp hF h0 hc hv cv _ hm q).trans
        (le_add_of_nonneg_right hK)
    · exact (hk _ hm q).trans (le_add_of_nonneg_left (by positivity))
  have he := hp (p-z) z hz
  rw [sub_add_cancel] at he
  rw [Prod.fst_sub] at hi
  have h1 := abs_le.mp hi
  have h2 := abs_le.mp (hv _ hm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem periodicBound (F : P → ℝ) (hp : ∀ p z, lat z → F (p+z) = F p + z.1)
    (hF : Continuous F) : ∃ B, ∀ p, |F p - p.1| ≤ B := by
  have h : Continuous (fun p : P => |F p - p.1|) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:P)) (b := (1:P))).bddAbove_image h.continuousOn
  refine ⟨B, fun p => ?_⟩
  let z : P := (⌊p.1⌋, ⌊p.2.1⌋, ⌊p.2.2⌋)
  have hz : lat z := ⟨⟨⌊p.1⌋,rfl⟩,⟨⌊p.2.1⌋,rfl⟩,⟨⌊p.2.2⌋,rfl⟩⟩
  have hm : p-z ∈ Set.Icc (0:P) (1:P) :=
    ⟨⟨Int.fract_nonneg p.1, Int.fract_nonneg p.2.1, Int.fract_nonneg p.2.2⟩,
      ⟨(Int.fract_lt_one p.1).le, (Int.fract_lt_one p.2.1).le, (Int.fract_lt_one p.2.2).le⟩⟩
  have he := hp (p-z) z hz
  rw [sub_add_cancel] at he
  have eq : F (p-z) - (p-z).1 = F p - p.1 := by rw [Prod.fst_sub, he]; ring
  exact hB ⟨p-z, hm, congrArg abs eq⟩

set_option maxHeartbeats 800000 in
theorem nearest (d : P → P → ℝ) (N : ℝ)
    (lo : ∀ p q, |p.1-q.1| ≤ N*d p q ∧ |p.2.1-q.2.1| ≤ N*d p q ∧ |p.2.2-q.2.2| ≤ N*d p q)
    (hN : 0 < N) (p q : P) : ∃ z, lat z ∧ ∀ w, lat w → d p (q+z) ≤ d p (q+w) := by
  let R := N * d p q
  let S (x y : ℝ) := Finset.Icc ⌈x-y-R⌉ ⌊x-y+R⌋
  let T := (S p.1 q.1).product ((S p.2.1 q.2.1).product (S p.2.2 q.2.2))
  let castP (i : ℤ × ℤ × ℤ) : P := (i.1, i.2.1, i.2.2)
  have aux (x y : ℝ) (i : ℤ) (h : |x-(y+i)| ≤ R) : i ∈ S x y := by
    unfold S
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    obtain ⟨ha,hb⟩ := abs_le.mp h
    constructor <;> linarith
  have small (i : ℤ × ℤ × ℤ) (hi : d p (q+castP i) ≤ d p q) : i ∈ T := by
    obtain ⟨ha,hb,hc⟩ := lo p (q + castP i)
    have h := mul_le_mul_of_nonneg_left hi hN.le
    exact Finset.mem_product.mpr ⟨aux _ _ i.1 (ha.trans h), Finset.mem_product.mpr
      ⟨aux _ _ i.2.1 (hb.trans h),aux _ _ i.2.2 (hc.trans h)⟩⟩
  have zero : castP 0 = 0 := by simp [castP]
  have hz := small 0 (by rw [zero, add_zero])
  obtain ⟨i,_,hi⟩ := T.exists_min_image (fun j => d p (q+castP j)) ⟨0,hz⟩
  refine ⟨castP i, ⟨⟨i.1,rfl⟩,⟨i.2.1,rfl⟩,⟨i.2.2,rfl⟩⟩, ?_⟩
  rintro ⟨x,y,z⟩ ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  change x = (a : ℝ) at ha
  change y = (b : ℝ) at hb
  change z = (c : ℝ) at hc
  subst x; subst y; subst z
  change d p (q+castP i) ≤ d p (q+castP (a,b,c))
  rcases le_total (d p (q+castP (a,b,c))) (d p q) with h|h
  · exact hi _ (small _ h)
  · exact le_trans (by simpa only [zero, add_zero] using hi 0 hz : d p (q+castP i) ≤ d p q) h

open Periodic in
set_option maxHeartbeats 800000 in
theorem applied (d : P → P → ℝ) (F : P → ℝ) (hF : Continuous F)
    (hp : ∀ p z, lat z → F (p+z) = F p + z.1)
    (hlo : ∀ p q, |F p - F q| ≤ d p q) (hself : ∀ p, d p p = 0)
    (per : ∀ p q z, lat z → d (p+z) (q+z) = d p q)
    (near : ∀ p, ∃ z, lat z ∧ ∀ w, lat w → d p z ≤ d p w)
    (small : ∀ p q, ∃ z, lat z ∧ d p (q+z) ≤ 200) (k : ℝ) (hk : 0 ≤ k)
    (h : Convex ℝ (cell lat d) ∨ ∀ v ∈ cell lat d, ∀ p, d p (p+v) ≤ k * diam lat d) :
    ∀ p, |F p - F 0 - p.1| ≤ 100*200 + k*200 := by
  have nn (p q : P) := (abs_nonneg _).trans (hlo p q)
  refine controlled F (cell lat d) 200 (k*200) (by norm_num) (by positivity) hp
    (periodicBound F hp hF) hF ?_ ?_ ?_ ?_
  · intro z _
    rw [hself]
    exact nn _ _
  · intro p
    obtain ⟨z,hz,hz'⟩ := near p
    refine ⟨z,hz,?_⟩
    intro w hw
    have hwz : lat (w+z) := by
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := hw
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := hz
      exact ⟨⟨i+a,by simp [hi,ha]⟩,⟨j+b,by simp [hj,hb]⟩,⟨l+c,by simp [hl,hc]⟩⟩
    rw [← per (p-z) 0 z hz, ← per (p-z) w z hz, sub_add_cancel, zero_add]
    exact hz' _ hwz
  · intro p hm
    obtain ⟨z,hz,hs⟩ := small p 0
    rw [zero_add] at hs
    exact (hlo p 0).trans ((hm z hz).trans hs)
  · rcases h with cv | hb
    · exact Or.inl cv
    right
    have hd : diam lat d ≤ 200 := by
      unfold diam
      refine csSup_le ⟨_,0,0,rfl⟩ ?_
      rintro _ ⟨p,q,rfl⟩
      obtain ⟨z,hz,hs⟩ := small p q
      refine le_trans (csInf_le ?_ ⟨z,hz,rfl⟩) hs
      refine ⟨0, ?_⟩
      rintro _ ⟨w,_,rfl⟩
      exact nn _ _
    intro v hv p
    rw [abs_sub_comm]
    exact (hlo _ _).trans ((hb v hv p).trans (mul_le_mul_of_nonneg_left hd hk))


namespace SmallD
open Real Set
noncomputable section

def lin (a b t : ℝ) := a + t * (b-a)
@[simp] lemma lin0 (a b : ℝ) : lin a b 0 = a := by simp [lin]
@[simp] lemma lin1 (a b : ℝ) : lin a b 1 = b := by simp [lin]
lemma linc (a b : ℝ) : Continuous (lin a b) := by unfold lin; fun_prop
lemma linm (a b : ℝ) : MonoSeg (lin a b) := by
  rcases le_total a b with h|h
  · left; intro x _ y _ e; unfold lin; nlinarith
  · right; intro x _ y _ e; unfold lin; nlinarith

lemma unitLin {a b t : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : lin a b t ∈ Icc (-1:ℝ) 1 := by
  unfold lin
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]

lemma waveI (x : ℝ) : wave x ∈ Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
lemma waveZ (x : ℝ) (h : wave x = 1) : ∃ i : ℤ, x = i := by
  obtain ⟨i,hi⟩ := (cos_eq_one_iff _).mp h
  exact ⟨i,mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) (by linarith)⟩
lemma waveInt (i : ℤ) : wave i = 1 :=
  (cos_eq_one_iff _).mpr ⟨i, by ring⟩
lemma waveHalf (x : ℝ) : wave (x+1/2) = -wave x := by
  unfold wave
  rw [show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, cos_add_pi]

lemma twist (x y : ℝ) (h : wave x = wave y) :
    ∃ T : ℝ → ℝ, Continuous T ∧ T x = y ∧ (∀ a, wave (T a) = wave a) ∧
      (∀ a b, |T a - T b| = |a-b|) ∧ (∀ f : ℝ → ℝ, MonoSeg f → MonoSeg (fun t => T (f t))) := by
  obtain ⟨k,hk|hk⟩ := cos_eq_cos_iff.mp h
  · refine ⟨fun a => a + k, by fun_prop, ?_, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity); linarith
    · intro a
      unfold wave
      rw [show 2 * π * (a + k) = 2 * π * a + k * (2 * π) by ring, cos_add_int_mul_two_pi]
    · intro a b; rw [add_sub_add_right_eq_sub]
    · rintro f (hf|hf)
      · left; intro a ha b hb e; linarith [hf ha hb e]
      · right; intro a ha b hb e; linarith [hf ha hb e]
  · refine ⟨fun a => -a + k, by fun_prop, ?_, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity); linarith
    · intro a
      unfold wave
      rw [show 2 * π * (-a + k) = -(2 * π * a) + k * (2 * π) by ring,
        cos_add_int_mul_two_pi, cos_neg]
    · intro a b; rw [show -a + k - (-b + k) = -(a-b) by ring, abs_neg]
    · rintro f (hf|hf)
      · right; intro a ha b hb e; linarith [hf ha hb e]
      · left; intro a ha b hb e; linarith [hf ha hb e]

def invW (x : ℝ) := arccos x / (2 * π)
lemma invI (x : ℝ) : invW x ∈ Icc (0:ℝ) 1 := by
  unfold invW
  exact ⟨div_nonneg (arccos_nonneg _) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr (by linarith [arccos_le_pi x, pi_pos])⟩
lemma waveInv {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : wave (invW x) = x := by
  unfold wave invW
  rw [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity), cos_arccos hx.1 hx.2]

lemma branch (x : ℝ) :
    ∃ B : ℝ → ℝ, Continuous B ∧ B (wave x) = x ∧
     (∀ a, a ∈ Icc (-1:ℝ) 1 → wave (B a) = a) ∧
     (∀ a b, |B a - B b| ≤ 1) ∧ (∀ a b, MonoSeg (fun t => B (lin a b t))) := by
  obtain ⟨T,hT,ht,tw,ti,tm⟩ := twist _ x (waveInv (waveI x))
  refine ⟨fun a => T (invW a), hT.comp (by unfold invW; fun_prop),ht,?_,?_,?_⟩
  · intro a ha; rw [tw, waveInv ha]
  · intro a b; rw [ti]; apply abs_le.mpr
    constructor <;> linarith [(invI a).1,(invI a).2,(invI b).1,(invI b).2]
  · intro a b; apply tm (fun t => invW (lin a b t))
    rcases linm a b with h|h
    · right; intro p hp q hq e
      exact div_le_div_of_nonneg_right (antitone_arccos (h hp hq e)) (by positivity)
    · left; intro p hp q hq e
      exact div_le_div_of_nonneg_right (antitone_arccos (h hp hq e)) (by positivity)

lemma monoEq {f g : ℝ → ℝ} (hg : MonoSeg g) (h : ∀ t ∈ Icc (0:ℝ) 1, f t = g t) :
    MonoSeg f := by
  rcases hg with hg|hg
  · left; intro a ha b hb e; rw [h _ ha, h _ hb]; exact hg ha hb e
  · right; intro a ha b hb e; rw [h _ ha, h _ hb]; exact hg ha hb e

lemma mconst (x : ℝ) : MonoSeg (fun _ => x) := by left; intro a ha b hb e; exact le_rfl

def Bound (N : ℝ) (H : ℝ → ℝ) (d : P → P → ℝ) :=
  ∀ (c : ℝ → P), ContinuousOn c (Icc 0 1) →
    MonoSeg (fun t => (c t).1) → MonoSeg (fun t => (c t).2.1) →
    MonoSeg (fun t => (c t).2.2) → MonoSeg (height H ∘ c) →
    d (c 0) (c 1) ≤ |height H (c 1) - height H (c 0)| +
      (|((c 1).1 - (c 0).1)| + |((c 1).2.1 - (c 0).2.1)| + |((c 1).2.2 - (c 0).2.2)|)/N

lemma step {N : ℝ} (hN : 1 ≤ N) {H : ℝ → ℝ} {d : P → P → ℝ} (curve : Bound N H d)
    (c : ℝ → P) (p q : P) (h0 : c 0 = p) (h1 : c 1 = q)
    (hc : Continuous c) (mx : MonoSeg (fun t => (c t).1)) (my : MonoSeg (fun t => (c t).2.1))
    (mz : MonoSeg (fun t => (c t).2.2)) (u : ℝ → ℝ) (mu : MonoSeg u)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, height H (c t) = u t) (du : |u 1 - u 0| ≤ 1)
    (dx : |q.1-p.1| ≤ N) (dy : |q.2.1-p.2.1| ≤ N) (dz : |q.2.2-p.2.2| ≤ N) :
    d p q ≤ 4 := by
  have h := curve c hc.continuousOn mx my mz (monoEq mu hu)
  rw [hu 1 (by simp), hu 0 (by simp), h0, h1] at h
  refine h.trans ?_
  have hp : 0 < N := by linarith
  have hsum : (|q.1-p.1| + |q.2.1-p.2.1| + |q.2.2-p.2.2|)/N ≤ 3 :=
    (div_le_iff₀ hp).mpr (by linarith)
  linarith

set_option maxHeartbeats 800000 in
lemma prep {N : ℝ} (hN : 1 ≤ N) {H : ℝ → ℝ}
    (lo : ∀ t, t ≤ -1 → H t = 0) (hi : ∀ t, 1 ≤ t → H t = N)
    {d : P → P → ℝ} (curve : Bound N H d) (x y z : ℝ) :
    ∃ b c : ℝ, wave b = - wave x ∧ d (x,y,z) (x,b,c) ≤ 4 := by
  obtain ⟨Y,cy,ey,wy,dy,my⟩ := branch y
  obtain ⟨Z,cz,ez,wz,dz,mz⟩ := branch z
  let s := wave x + wave y + wave z
  let r := max (-1:ℝ) (min 1 s)
  have hr : r ∈ Icc (-1:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hx : -wave x ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith [(waveI x).1,(waveI x).2]
  refine ⟨Y (-wave x),Z r,wy _ hx,?_⟩
  refine step hN curve (fun t => (x,Y (lin (wave y) (-wave x) t), Z (lin (wave z) r t)))
    _ _ (by simp [ey,ez]) (by simp) ?_ (mconst x) (my _ _) (mz _ _) _
      (mconst (x + H s)) ?_ (by simp) ?_ ?_ ?_
  · exact continuous_const.prodMk ((cy.comp (linc _ _)).prodMk (cz.comp (linc _ _)))
  · intro t ht
    change x + H (wave x + wave (Y _) + wave (Z _)) = _
    rw [wy _ (unitLin (waveI y) hx ht),wz _ (unitLin (waveI z) hr ht)]
    rw [show wave x + lin (wave y) (-wave x) t + lin (wave z) r t = lin s r t by
      unfold lin s; ring]
    by_cases hs : s ≤ -1
    · have h : r = -1 := max_eq_left ((min_le_right _ _).trans hs)
      rw [h,lo s hs,lo _ (by unfold lin; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs)])]
    by_cases hs' : 1 ≤ s
    · have h : r = 1 := by unfold r; rw [min_eq_left hs',max_eq_right (by norm_num)]
      rw [h,hi s hs',hi _ (by unfold lin; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs')])]
    have h : r = s := by
      unfold r; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    simp [h,lin]
  · simp; linarith
  · simpa only [ey] using (dy (-wave x) (wave y)).trans hN
  · simpa only [ez] using (dz r (wave z)).trans hN

lemma follow {x y : ℝ} (e : wave y = - wave x) :
    ∃ A : ℝ → ℝ, Continuous A ∧ A x = y ∧ (∀ a, wave (A a) = -wave a) ∧
      (∀ a b, |A a - A b| = |a-b|) ∧ (∀ f : ℝ → ℝ, MonoSeg f → MonoSeg (fun t => A (f t))) := by
  obtain ⟨T,ct,et,wt,dt,mt⟩ := twist (x+1/2) y ((waveHalf _).trans e.symm)
  refine ⟨fun a => T (a+1/2), ct.comp (by fun_prop),et,?_,?_,?_⟩
  · intro a; rw [wt,waveHalf]
  · intro a b; rw [dt,add_sub_add_right_eq_sub]
  · intro f hf
    apply mt (fun t => f t + 1/2)
    rcases hf with hf|hf
    · left; intro a ha b hb hab; linarith [hf ha hb hab]
    · right; intro a ha b hb hab; linarith [hf ha hb hab]

set_option maxHeartbeats 800000 in
lemma spiral {N : ℝ} (hN : 1 ≤ N) {H : ℝ → ℝ}
    (hH : Continuous H) (hm : Monotone H)
    (lo : ∀ t, t ≤ -1 → H t = 0) (hi : ∀ t, 1 ≤ t → H t = N)
    {d : P → P → ℝ} (curve : Bound N H d) (x y z : ℝ) (hy : wave y = -wave x) :
    ∃ a b c : ℝ, wave b = -wave a ∧ wave c = 1 ∧ d (x,y,z) (a,b,c) ≤ 4 := by
  obtain ⟨A,ca,ea,wa,da,ma⟩ := follow hy
  obtain ⟨Z,cz,ez,wz,dz,mz⟩ := branch z
  let u := x + H (wave z)
  let L := lin (wave z) 1
  let X : ℝ → ℝ := fun t => u - H (L t)
  have mx : MonoSeg X := by
    right; intro a _ b _ hab
    apply sub_le_sub_left
    apply hm
    unfold L lin
    nlinarith [(waveI z).2]
  have cx : Continuous X := continuous_const.sub (hH.comp (linc _ _))
  have X0 : X 0 = x := by simp [X,L,u]
  have X1 : X 1 = u-N := by simp [X,L,hi 1 le_rfl]
  have dx : |u-N-x| ≤ N := by
    have h₁ := hm (waveI z).1
    have h₂ := hm (waveI z).2
    rw [lo _ le_rfl] at h₁
    rw [hi _ le_rfl] at h₂
    unfold u; apply abs_le.mpr; constructor <;> linarith
  refine ⟨u-N,A (u-N),Z 1,wa _,wz _ (by simp),?_⟩
  refine step hN curve (fun t => (X t,A (X t),Z (L t)))
    _ _ (by simp [X0,ea,L,ez]) (by simp [X1,L]) ?_ mx (ma _ mx) (mz _ _) _
      (mconst u) ?_ (by simp) dx ?_ ?_
  · exact cx.prodMk ((ca.comp cx).prodMk (cz.comp (linc _ _)))
  · intro t ht
    change X t + H (wave (X t) + wave (A (X t)) + wave (Z (L t))) = u
    rw [wa,wz _ (unitLin (waveI z) (by simp) ht)]
    simp [X,L]
  · change |A (u-N) - y| ≤ N
    rw [← ea, da]; exact dx
  · simpa only [ez] using (dz 1 (wave z)).trans hN

set_option maxHeartbeats 800000 in
lemma finish {N : ℝ} (hN : 1 ≤ N) {H : ℝ → ℝ}
    (hi : ∀ t, 1 ≤ t → H t = N)
    {d : P → P → ℝ} (curve : Bound N H d) (tri : ∀ p q r, d p r ≤ d p q + d q r)
    (x y z : ℝ) (hy : wave y = -wave x) (hz : wave z = 1) :
    ∃ p, lat p ∧ d (x,y,z) p ≤ 8 := by
  obtain ⟨A,ca,ea,wa,da,ma⟩ := follow hy
  let i : ℤ := ⌊x⌋
  let a : ℝ := (i:ℝ) + 1/2
  have ha : |a-x| ≤ 1 := by
    unfold a i; apply abs_le.mpr
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  have hb : wave (A a) = 1 := by unfold a; rw [wa,waveHalf,waveInt,neg_neg]
  have h₁ : d (x,y,z) (a,A a,z) ≤ 4 := by
    refine step hN curve (fun t => (lin x a t, A (lin x a t), z)) _ _
      (by simp [ea]) (by simp) ?_ (linm _ _) (ma _ (linm _ _)) (mconst z)
      (fun t => lin x a t + N) ?_ ?_ ?_ (ha.trans hN) ?_ ?_
    · exact (linc _ _).prodMk ((ca.comp (linc _ _)).prodMk continuous_const)
    · rcases linm x a with h|h
      · left; intro p hp q hq e; linarith [h hp hq e]
      · right; intro p hp q hq e; linarith [h hp hq e]
    · intro t _
      simp only [height,wa,hz,add_neg_cancel,zero_add,hi 1 le_rfl]
    · simpa using ha
    · change |A a - y| ≤ N
      rw [← ea,da]; exact ha.trans hN
    · simp; linarith
  have ha' : |(i:ℝ)-a| ≤ 1 := by unfold a; apply abs_le.mpr; constructor <;> linarith
  have h₂ : d (a,A a,z) ((i:ℝ),A a,z) ≤ 4 := by
    refine step hN curve (fun t => (lin a i t, A a, z)) _ _
      (by simp) (by simp) ?_ (linm _ _) (mconst _) (mconst z)
      (fun t => lin a i t + N) ?_ ?_ ?_ (ha'.trans hN) ?_ ?_
    · exact (linc _ _).prodMk continuous_const
    · rcases linm a i with h|h
      · left; intro p hp q hq e; linarith [h hp hq e]
      · right; intro p hp q hq e; linarith [h hp hq e]
    · intro t _
      simp only [height,hb,hz]
      rw [hi _ (by linarith [(waveI (lin a i t)).1])]
    · simpa using ha'
    · simp; linarith
    · simp; linarith
  exact ⟨((i:ℝ),A a,z),⟨⟨i,rfl⟩,waveZ _ hb,waveZ _ hz⟩,
    (tri _ (a,A a,z) _).trans (by linarith)⟩

end
end SmallD

set_option maxHeartbeats 800000 in
theorem smallDiam (N : ℝ) (hN : 1 ≤ N) (H : ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (hm : Monotone H) (hlo : ∀ t, t ≤ -1 → H t = 0) (hhi : ∀ t, 1 ≤ t → H t = N)
    (d : P → P → ℝ) (tri : ∀ p q r, d p r ≤ d p q + d q r)
    (_symm : ∀ p q, d p q = d q p) (_per : ∀ p q z, lat z → d (p+z) (q+z) = d p q)
    (curve : SmallD.Bound N H d) : ∀ p, ∃ z, lat z ∧ d p z ≤ 100 := by
  rintro ⟨x,y,z⟩
  obtain ⟨b,c,e,h₁⟩ := SmallD.prep hN hlo hhi curve x y z
  obtain ⟨x',y',z',hy,hz,h₂⟩ := SmallD.spiral hN hH.continuous hm hlo hhi curve x b c e
  obtain ⟨p,hp,h₃⟩ := SmallD.finish hN hhi curve tri x' y' z' hy hz
  refine ⟨p,hp,?_⟩
  linarith [tri (x,y,z) (x,b,c) p, tri (x,b,c) (x',y',z') p]


open Periodic Set
namespace GraphG
def G (N : ℝ) (H : ℝ → ℝ) : DataG P :=
  ⟨fun _ v => (v.1/N)^2 + (v.2.1/N)^2 + (v.2.2/N)^2, height H⟩

def form (N : ℝ) : P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w : P =>
    v.1/N*(w.1/N) + v.2.1/N*(w.2.1/N) + v.2.2/N*(w.2.2/N))
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma diag (N : ℝ) (v : P) : form N v v =
    (v.1/N)^2 + (v.2.1/N)^2 + (v.2.2/N)^2 := by simp [form, sq]

lemma waveper (x : ℝ) {z : ℝ} (hz : ∃ i : ℤ, z = i) : wave (x+z) = wave x := by
  obtain ⟨i,rfl⟩ := hz
  unfold wave
  rw [show 2*Real.pi*(x+i) = 2*Real.pi*x+i*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi]

lemma hper (H : ℝ → ℝ) (p z : P) (hz : lat z) :
    height H (p+z) = height H p + z.1 := by
  simp only [height, Prod.fst_add, Prod.snd_add, waveper _ hz.1, waveper _ hz.2.1,
    waveper _ hz.2.2]
  ring

variable {N : ℝ} {H : ℝ → ℝ}
lemma hcd (hc : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (height H) := by
  unfold height wave
  fun_prop

set_option maxHeartbeats 800000 in
lemma smooth (hn : 0 < N) (hc : ContDiff ℝ ∞ H) : SmoothMetric lat (G N H) := by
  refine ⟨?_, hcd hc, fun _ => ⟨form N, fun v => (diag N v).symm⟩, ?_,
    fun z hz => ⟨fun _ _ => rfl, z.1, fun p => hper H p z hz⟩⟩
  · simp only [G]
    fun_prop
  · intro x v hv
    simp only [G]
    by_contra! h
    apply hv
    have a : v.1/N = 0 := by nlinarith [sq_nonneg (v.2.1/N), sq_nonneg (v.2.2/N)]
    have b : v.2.1/N = 0 := by nlinarith [sq_nonneg (v.1/N), sq_nonneg (v.2.2/N)]
    have c : v.2.2/N = 0 := by nlinarith [sq_nonneg (v.1/N), sq_nonneg (v.2.1/N)]
    exact Prod.ext ((div_eq_zero_iff.mp a).resolve_right hn.ne')
      (Prod.ext ((div_eq_zero_iff.mp b).resolve_right hn.ne') ((div_eq_zero_iff.mp c).resolve_right hn.ne'))

def cost (N : ℝ) (H : ℝ → ℝ) (p q : P) :=
  |height H q - height H p| +
   (|q.1-p.1| + |q.2.1-p.2.1| + |q.2.2-p.2.2|)/N

set_option maxHeartbeats 800000 in
lemma budget (hn : 0 < N) {c : ℝ → P} {b : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      cost N H (c s) (c t) ≤ b t - b s) : Budget (G N H) c b := by
  refine ⟨hc, ?_, ?_⟩
  · intro s hs t ht e
    apply sub_nonneg.mp
    exact le_trans (by unfold cost; positivity) (h s hs t ht e)
  intro s hs t ht e B _ hm
  refine (add_le_add (hm s ⟨le_rfl,e⟩ (c t-c s)) (le_refl _)).trans ?_
  apply le_trans _ (pow_le_pow_left₀ (by unfold cost; positivity) (h s hs t ht e) 2)
  simp only [G, cost, Prod.fst_sub, Prod.snd_sub, add_div]
  generalize (c t).1 - (c s).1 = x
  generalize (c t).2.1 - (c s).2.1 = y
  generalize (c t).2.2 - (c s).2.2 = z
  generalize height H (c t) - height H (c s) = w
  rw [← sq_abs (x/N), ← sq_abs (y/N), ← sq_abs (z/N), ← sq_abs w,
    abs_div, abs_div, abs_div, abs_of_pos hn]
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ (a+b)^2 := by nlinarith
  linarith only [aux (|x|/N) (|y|/N) (by positivity) (by positivity),
    aux (|x|/N+|y|/N) (|z|/N) (by positivity) (by positivity),
    aux |w| (|x|/N+|y|/N+|z|/N) (by positivity) (by positivity)]

lemma lip (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      |f t-f s| ≤ K*(t-s) := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc 0 1) isCompact_Icc
  refine ⟨K,fun s hs t ht e => ?_⟩
  simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr e)] using hK.dist_le_mul t ht s hs

set_option maxHeartbeats 800000 in
lemma finite (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q : P) :
    BddAbove {r | ∃ u, test (G N H) u ∧ r = |u p-u q|} := by
  let c := fun t : ℝ => q + t • (p-q)
  have cd : ContDiff ℝ ∞ c := by unfold c; fun_prop
  obtain ⟨a,ha⟩ := lip (height H ∘ c) ((hcd hc).comp cd)
  obtain ⟨x,hx⟩ := lip (fun t => (c t).1) (by fun_prop)
  obtain ⟨y,hy⟩ := lip (fun t => (c t).2.1) (by fun_prop)
  obtain ⟨z,hz⟩ := lip (fun t => (c t).2.2) (by fun_prop)
  let b := fun t : ℝ => (a+(x+y+z)/N)*t
  have bd : Budget (G N H) c b := by
    apply budget hn cd.continuous.continuousOn
    intro s hs t ht e
    refine (add_le_add (ha s hs t ht e) (div_le_div_of_nonneg_right
      (add_le_add (add_le_add (hx s hs t ht e) (hy s hs t ht e)) (hz s hs t ht e)) hn.le)).trans ?_
    unfold b
    exact le_of_eq (by ring)
  refine ⟨b 1-b 0, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  simpa only [show c 1 = p by simp [c], show c 0 = q by simp [c]] using hu c b bd

lemma upper {g : DataG P} (p q : P) {a : ℝ}
    (h : ∀ u, test g u → |u p-u q| ≤ a) : rho g p q ≤ a := by
  have h0 : test g (fun _ => 0) := by
    intro c b hc
    simpa using sub_nonneg.mpr (hc.2.1 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one)
  refine csSup_le ⟨_,_,h0,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

lemma lower (hn : 0 < N) (hc : ContDiff ℝ ∞ H) {u : P → ℝ} (hu : test (G N H) u)
    (p q : P) : |u p-u q| ≤ rho (G N H) p q :=
  le_csSup (finite hn hc p q) ⟨u,hu,rfl⟩

lemma monoInc {f : ℝ → ℝ} (hf : MonoSeg f) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (e : s ≤ t) :
    |f t-f s| = |f t-f 0| - |f s-f 0| := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rcases hf with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (h hs ht e)),abs_of_nonneg (sub_nonneg.mpr (h h0 ht ht.1)),
      abs_of_nonneg (sub_nonneg.mpr (h h0 hs hs.1))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (h hs ht e)),abs_of_nonpos (sub_nonpos.mpr (h h0 ht ht.1)),
      abs_of_nonpos (sub_nonpos.mpr (h h0 hs hs.1))]
    ring

set_option maxHeartbeats 800000 in
lemma curve (hn : 0 < N) : SmallD.Bound N H (rho (G N H)) := by
  intro c hc hx hy hz hf
  have bd : Budget (G N H) c (fun t => cost N H (c 0) (c t)) := by
    apply budget hn hc
    intro s hs t ht e
    unfold cost
    have a := monoInc hf hs ht e
    simp only [Function.comp_apply] at a
    rw [a, monoInc hx hs ht e, monoInc hy hs ht e, monoInc hz hs ht e]
    exact le_of_eq (by ring)
  apply upper
  intro u hu
  rw [abs_sub_comm]
  simpa [cost] using hu c _ bd

lemma latSub {p q : P} (hp : lat p) (hq : lat q) : lat (p-q) := by
  rcases hp with ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
  rcases hq with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  exact ⟨⟨i-a,by simp [hi,ha]⟩,⟨j-b,by simp [hj,hb]⟩,⟨k-c,by simp [hk,hc]⟩⟩

lemma perle (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q z : P) (hz : lat z) :
    rho (G N H) (p+z) (q+z) ≤ rho (G N H) p q := by
  apply upper
  intro u hu
  apply lower hn hc (u := fun x => u (x+z))
  intro c b hb
  apply hu (fun t => c t + z) b
  refine ⟨hb.1.add continuousOn_const,hb.2.1,?_⟩
  intro s hs t ht e B hB hQ
  simpa only [G,hper H _ z hz,add_sub_add_right_eq_sub] using hb.2.2 s hs t ht e B hB hQ

lemma per (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q z : P) (hz : lat z) :
    rho (G N H) (p+z) (q+z) = rho (G N H) p q := by
  refine le_antisymm (perle hn hc p q z hz) ?_
  have hz' : lat (-z) := by simpa using latSub (p:=0) (by simp [lat]; exact ⟨0,by simp⟩) hz
  simpa using perle hn hc (p+z) (q+z) (-z) hz'

lemma testOf {u : P → ℝ} (h : ∀ p q : P,
    (u p - u q)^2 ≤ form N (p-q) (p-q) + (height H p-height H q)^2) :
    test (G N H) u := by
  intro c b hb
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hs := (h (c 1) (c 0)).trans (hb.2.2 0 h0 1 h1 zero_le_one (form N)
    (by intro v; rw [diag]; positivity) (fun _ _ v => (diag N v).le))
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hs) (sub_nonneg.mpr (hb.2.1 h0 h1 zero_le_one))

lemma loHeight (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q : P) :
    |height H p-height H q| ≤ rho (G N H) p q := by
  apply lower hn hc (testOf _)
  intro a b
  rw [diag]
  exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 800000 in
lemma loXYZ (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q : P) :
    |p.1-q.1| ≤ N*rho (G N H) p q ∧ |p.2.1-q.2.1| ≤ N*rho (G N H) p q ∧
    |p.2.2-q.2.2| ≤ N*rho (G N H) p q := by
  have aux (f : P → ℝ) (h : ∀ a b, ((f a-f b)/N)^2 ≤ form N (a-b) (a-b)) :
      |f p-f q| ≤ N*rho (G N H) p q := by
    rw [mul_comm, ← div_le_iff₀ hn, show |f p-f q|/N = |f p/N-f q/N| by rw [← sub_div, abs_div, abs_of_pos hn]]
    apply lower hn hc (u := fun a => f a/N) (testOf _)
    intro a b
    rw [← sub_div]
    exact (h a b).trans (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨aux Prod.fst ?_,aux (fun a => a.2.1) ?_,aux (fun a => a.2.2) ?_⟩ <;>
    intro a b <;> rw [diag] <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
    linarith [sq_nonneg ((a.1-b.1)/N),sq_nonneg ((a.2.1-b.2.1)/N),sq_nonneg ((a.2.2-b.2.2)/N)]

lemma tri (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q r : P) :
    rho (G N H) p r ≤ rho (G N H) p q + rho (G N H) q r := by
  apply upper
  intro u hu
  exact (abs_sub_le (u p) (u q) (u r)).trans (add_le_add (lower hn hc hu p q) (lower hn hc hu q r))

lemma sym (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p q : P) :
    rho (G N H) p q = rho (G N H) q p := by
  apply le_antisymm <;> apply upper <;> intro u hu <;> rw [abs_sub_comm] <;>
    exact lower hn hc hu _ _

lemma self (hn : 0 < N) (hc : ContDiff ℝ ∞ H) (p : P) :
    rho (G N H) p p = 0 :=
  le_antisymm (upper p p (by intros; simp)) ((abs_nonneg _).trans (loHeight hn hc p p))

def chart : P ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![p.1,p.2.1,p.2.2]
      invFun := fun p => (p 0,p 1,p 2)
      left_inv := by intro p; rfl
      right_inv := by intro p; ext i; fin_cases i <;> rfl
      map_add' := by intro p q; ext i; fin_cases i <;> rfl
      map_smul' := by intro a p; ext i; fin_cases i <;> rfl }

lemma chartLat (z : P) : lat z ↔ ∀ i, ∃ a : ℤ, chart z i = a := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

set_option maxHeartbeats 800000 in
lemma impossible (k : ℝ) (hk : 0 ≤ k) (h : convexQuestion 3 ∨ balancedQuestion 3 k) : False := by
  let N : ℝ := 50000 + 500*k
  have hn : 0 < N := by unfold N; positivity
  have hn1 : 1 ≤ N := by unfold N; linarith
  let H := fun t : ℝ => N * Real.smoothTransition ((t+1)/2)
  have hc : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (t+1)/2)))
  have hm : Monotone H := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith : (a+1)/2 ≤ (b+1)/2)) hn.le
  have hl : ∀ t, t ≤ -1 → H t = 0 := by
    intro t ht
    unfold H
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : (t+1)/2 ≤ 0),mul_zero]
  have hh : ∀ t, 1 ≤ t → H t = N := by
    intro t ht
    unfold H
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (t+1)/2),mul_one]
  let d := rho (G N H)
  have ex : ∃ φ : P ≃ P, coords lat φ ∧
      (Convex ℝ (cell lat (fun p q => d (φ p) (φ q))) ∨
      ∀ v ∈ cell lat (fun p q => d (φ p) (φ q)), ∀ p, d (φ p) (φ (p+v)) ≤
      k * diam lat (fun p q => d (φ p) (φ q))) := by
    rcases h with h|h
    · obtain ⟨φ,hφ,hv⟩ := h P chart lat chartLat (G N H) (smooth hn hc)
      exact ⟨φ,hφ,Or.inl hv⟩
    · obtain ⟨φ,hφ,hv⟩ := h P chart lat chartLat (G N H) (smooth hn hc)
      exact ⟨φ,hφ,Or.inr hv⟩
  obtain ⟨φ,⟨hφ,hi,he⟩,hv⟩ := ex
  have small := smallDiam N hn1 H hc hm hl hh d (tri hn hc) (sym hn hc) (per hn hc) (curve hn)
  apply obstruction N H hl hh φ hφ.continuous hi.continuous (100*200+k*200) (by unfold N; linarith)
  refine applied (fun p q => d (φ p) (φ q)) (height H ∘ φ) ((hcd hc).continuous.comp hφ.continuous)
    ?_ (fun p q => loHeight hn hc (φ p) (φ q)) (fun p => self hn hc (φ p)) ?_ ?_ ?_ k hk hv
  · intro p z hz
    simp only [Function.comp_apply,he p z hz,hper H _ z hz]
  · intro p q z hz
    rw [he p z hz,he q z hz]
    exact per hn hc _ _ _ hz
  · intro p
    obtain ⟨z,hz,hz'⟩ := nearest d N (loXYZ hn hc) hn (φ p) (φ 0)
    refine ⟨z,hz,fun w hw => ?_⟩
    simpa only [zero_add] using (show d (φ p) (φ (0+z)) ≤ d (φ p) (φ (0+w)) by
      rw [he 0 z hz,he 0 w hw]; exact hz' w hw)
  · intro p q
    obtain ⟨a,ha,hpa⟩ := small (φ p)
    obtain ⟨b,hb,hqb⟩ := small (φ q)
    have hz := latSub ha hb
    refine ⟨a-b,hz,?_⟩
    rw [he q _ hz]
    have hba : d (φ q + (a-b)) a = d (φ q) b := by
      simpa only [show b+(a-b) = a by abel] using per hn hc (φ q) b (a-b) hz
    refine (tri hn hc (φ p) a _).trans ?_
    change d (φ p) a + d a (φ q + (a-b)) ≤ 200
    have hs : d a (φ q + (a-b)) = d (φ q + (a-b)) a := sym hn hc _ _
    rw [hs,hba]
    linarith
end GraphG

theorem OMA.solution : type_of% @OMA.S_mo_125147.main := by
  constructor
  · intro h
    exact GraphG.impossible 0 le_rfl (Or.inl (h 3 (by decide)))
  · intro h
    obtain ⟨k,hk,hk'⟩ := h 3 (by decide)
    exact GraphG.impossible k hk (Or.inr hk')

