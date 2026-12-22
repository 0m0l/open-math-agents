import OMAStatements.S_mo_360595

namespace OMAProof
open OMA.S_mo_360595

lemma conv_le {q : ℝ} (hq : 1 < q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (a + b) ^ q < 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := (strictConvexOn_rpow hq).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hab
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e1 : (1/2 * a + 1/2 * b) ^ q = (a+b)^q / 2^q := by
    rw [show 1/2*a+1/2*b = (a+b)/2 by ring, Real.div_rpow (by linarith) (by norm_num)]
  have e2 : (2:ℝ)^q = 2^(q-1) * 2 := by
    rw [Real.rpow_sub_one (by norm_num)]; field_simp
  rw [e1, e2] at h
  have : (0:ℝ) < 2^(q-1) := by positivity
  rw [div_lt_iff₀ (by positivity)] at h
  nlinarith

lemma pt_lt {q : ℝ} (hq : 1 < q) {x y : ℝ} (hxy : x + y ≠ 0) :
    |x - y| ^ q < 2 ^ (q - 1) * (|x| ^ q + |y| ^ q) := by
  have hq0 : 0 < q := by linarith
  by_cases h : |x| = |y|
  · have hxy' : x = y := by
      rcases abs_eq_abs.1 h with h | h
      · exact h
      · exact absurd (by linarith) hxy
    subst hxy'
    have hx : x ≠ 0 := by intro h0; apply hxy; simp [h0]
    simp only [sub_self, abs_zero, Real.zero_rpow hq0.ne']
    have : 0 < |x| ^ q := Real.rpow_pos_of_pos (abs_pos.2 hx) q
    positivity
  · calc |x - y| ^ q ≤ (|x| + |y|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq0.le
      _ < _ := conv_le hq (abs_nonneg _) (abs_nonneg _) h

lemma pt_le {q : ℝ} (hq : 1 < q) (x y : ℝ) :
    |x - y| ^ q ≤ 2 ^ (q - 1) * (|x| ^ q + |y| ^ q) := by
  by_cases hxy : x + y = 0
  · have : y = -x := by linarith
    subst this
    have e : |x - -x| = 2 * |x| := by
      rw [show x - -x = 2 * x by ring, abs_mul]; norm_num
    rw [e, abs_neg, Real.mul_rpow (by norm_num) (abs_nonneg _)]
    have e2 : (2:ℝ)^q = 2^(q-1) * 2 := by
      rw [Real.rpow_sub_one (by norm_num)]; field_simp
    rw [e2]; ring_nf; rfl
  · exact (pt_lt hq hxy).le

lemma lp_key {α : Type} {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (u v : lp (fun _ : α => ℝ) p) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 2) :
    u + v = 0 := by
  set q := p.toReal with hqdef
  have hq : 1 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).2 hp1
    simpa using this
  have hq0 : 0 < q := by linarith
  have su := (lp.memℓp u).summable hq0
  have sv := (lp.memℓp v).summable hq0
  have suv := (lp.memℓp (u - v)).summable hq0
  have tu := lp.norm_rpow_eq_tsum hq0 u
  have tv := lp.norm_rpow_eq_tsum hq0 v
  have tuv := lp.norm_rpow_eq_tsum hq0 (u - v)
  rw [hu, Real.one_rpow] at tu
  rw [hv, Real.one_rpow] at tv
  rw [huv] at tuv
  set g : α → ℝ := fun i => 2 ^ (q - 1) * (‖u i‖ ^ q + ‖v i‖ ^ q) - ‖(u - v) i‖ ^ q with hg
  have sg : Summable g := ((su.add sv).mul_left _).sub suv
  have tg : ∑' i, g i = 0 := by
    rw [hg, Summable.tsum_sub ((su.add sv).mul_left _) suv, tsum_mul_left,
      Summable.tsum_add su sv, ← tu, ← tv, ← tuv]
    have e2 : (2:ℝ)^q = 2^(q-1) * 2 := by
      rw [Real.rpow_sub_one (by norm_num)]; field_simp
    rw [e2]; ring
  have gnn : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg, Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply]
    linarith [pt_le hq (u i) (v i)]
  ext i
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_zero, Pi.zero_apply]
  by_contra hne
  have hlt : 0 < g i := by
    simp only [hg, Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply]
    linarith [pt_lt hq hne]
  have := sg.le_tsum i (fun j _ => gnn j)
  linarith


def TSet : Set (WithLp 1 (ℝ × ℝ)) := {z | 0 ≤ z.snd ∧ z.fst * z.snd = 0}

abbrev T : Type := ↥TSet

def mk (a b : ℝ) (h : 0 ≤ b ∧ a * b = 0) : T := ⟨WithLp.toLp 1 (a, b), by simpa [TSet] using h⟩

lemma dist_T (z w : T) : dist z w = |z.1.fst - w.1.fst| + |z.1.snd - w.1.snd| := by
  rw [Subtype.dist_eq, WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq]

@[simp] lemma mk_fst (a b : ℝ) (h) : (mk a b h).1.fst = a := by simp [mk]
@[simp] lemma mk_snd (a b : ℝ) (h) : (mk a b h).1.snd = b := by simp [mk]

lemma T_ext {z w : T} (h1 : z.1.fst = w.1.fst) (h2 : z.1.snd = w.1.snd) : z = w := by
  apply Subtype.ext
  rw [WithLp.ext_iff]
  exact Prod.ext h1 h2

lemma T_prop (z : T) : 0 ≤ z.1.snd ∧ z.1.fst * z.1.snd = 0 := z.2


lemma geo_of_line {X : Type} [MetricSpace X] (e : ℝ → X) (he : ∀ u v, dist (e u) (e v) = |u - v|)
    (a b : ℝ) (x y : X) (hx : x = e a) (hy : y = e b)
    (hcl : ∀ z, dist x z + dist z y = dist x y → ∃ c, z = e c) :
    ∃ γ : ℝ → X, IsGeodesic x y γ ∧
      ∀ γ' : ℝ → X, IsGeodesic x y γ' → Set.EqOn γ' γ (Set.Icc (0:ℝ) (dist x y)) := by
  subst hx hy
  have hD : dist (e a) (e b) = |a - b| := he a b
  set σ : ℝ := if a ≤ b then 1 else -1 with hσ
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hend : a + σ * |a - b| = b := by
    rw [hσ]; split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  refine ⟨fun s => e (a + σ * s), ⟨by simp, by simp only; rw [hD, hend], ?_⟩, ?_⟩
  · intro s _ t _
    simp only
    rw [he, show a + σ * s - (a + σ * t) = σ * (s - t) by ring, abs_mul, hσa, one_mul]
  · rintro γ' ⟨h0, h1, hiso⟩ s hs
    have hD0 : (0:ℝ) ∈ Set.Icc 0 (dist (e a) (e b)) := ⟨le_refl _, dist_nonneg⟩
    have hDD : dist (e a) (e b) ∈ Set.Icc 0 (dist (e a) (e b)) := ⟨dist_nonneg, le_refl _⟩
    have d1 : dist (e a) (γ' s) = s := by
      rw [← h0, hiso 0 hD0 s hs]; simp [abs_of_nonneg hs.1]
    have d2 : dist (γ' s) (e b) = dist (e a) (e b) - s := by
      conv_lhs => rw [← h1]
      rw [hiso s hs _ hDD, abs_of_nonpos (by linarith [hs.2])]; ring
    obtain ⟨c, hc⟩ := hcl (γ' s) (by rw [d1, d2]; ring)
    rw [hc, he] at d1 d2
    rw [hD] at d2 hs
    show γ' s = e (a + σ * s)
    rw [hc]; congr 1
    rw [hσ]; split_ifs with h
    · rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at d2 hs
      rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (c - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        simp only [h1, h2] at d1 d2 <;> linarith [hs.1, hs.2]
    · rw [abs_of_pos (by linarith : 0 < a - b)] at d2 hs
      rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (c - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        simp only [h1, h2] at d1 d2 <;> linarith [hs.1, hs.2]

def e1 (u : ℝ) : T := mk u 0 (by simp)
def e2 (u : ℝ) : T := mk (min u 0) (max u 0)
  ⟨le_max_right _ _, by rcases le_total u 0 with h | h <;> simp [h]⟩
def e3 (u : ℝ) : T := mk (max u 0) (max (-u) 0)
  ⟨le_max_right _ _, by rcases le_total u 0 with h | h <;> simp [h]⟩

lemma he1 (u v : ℝ) : dist (e1 u) (e1 v) = |u - v| := by
  simp [dist_T, e1]

lemma he2 (u v : ℝ) : dist (e2 u) (e2 v) = |u - v| := by
  rw [dist_T]; simp only [e2, mk_fst, mk_snd]
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv <;>
    simp [hu, hv] <;>
    rcases abs_cases (u - v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, abs_of_nonneg, abs_of_nonpos, *] <;>
    linarith

lemma he3 (u v : ℝ) : dist (e3 u) (e3 v) = |u - v| := by
  rw [dist_T]; simp only [e3, mk_fst, mk_snd]
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv <;>
    simp [hu, hv] <;>
    rcases abs_cases (u - v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, abs_of_nonneg, abs_of_nonpos, *] <;>
    (try rw [show -u + v = -(u - v) by ring, abs_neg]) <;> linarith


lemma on_e1 (z : T) (h : z.1.snd = 0) : z = e1 z.1.fst := T_ext (by simp [e1]) (by simp [e1, h])

lemma on_e2 (z : T) (h : z.1.fst ≤ 0) : z = e2 (z.1.fst + z.1.snd) := by
  obtain ⟨h2, h3⟩ := T_prop z
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact T_ext (by simp [e2, h4, h2]) (by simp [e2, h4, h2])
  · exact T_ext (by simp [e2, h4, h]) (by simp [e2, h4, h])

lemma on_e3 (z : T) (h : 0 ≤ z.1.fst) : z = e3 (z.1.fst - z.1.snd) := by
  obtain ⟨h2, h3⟩ := T_prop z
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact T_ext (by simp [e3, h4, h2]) (by simp [e3, h4, h2])
  · exact T_ext (by simp [e3, h4, h]) (by simp [e3, h4, h])

lemma between (x y z : T) (h : dist x z + dist z y = dist x y) :
    |x.1.fst - z.1.fst| + |z.1.fst - y.1.fst| = |x.1.fst - y.1.fst| ∧
    |x.1.snd - z.1.snd| + |z.1.snd - y.1.snd| = |x.1.snd - y.1.snd| := by
  rw [dist_T, dist_T, dist_T] at h
  have a1 := abs_sub_le x.1.fst z.1.fst y.1.fst
  have a2 := abs_sub_le x.1.snd z.1.snd y.1.snd
  constructor <;> linarith

theorem T_ug : UniquelyGeodesic T := by
  intro x y
  obtain ⟨x2, x3⟩ := T_prop x
  obtain ⟨y2, y3⟩ := T_prop y
  by_cases c1 : x.1.snd = 0 ∧ y.1.snd = 0
  · refine geo_of_line e1 he1 _ _ x y (on_e1 x c1.1) (on_e1 y c1.2) ?_
    intro z hz
    obtain ⟨-, b2⟩ := between x y z hz
    have z2 := (T_prop z).1
    rw [c1.1, c1.2] at b2
    simp only [zero_sub, sub_zero, abs_neg, sub_self, abs_zero, abs_of_nonneg z2] at b2
    exact ⟨_, on_e1 z (by linarith)⟩
  by_cases c2 : x.1.fst ≤ 0 ∧ y.1.fst ≤ 0
  · refine geo_of_line e2 he2 _ _ x y (on_e2 x c2.1) (on_e2 y c2.2) ?_
    intro z hz
    obtain ⟨b1, -⟩ := between x y z hz
    refine ⟨_, on_e2 z ?_⟩
    by_contra hc
    push_neg at hc
    rw [abs_of_neg (by linarith [c2.1] : x.1.fst - z.1.fst < 0),
      abs_of_pos (by linarith [c2.2] : 0 < z.1.fst - y.1.fst)] at b1
    rcases abs_cases (x.1.fst - y.1.fst) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [c2.1, c2.2]
  by_cases c3 : 0 ≤ x.1.fst ∧ 0 ≤ y.1.fst
  · refine geo_of_line e3 he3 _ _ x y (on_e3 x c3.1) (on_e3 y c3.2) ?_
    intro z hz
    obtain ⟨b1, -⟩ := between x y z hz
    refine ⟨_, on_e3 z ?_⟩
    by_contra hc
    push_neg at hc
    rw [abs_of_pos (by linarith [c3.1] : 0 < x.1.fst - z.1.fst),
      abs_of_neg (by linarith [c3.2] : z.1.fst - y.1.fst < 0)] at b1
    rcases abs_cases (x.1.fst - y.1.fst) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [c3.1, c3.2]
  exfalso
  apply c1
  have hx : x.1.fst ≠ 0 := by
    intro h
    rcases le_total y.1.fst 0 with h' | h'
    · exact c2 ⟨h.le, h'⟩
    · exact c3 ⟨h.ge, h'⟩
  have hy : y.1.fst ≠ 0 := by
    intro h
    rcases le_total x.1.fst 0 with h' | h'
    · exact c2 ⟨h', h.le⟩
    · exact c3 ⟨h', h.ge⟩
  exact ⟨(mul_eq_zero.1 x3).resolve_left hx, (mul_eq_zero.1 y3).resolve_left hy⟩

theorem T_not_embed {α : Type} {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : T → lp (fun _ : α => ℝ) p) (hf : Isometry f) : False := by
  let a := mk (-1) 0 (by simp)
  let b := mk 1 0 (by simp)
  let o := mk 0 0 (by simp)
  let c := mk 0 1 (by simp)
  have d : ∀ z w : T, ‖f z - f w‖ = |z.1.fst - w.1.fst| + |z.1.snd - w.1.snd| := by
    intro z w; rw [← dist_eq_norm, hf.dist_eq, dist_T]
  have k1 := lp_key hp1 hpt (f b - f o) (f a - f o)
    (by rw [d]; norm_num [b, o]) (by rw [d]; norm_num [a, o])
    (by rw [show f b - f o - (f a - f o) = f b - f a by abel, d]; norm_num [a, b])
  have k2 := lp_key hp1 hpt (f c - f o) (f a - f o)
    (by rw [d]; norm_num [c, o]) (by rw [d]; norm_num [a, o])
    (by rw [show f c - f o - (f a - f o) = f c - f a by abel, d]; norm_num [a, c])
  have hbc : f b = f c := by
    have : f b - f o = f c - f o := by
      rw [eq_neg_of_add_eq_zero_left k1, eq_neg_of_add_eq_zero_left k2]
    simpa using this
  have := d b c
  rw [hbc, sub_self, norm_zero] at this
  norm_num [b, c] at this

end OMAProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360595.main) := by
  intro h
  obtain ⟨p, hp, α, f, h1, h2, hf⟩ := h OMAProof.T OMAProof.T_ug
  exact OMAProof.T_not_embed h1 h2 f hf
