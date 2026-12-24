import OMAStatements.S_e_deg3_emst_ratio

namespace OMA.S_e_deg3_emst_ratio

/- A stronger rooted path theorem is proved first. All lists are labeled
by their positions, so repeated entries require no perturbation. -/

private lemma liftOrder {α β : Type} {f : α → β} {l : List α} {w : List β}
    (h : w.Perm (l.map f)) : ∃ z : List α, z.Perm l ∧ z.map f = w := by
  have hm := List.mem_permutations.mpr h
  rw [← List.map_permutations] at hm
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
  exact ⟨z, List.mem_permutations.mp hz, he⟩

section Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def route : E → List E → ℝ
  | _, [] => 0
  | b, x :: l => dist b x + route x l

private noncomputable def radii (l : List E) : ℝ :=
  (l.map (fun x => ‖x‖)).sum

private noncomputable def credit (l : List E) : ℝ :=
  2 * ‖(l.drop 2).headD 0‖ + radii (l.drop 2)

private def Fails (b : E) (l : List E) : Prop :=
  ∀ w : List E, w.Perm l → 3 / 2 * radii l - credit l / 10000 < route b w

/- Each contracted point carries its restoration distance. Traversing a
vertex costs two restorations except at the last vertex, where it costs one. -/

private noncomputable def lastFee : ℝ → List (E × ℝ) → ℝ
  | s, [] => s
  | _, x :: l => lastFee x.2 l

private def Over (b : E) (l : List (E × ℝ)) : Prop :=
  ∀ w : List (E × ℝ), w.Perm l →
    14999 / 10000 * radii (l.map Prod.fst) + lastFee 0 w <
      route b (w.map Prod.fst) + (l.map Prod.snd).sum / 2

private def MoveOK (x : E × E × ℝ) : Prop :=
  dist x.1 x.2.1 ≤ x.2.2 ∧ ‖x.1‖ = ‖x.2.1‖ + x.2.2

private lemma stayPut (x : E) : MoveOK (x, x, 0) := by
  simp [MoveOK]

private lemma contractTo (x : E) (r : ℝ) (hr : 0 ≤ r) (h : r ≤ ‖x‖) :
    ∃ y : E, ‖y‖ = r ∧ MoveOK (x, y, ‖x‖ - r) := by
  by_cases he : ‖x‖ = 0
  · have hr0 : r = 0 := by linarith
    refine ⟨x, he.trans hr0.symm, ?_⟩
    rw [he, hr0, sub_zero]
    exact stayPut x
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm he)
  let t := r / ‖x‖
  have ht : 0 ≤ t := div_nonneg hr hp.le
  have h1 : t ≤ 1 := (div_le_one hp).mpr h
  have ht' : t * ‖x‖ = r := div_mul_cancel₀ r he
  have hy : ‖t • x‖ = r := by rw [norm_smul, Real.norm_of_nonneg ht, ht']
  refine ⟨t • x, hy, ?_⟩
  unfold MoveOK
  constructor
  · change dist x (t • x) ≤ ‖x‖ - r
    have hs : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    apply le_of_eq
    rw [sub_mul, one_mul, ht']
  · change ‖x‖ = ‖t • x‖ + (‖x‖ - r)
    rw [hy]
    ring

private lemma restoreCost (l : List (E × E × ℝ)) :
    (∀ x ∈ l, MoveOK x) → ∀ (v w : E) (s : ℝ), dist v w ≤ s →
    route v (l.map Prod.fst) ≤ route w ((l.map Prod.snd).map Prod.fst) + s +
      2 * ((l.map Prod.snd).map Prod.snd).sum - lastFee s (l.map Prod.snd) := by
  induction l with
  | nil =>
    intro _ v w s _
    simp [route, lastFee]
  | cons x l ih =>
    intro h v w s hs
    have hx : dist x.1 x.2.1 ≤ x.2.2 := (h x (by simp)).1
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x.1 x.2.1 x.2.2 hx
    simp only [List.map_cons, List.sum_cons, route, lastFee]
    linarith only [hh, hs, hx, dist_triangle v w x.1, dist_triangle_right w x.1 x.2.1]

private lemma restoreRadii (l : List (E × E × ℝ)) :
    (∀ x ∈ l, MoveOK x) →
    radii (l.map Prod.fst) = radii ((l.map Prod.snd).map Prod.fst) +
      ((l.map Prod.snd).map Prod.snd).sum := by
  induction l with
  | nil => simp [radii]
  | cons x l ih =>
    intro h
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : ‖x.1‖ = ‖x.2.1‖ + x.2.2 := (h x (by simp)).2
    simp only [radii, List.map_cons, List.sum_cons] at hh ⊢
    linarith only [hh, hx]

private lemma restoreOrders {b : E} {l : List (E × E × ℝ)}
    (h : ∀ x ∈ l, MoveOK x) (hf : Fails b (l.map Prod.fst))
    (hd : credit (l.map Prod.fst) ≤ radii ((l.map Prod.snd).map Prod.fst)) :
    Over b (l.map Prod.snd) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := liftOrder hw
  have ho := hf (z.map Prod.fst) (hz.map Prod.fst)
  have hc := restoreCost z (fun y hy => h y (hz.mem_iff.mp hy)) b b 0 (dist_self b).le
  have hr := restoreRadii l h
  have he : ((z.map Prod.snd).map Prod.snd).sum = ((l.map Prod.snd).map Prod.snd).sum :=
    ((hz.map Prod.snd).map Prod.snd).sum_eq
  linarith only [ho, hc, hr, he, hd]

private lemma moveTwo {u x y a b : E} {s t : ℝ} {l : List E}
    (hx : MoveOK (x, a, s)) (hy : MoveOK (y, b, t)) (hf : Fails u (x :: y :: l))
    (hl : 2 * ‖l.headD 0‖ ≤ ‖a‖ + ‖b‖) :
    Over u ((a, s) :: (b, t) :: l.map (fun z => (z, 0))) := by
  let items : List (E × E × ℝ) :=
    (x, a, s) :: (y, b, t) :: l.map (fun z => (z, z, 0))
  have good : ∀ w ∈ items, MoveOK w := by
    intro w hw
    simp only [items, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | rfl | ⟨z, _, rfl⟩
    · exact hx
    · exact hy
    · exact stayPut z
  have bad : Fails u (items.map Prod.fst) := by
    simpa [items, Function.comp_def] using hf
  have hd : credit (items.map Prod.fst) ≤ radii ((items.map Prod.snd).map Prod.fst) := by
    simp [items, credit, radii, Function.comp_def] at hl ⊢
    linarith only [hl]
  simpa [items, Function.comp_def] using (restoreOrders good bad hd)

/- The Cauchy inequality is assembled edge by edge. The three arguments
are the linear cost, quadratic energy, and sum of squared weights divided
by energy coefficients. -/

private def CS (w e q : ℝ) : Prop := 0 ≤ e ∧ 0 ≤ q ∧ w ^ 2 ≤ e * q

private lemma oneEdge (d w p : ℝ) (hp : 0 < p) :
    CS (w * d) (p * d ^ 2) (w ^ 2 / p) := by
  refine ⟨mul_nonneg hp.le (sq_nonneg d), div_nonneg (sq_nonneg w) hp.le, ?_⟩
  apply le_of_eq
  field_simp <;> ring

private lemma fuse {w e q x f s : ℝ} (a : CS w e q) (b : CS x f s) :
    CS (w + x) (e + f) (q + s) := by
  obtain ⟨he, hq, hw⟩ := a
  obtain ⟨hf, hs, hx⟩ := b
  have h : (w * x) ^ 2 ≤ (e * s) * (f * q) := by
    rw [mul_pow]
    calc
      _ ≤ (e * q) * (f * s) := mul_le_mul hw hx (sq_nonneg x) (mul_nonneg he hq)
      _ = _ := by ring
  have ht := two_mul_le_add_of_sq_le_mul (mul_nonneg he hs) (mul_nonneg hf hq) h
  refine ⟨add_nonneg he hf, add_nonneg hq hs, ?_⟩
  linear_combination hw + hx + ht

private lemma exclude {w e q : ℝ} (h : CS w e q) (T V K : ℝ) (hq : q ≤ K)
    (he : e ≤ V) (hv : V * K ≤ T ^ 2) (ht : 0 ≤ T) (hw : T < w) : False := by
  have hb := h.2.2.trans ((mul_le_mul he hq h.2.1 (h.1.trans he)).trans hv)
  exact (not_lt_of_ge hb) ((sq_lt_sq₀ ht (ht.trans hw.le)).mpr hw)

private lemma radiusSquare {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : x ^ 2 ≤ y ^ 2 :=
  (sq_le_sq₀ hx (hx.trans hy)).mpr hy

/- Weighted variance with the nonnegative square of the weighted sum removed. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma spread4 (a b c d : E) (x1 x2 x3 x4 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x2 * x3 * dist b c ^ 2 + x2 * x4 * dist b d ^ 2 + x3 * x4 * dist c d ^ 2 ≤
      (x1 + x2 + x3 + x4) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma spread5 (a b c d e : E) (x1 x2 x3 x4 x5 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x2 * x3 * dist b c ^ 2 + x2 * x4 * dist b d ^ 2 +
      x2 * x5 * dist b e ^ 2 + x3 * x4 * dist c d ^ 2 + x3 * x5 * dist c e ^ 2 +
      x4 * x5 * dist d e ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma spread6 (a b c d e f : E) (x1 x2 x3 x4 x5 x6 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x1 * x6 * dist a f ^ 2 + x2 * x3 * dist b c ^ 2 +
      x2 * x4 * dist b d ^ 2 + x2 * x5 * dist b e ^ 2 + x2 * x6 * dist b f ^ 2 +
      x3 * x4 * dist c d ^ 2 + x3 * x5 * dist c e ^ 2 + x3 * x6 * dist c f ^ 2 +
      x4 * x5 * dist d e ^ 2 + x4 * x6 * dist d f ^ 2 + x5 * x6 * dist e f ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5 + x6) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2 +
        x6 * ‖f‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma spread7 (a b c d e f g : E) (x1 x2 x3 x4 x5 x6 x7 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x1 * x6 * dist a f ^ 2 + x1 * x7 * dist a g ^ 2 +
      x2 * x3 * dist b c ^ 2 + x2 * x4 * dist b d ^ 2 + x2 * x5 * dist b e ^ 2 +
      x2 * x6 * dist b f ^ 2 + x2 * x7 * dist b g ^ 2 + x3 * x4 * dist c d ^ 2 +
      x3 * x5 * dist c e ^ 2 + x3 * x6 * dist c f ^ 2 + x3 * x7 * dist c g ^ 2 +
      x4 * x5 * dist d e ^ 2 + x4 * x6 * dist d f ^ 2 + x4 * x7 * dist d g ^ 2 +
      x5 * x6 * dist e f ^ 2 + x5 * x7 * dist e g ^ 2 + x6 * x7 * dist f g ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2 +
        x6 * ‖f‖ ^ 2 + x7 * ‖g‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f + x7 • g‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma spread8 (a b c d e f g h : E) (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x1 * x6 * dist a f ^ 2 + x1 * x7 * dist a g ^ 2 +
      x1 * x8 * dist a h ^ 2 + x2 * x3 * dist b c ^ 2 + x2 * x4 * dist b d ^ 2 +
      x2 * x5 * dist b e ^ 2 + x2 * x6 * dist b f ^ 2 + x2 * x7 * dist b g ^ 2 +
      x2 * x8 * dist b h ^ 2 + x3 * x4 * dist c d ^ 2 + x3 * x5 * dist c e ^ 2 +
      x3 * x6 * dist c f ^ 2 + x3 * x7 * dist c g ^ 2 + x3 * x8 * dist c h ^ 2 +
      x4 * x5 * dist d e ^ 2 + x4 * x6 * dist d f ^ 2 + x4 * x7 * dist d g ^ 2 +
      x4 * x8 * dist d h ^ 2 + x5 * x6 * dist e f ^ 2 + x5 * x7 * dist e g ^ 2 +
      x5 * x8 * dist e h ^ 2 + x6 * x7 * dist f g ^ 2 + x6 * x8 * dist f h ^ 2 +
      x7 * x8 * dist g h ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2 +
        x6 * ‖f‖ ^ 2 + x7 * ‖g‖ ^ 2 + x8 * ‖h‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f + x7 • g +
        x8 • h‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma spread9 (a b c d e f g h i : E) (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x1 * x6 * dist a f ^ 2 + x1 * x7 * dist a g ^ 2 +
      x1 * x8 * dist a h ^ 2 + x1 * x9 * dist a i ^ 2 + x2 * x3 * dist b c ^ 2 +
      x2 * x4 * dist b d ^ 2 + x2 * x5 * dist b e ^ 2 + x2 * x6 * dist b f ^ 2 +
      x2 * x7 * dist b g ^ 2 + x2 * x8 * dist b h ^ 2 + x2 * x9 * dist b i ^ 2 +
      x3 * x4 * dist c d ^ 2 + x3 * x5 * dist c e ^ 2 + x3 * x6 * dist c f ^ 2 +
      x3 * x7 * dist c g ^ 2 + x3 * x8 * dist c h ^ 2 + x3 * x9 * dist c i ^ 2 +
      x4 * x5 * dist d e ^ 2 + x4 * x6 * dist d f ^ 2 + x4 * x7 * dist d g ^ 2 +
      x4 * x8 * dist d h ^ 2 + x4 * x9 * dist d i ^ 2 + x5 * x6 * dist e f ^ 2 +
      x5 * x7 * dist e g ^ 2 + x5 * x8 * dist e h ^ 2 + x5 * x9 * dist e i ^ 2 +
      x6 * x7 * dist f g ^ 2 + x6 * x8 * dist f h ^ 2 + x6 * x9 * dist f i ^ 2 +
      x7 * x8 * dist g h ^ 2 + x7 * x9 * dist g i ^ 2 + x8 * x9 * dist h i ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2 +
        x6 * ‖f‖ ^ 2 + x7 * ‖g‖ ^ 2 + x8 * ‖h‖ ^ 2 + x9 * ‖i‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f + x7 • g +
        x8 • h + x9 • i‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma spread10 (a b c d e f g h i j : E) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ) :
    x1 * x2 * dist a b ^ 2 + x1 * x3 * dist a c ^ 2 + x1 * x4 * dist a d ^ 2 +
      x1 * x5 * dist a e ^ 2 + x1 * x6 * dist a f ^ 2 + x1 * x7 * dist a g ^ 2 +
      x1 * x8 * dist a h ^ 2 + x1 * x9 * dist a i ^ 2 + x1 * x10 * dist a j ^ 2 +
      x2 * x3 * dist b c ^ 2 + x2 * x4 * dist b d ^ 2 + x2 * x5 * dist b e ^ 2 +
      x2 * x6 * dist b f ^ 2 + x2 * x7 * dist b g ^ 2 + x2 * x8 * dist b h ^ 2 +
      x2 * x9 * dist b i ^ 2 + x2 * x10 * dist b j ^ 2 + x3 * x4 * dist c d ^ 2 +
      x3 * x5 * dist c e ^ 2 + x3 * x6 * dist c f ^ 2 + x3 * x7 * dist c g ^ 2 +
      x3 * x8 * dist c h ^ 2 + x3 * x9 * dist c i ^ 2 + x3 * x10 * dist c j ^ 2 +
      x4 * x5 * dist d e ^ 2 + x4 * x6 * dist d f ^ 2 + x4 * x7 * dist d g ^ 2 +
      x4 * x8 * dist d h ^ 2 + x4 * x9 * dist d i ^ 2 + x4 * x10 * dist d j ^ 2 +
      x5 * x6 * dist e f ^ 2 + x5 * x7 * dist e g ^ 2 + x5 * x8 * dist e h ^ 2 +
      x5 * x9 * dist e i ^ 2 + x5 * x10 * dist e j ^ 2 + x6 * x7 * dist f g ^ 2 +
      x6 * x8 * dist f h ^ 2 + x6 * x9 * dist f i ^ 2 + x6 * x10 * dist f j ^ 2 +
      x7 * x8 * dist g h ^ 2 + x7 * x9 * dist g i ^ 2 + x7 * x10 * dist g j ^ 2 +
      x8 * x9 * dist h i ^ 2 + x8 * x10 * dist h j ^ 2 + x9 * x10 * dist i j ^ 2 ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) *
      (x1 * ‖a‖ ^ 2 + x2 * ‖b‖ ^ 2 + x3 * ‖c‖ ^ 2 + x4 * ‖d‖ ^ 2 + x5 * ‖e‖ ^ 2 +
        x6 * ‖f‖ ^ 2 + x7 * ‖g‖ ^ 2 + x8 * ‖h‖ ^ 2 + x9 * ‖i‖ ^ 2 + x10 * ‖j‖ ^ 2) := by
  have hsq := sq_nonneg ‖x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f + x7 • g +
        x8 • h + x9 • i + x10 • j‖
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm] at hsq ⊢
  linear_combination hsq

/- Each mix lemma counts its paths. The corresponding row lemma checks
the distance estimate and a nonnegative quadratic on the radius region. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixA (a b c u : E)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)]) :
    29998 * ‖a‖ / 625 + 29998 * ‖b‖ / 625 + 29998 * ‖c‖ / 625 <
    (((21 * dist a b + 21 * dist a c) + 10 * dist a u) +
      ((22 * dist b c + 11 * dist b u) + 11 * dist c u)) := by
  let f3 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h3 [(a, 0), (b, 0), (c, 0)]
    ((show List.Perm ([0, 1, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p2 := h3 [(b, 0), (c, 0), (a, 0)]
    ((show List.Perm ([1, 2, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  have p3 := h3 [(c, 0), (a, 0), (b, 0)]
    ((show List.Perm ([2, 0, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p4 := h3 [(c, 0), (b, 0), (a, 0)]
    ((show List.Perm ([2, 1, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 ⊢
  linear_combination
    10 * p1 + 11 * p2 + 10 * p3 + 1 * p4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowA (a b c u : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖) (g3 : 0 ≤ ‖c‖)
    (hu : ‖u‖ ≤ 47 * ‖c‖ / 200)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (oneEdge (dist a b) 21 462 (by norm_num))
          (oneEdge (dist a c) 21 462 (by norm_num)))
        (oneEdge (dist a u) 10 378 (by norm_num)))
      (fuse (fuse (oneEdge (dist b c) 22 484 (by norm_num))
          (oneEdge (dist b u) 11 396 (by norm_num)))
        (oneEdge (dist c u) 11 396 (by norm_num))))
  refine exclude hc
    (29998 * ‖a‖ / 625 + 29998 * ‖b‖ / 625 + 29998 * ‖c‖ / 625)
    (1743 * ‖a‖ ^ 2 + 1826 * ‖b‖ ^ 2 + 1826 * ‖c‖ ^ 2 + 1494 * ‖u‖ ^ 2)
    (299/79) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread4 a b c u 21 22 22 18
  · linear_combination
      (446706/79) * radiusSquare (norm_nonneg u) hu +
        (132486432809/246875000) * mul_nonneg g0 g1 +
        (132485965611/246875000) * mul_nonneg g0 g2 +
        (142180573434/30859375) * mul_nonneg g1 g2 +
        (22627292359/246875000) * mul_nonneg g1 g3 +
        (905409389/9875000) * mul_nonneg g2 g3 +
        (1890615383/987500000) * mul_nonneg g3 g3
  · exact mixA a b c u h3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixB (a b c d u v : E)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) :
    1094927 * ‖a‖ / 5000 + 1094927 * ‖b‖ / 5000 + 1094927 * ‖c‖ / 5000 +
      254983 * ‖d‖ / 2500 <
    ((((74 * dist a b + 79 * dist a c) +
          (40 * dist a d + 25 * dist a u)) +
        ((19 * dist a v + 81 * dist b c) + 42 * dist b d)) +
      (((26 * dist b u + 19 * dist b v) + 44 * dist c d) +
        ((27 * dist c u + 20 * dist c v) + 10 * dist d v))) := by
  let f3 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0)] : List (E × ℝ)).getD j (a, 0)
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h3 [(a, 0), (b, 0), (c, 0)]
    ((show List.Perm ([0, 1, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p2 := h3 [(a, 0), (c, 0), (b, 0)]
    ((show List.Perm ([0, 2, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p3 := h3 [(b, 0), (a, 0), (c, 0)]
    ((show List.Perm ([1, 0, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p4 := h3 [(b, 0), (c, 0), (a, 0)]
    ((show List.Perm ([1, 2, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  have p5 := h3 [(c, 0), (a, 0), (b, 0)]
    ((show List.Perm ([2, 0, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p6 := h4 [(a, 0), (c, 0), (d, 0), (b, 0)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p7 := h4 [(b, 0), (c, 0), (d, 0), (a, 0)]
    ((show List.Perm ([1, 2, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p8 := h4 [(c, 0), (b, 0), (d, 0), (a, 0)]
    ((show List.Perm ([2, 1, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p9 := h4 [(d, 0), (a, 0), (c, 0), (b, 0)]
    ((show List.Perm ([3, 0, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p10 := h4 [(d, 0), (b, 0), (a, 0), (c, 0)]
    ((show List.Perm ([3, 1, 0, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p11 := h4 [(d, 0), (c, 0), (b, 0), (a, 0)]
    ((show List.Perm ([3, 2, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  linear_combination
    22 * p1 + 3 * p2 + 16 * p3 + 10 * p4 + 27 * p5 + 19 * p6 + 19 * p7 + 20 * p8 + 1 * p9 +
      3 * p10 + 6 * p11

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowB (a b c d u v : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 200 * ‖d‖ - 47 * ‖c‖) (g4 : 0 ≤ 27 * ‖c‖ - 100 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (hv : ‖v‖ ≤ ‖d‖)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 74 5928 (by norm_num))
            (oneEdge (dist a c) 79 6260 (by norm_num)))
          (fuse (oneEdge (dist a d) 40 5220 (by norm_num))
            (oneEdge (dist a u) 25 3220 (by norm_num))))
        (fuse (fuse (oneEdge (dist a v) 19 2460 (by norm_num))
            (oneEdge (dist b c) 81 6492 (by norm_num)))
          (oneEdge (dist b d) 42 5394 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b u) 26 3360 (by norm_num))
            (oneEdge (dist b v) 19 2542 (by norm_num)))
          (oneEdge (dist c d) 44 5742 (by norm_num)))
        (fuse (fuse (oneEdge (dist c u) 27 3500 (by norm_num))
            (oneEdge (dist c v) 20 2706 (by norm_num)))
          (oneEdge (dist d v) 10 3567 (by norm_num)))))
  refine exclude hc
    (1094927 * ‖a‖ / 5000 + 1094927 * ‖b‖ / 5000 + 1094927 * ‖c‖ / 5000 +
      254983 * ‖d‖ / 2500)
    (28804 * ‖a‖ ^ 2 + 29864 * ‖b‖ ^ 2 + 31556 * ‖c‖ ^ 2 + 27492 * ‖d‖ ^ 2 +
      14980 * ‖u‖ ^ 2 + 12956 * ‖v‖ ^ 2)
    (502/101) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread4 a b c u 46 48 50 70 +
      spread5 a b c d v 60 62 66 87 41
  · linear_combination
      (7519960/101) * radiusSquare (norm_nonneg u) hu +
        (6503912/101) * radiusSquare (norm_nonneg v) hv +
        (103500473674701/25250000000000) * mul_nonneg g0 g0 +
        (37754449711092577/3156250000000) * mul_nonneg g0 g1 +
        (5255549809354469/394531250000) * mul_nonneg g0 g2 +
        (173962103789/250000000000) * mul_nonneg g0 g3 +
        (350783617314629/1578125000000) * mul_nonneg g1 g1 +
        (10576130351555513/98632812500) * mul_nonneg g1 g2 +
        (3576828192407/15625000000) * mul_nonneg g1 g3 +
        (160936151175261/24658203125) * mul_nonneg g2 g2 +
        (14133350665839/31250000000) * mul_nonneg g2 g3 +
        (167338700640811/12625000000000) * mul_nonneg g3 g4
  · exact mixB a b c d u v h3 h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixC (a b c d u v : E)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) :
    644957 * ‖a‖ / 5000 + 644957 * ‖b‖ / 5000 + 644957 * ‖c‖ / 5000 +
      44997 * ‖d‖ / 500 <
    ((((39 * dist a b + 41 * dist a c) +
          (34 * dist a d + 8 * dist a u)) +
        ((16 * dist a v + 43 * dist b c) + 36 * dist b d)) +
      (((9 * dist b u + 16 * dist b v) + 39 * dist c d) +
        ((9 * dist c u + 17 * dist c v) + 11 * dist d v))) := by
  let f3 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0)] : List (E × ℝ)).getD j (a, 0)
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h3 [(a, 0), (b, 0), (c, 0)]
    ((show List.Perm ([0, 1, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p2 := h3 [(b, 0), (a, 0), (c, 0)]
    ((show List.Perm ([1, 0, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p3 := h3 [(b, 0), (c, 0), (a, 0)]
    ((show List.Perm ([1, 2, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  have p4 := h3 [(c, 0), (a, 0), (b, 0)]
    ((show List.Perm ([2, 0, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p5 := h4 [(a, 0), (c, 0), (d, 0), (b, 0)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p6 := h4 [(a, 0), (d, 0), (b, 0), (c, 0)]
    ((show List.Perm ([0, 3, 1, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p7 := h4 [(b, 0), (c, 0), (d, 0), (a, 0)]
    ((show List.Perm ([1, 2, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p8 := h4 [(b, 0), (d, 0), (a, 0), (c, 0)]
    ((show List.Perm ([1, 3, 0, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p9 := h4 [(c, 0), (d, 0), (b, 0), (a, 0)]
    ((show List.Perm ([2, 3, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p10 := h4 [(d, 0), (a, 0), (c, 0), (b, 0)]
    ((show List.Perm ([3, 0, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ⊢
  linear_combination
    8 * p1 + 5 * p2 + 4 * p3 + 9 * p4 + 9 * p5 + 7 * p6 + 13 * p7 + 3 * p8 + 17 * p9 +
      11 * p10

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowC (a b c d u v : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 100 * ‖d‖ - 27 * ‖c‖) (g4 : 0 ≤ 63 * ‖c‖ - 200 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (hv : ‖v‖ ≤ ‖d‖)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 39 2577 (by norm_num))
            (oneEdge (dist a c) 41 2733 (by norm_num)))
          (fuse (oneEdge (dist a d) 34 3645 (by norm_num))
            (oneEdge (dist a u) 8 840 (by norm_num))))
        (fuse (fuse (oneEdge (dist a v) 16 1665 (by norm_num))
            (oneEdge (dist b c) 43 2856 (by norm_num)))
          (oneEdge (dist b d) 36 3807 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b u) 9 880 (by norm_num))
            (oneEdge (dist b v) 16 1739 (by norm_num)))
          (oneEdge (dist c d) 39 4050 (by norm_num)))
        (fuse (fuse (oneEdge (dist c u) 9 920 (by norm_num))
            (oneEdge (dist c v) 17 1850 (by norm_num)))
          (oneEdge (dist d v) 11 2997 (by norm_num)))))
  refine exclude hc
    (644957 * ‖a‖ / 5000 + 644957 * ‖b‖ / 5000 + 644957 * ‖c‖ / 5000 +
      44997 * ‖d‖ / 500)
    (13926 * ‖a‖ ^ 2 + 14552 * ‖b‖ ^ 2 + 15438 * ‖c‖ ^ 2 + 21060 * ‖d‖ ^ 2 +
      4240 * ‖u‖ ^ 2 + 9620 * ‖v‖ ^ 2)
    (91/25) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread4 a b c u 21 22 23 40 +
      spread5 a b c d v 45 47 50 81 37
  · linear_combination
      (77168/5) * radiusSquare (norm_nonneg u) hu +
        (175084/5) * radiusSquare (norm_nonneg v) hv +
        (61658849641/2500000000) * mul_nonneg g0 g0 +
        (3196617743329/625000000) * mul_nonneg g0 g1 +
        (1649150044047/312500000) * mul_nonneg g0 g2 +
        (1496626533/5000000000) * mul_nonneg g0 g3 +
        (3303988648601/625000000) * mul_nonneg g1 g1 +
        (7054978161943/156250000) * mul_nonneg g1 g2 +
        (73301138589/312500000) * mul_nonneg g1 g3 +
        (552340573849/156250000) * mul_nonneg g2 g2 +
        (291707927823/625000000) * mul_nonneg g2 g3 +
        (29752469991/5000000000) * mul_nonneg g3 g4
  · exact mixC a b c d u v h3 h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixD (a b c d u : E)
    (h4 : Over u [(a, 0), (b, 0), (c, 0), (d, 0)]) :
    284981 * ‖a‖ / 5000 + 284981 * ‖b‖ / 5000 + 284981 * ‖c‖ / 5000 +
      284981 * ‖d‖ / 5000 <
    ((((15 * dist a b + 16 * dist a c) + 21 * dist a d) +
        (9 * dist a u + 17 * dist b c)) +
      (((22 * dist b d + 9 * dist b u) + 23 * dist c d) +
        (10 * dist c u + 10 * dist d u))) := by
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, 0), (b, 0), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h4 [(a, 0), (b, 0), (d, 0), (c, 0)]
    ((show List.Perm ([0, 1, 3, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p2 := h4 [(a, 0), (d, 0), (c, 0), (b, 0)]
    ((show List.Perm ([0, 3, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p3 := h4 [(b, 0), (d, 0), (a, 0), (c, 0)]
    ((show List.Perm ([1, 3, 0, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p4 := h4 [(b, 0), (d, 0), (c, 0), (a, 0)]
    ((show List.Perm ([1, 3, 2, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p5 := h4 [(c, 0), (b, 0), (d, 0), (a, 0)]
    ((show List.Perm ([2, 1, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p6 := h4 [(c, 0), (d, 0), (a, 0), (b, 0)]
    ((show List.Perm ([2, 3, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p7 := h4 [(d, 0), (a, 0), (b, 0), (c, 0)]
    ((show List.Perm ([3, 0, 1, 2] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p8 := h4 [(d, 0), (c, 0), (a, 0), (b, 0)]
    ((show List.Perm ([3, 2, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 ⊢
  linear_combination
    4 * p1 + 5 * p2 + 3 * p3 + 6 * p4 + 9 * p5 + 1 * p6 + 3 * p7 + 7 * p8

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowD (a b c d u : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 200 * ‖d‖ - 63 * ‖c‖) (g4 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 15 702 (by norm_num))
            (oneEdge (dist a c) 16 754 (by norm_num)))
          (oneEdge (dist a d) 21 1456 (by norm_num)))
        (fuse (oneEdge (dist a u) 9 650 (by norm_num))
          (oneEdge (dist b c) 17 783 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b d) 22 1512 (by norm_num))
            (oneEdge (dist b u) 9 675 (by norm_num)))
          (oneEdge (dist c d) 23 1624 (by norm_num)))
        (fuse (oneEdge (dist c u) 10 725 (by norm_num))
          (oneEdge (dist d u) 10 1400 (by norm_num)))))
  refine exclude hc
    (284981 * ‖a‖ / 5000 + 284981 * ‖b‖ / 5000 + 284981 * ‖c‖ / 5000 +
      284981 * ‖d‖ / 5000)
    (4238 * ‖a‖ ^ 2 + 4401 * ‖b‖ ^ 2 + 4727 * ‖c‖ ^ 2 + 9128 * ‖d‖ ^ 2 +
      4075 * ‖u‖ ^ 2)
    (304/125) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread5 a b c d u 26 27 29 56 25
  · linear_combination
      (49552/5) * radiusSquare (norm_nonneg u) hu +
        (7035065814409/1000000000000) * mul_nonneg g0 g0 +
        (4050496221749/3906250000) * mul_nonneg g0 g1 +
        (73028813281559/62500000000) * mul_nonneg g0 g2 +
        (10138686387/200000000000) * mul_nonneg g0 g3 +
        (192119839956/244140625) * mul_nonneg g1 g1 +
        (4454712497899/488281250) * mul_nonneg g1 g2 +
        (822280389997/25000000000) * mul_nonneg g1 g3 +
        (13775986651209/15625000000) * mul_nonneg g2 g2 +
        (1634422093607/25000000000) * mul_nonneg g2 g3 +
        (721528229639/125000000000) * mul_nonneg g3 g4
  · exact mixD a b c d u h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixE (a b c u : E) (s : ℝ)
    (h3 : Over u [(a, s), (b, 0), (c, 0)]) :
    104993 * ‖a‖ / 5000 + 104993 * ‖b‖ / 5000 + 104993 * ‖c‖ / 5000 <
    (((8 * dist a b + 9 * dist a c) + 4 * dist a u) +
      ((11 * dist b c + 5 * dist b u) + 5 * dist c u)) := by
  let f3 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, 0), (c, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h3 [(a, s), (b, 0), (c, 0)]
    ((show List.Perm ([0, 1, 2] : List ℕ) [0, 1, 2] by decide).map f3)
  have p2 := h3 [(a, s), (c, 0), (b, 0)]
    ((show List.Perm ([0, 2, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p3 := h3 [(b, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 2, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  have p4 := h3 [(c, 0), (a, s), (b, 0)]
    ((show List.Perm ([2, 0, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p5 := h3 [(c, 0), (b, 0), (a, s)]
    ((show List.Perm ([2, 1, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 ⊢
  linear_combination
    3 * p1 + 1 * p2 + 5 * p3 + 3 * p4 + 2 * p5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowE (a b c u : E) (s : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖b‖) (g1 : 0 ≤ ‖b‖ - ‖c‖)
    (hu : ‖u‖ ≤ ‖c‖ / 4)
    (h3 : Over u [(a, s), (b, 0), (c, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (oneEdge (dist a b) 8 30 (by norm_num))
          (oneEdge (dist a c) 9 35 (by norm_num)))
        (oneEdge (dist a u) 4 25 (by norm_num)))
      (fuse (fuse (oneEdge (dist b c) 11 42 (by norm_num))
          (oneEdge (dist b u) 5 30 (by norm_num)))
        (oneEdge (dist c u) 5 35 (by norm_num))))
  refine exclude hc
    (104993 * ‖a‖ / 5000 + 104993 * ‖b‖ / 5000 + 104993 * ‖c‖ / 5000)
    (115 * ‖a‖ ^ 2 + 138 * ‖b‖ ^ 2 + 161 * ‖c‖ ^ 2 + 115 * ‖u‖ ^ 2)
    (238/25) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread4 a b c u 5 6 7 5
  · rw [hra]
    linear_combination
      (5474/5) * radiusSquare (norm_nonneg u) hu +
        (14221249/2560000) * mul_nonneg g0 g0 +
        (434490637/2000000) * mul_nonneg g0 g1 +
        (3185078281/6250000) * mul_nonneg g1 g1
  · exact mixE a b c u s h3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixF (a b c d u : E) (s : ℝ) (hs : 0 ≤ s)
    (h4 : Over u [(a, s), (b, 0), (c, 0), (d, 0)]) :
    44997 * ‖a‖ / 1250 + 44997 * ‖b‖ / 1250 + 44997 * ‖c‖ / 1250 +
      44997 * ‖d‖ / 1250 <
    ((((7 * dist a b + 10 * dist a c) + 11 * dist a d) +
        (5 * dist a u + 12 * dist b c)) +
      (((14 * dist b d + 6 * dist b u) + 18 * dist c d) +
        (8 * dist c u + 5 * dist d u))) := by
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, 0), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h4 [(a, s), (c, 0), (d, 0), (b, 0)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p2 := h4 [(a, s), (d, 0), (c, 0), (b, 0)]
    ((show List.Perm ([0, 3, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p3 := h4 [(b, 0), (d, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 3, 2, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p4 := h4 [(c, 0), (b, 0), (d, 0), (a, s)]
    ((show List.Perm ([2, 1, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p5 := h4 [(c, 0), (d, 0), (a, s), (b, 0)]
    ((show List.Perm ([2, 3, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p6 := h4 [(d, 0), (a, s), (c, 0), (b, 0)]
    ((show List.Perm ([3, 0, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p7 := h4 [(d, 0), (c, 0), (b, 0), (a, s)]
    ((show List.Perm ([3, 2, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 ⊢
  linear_combination
    3 * p1 + 2 * p2 + 6 * p3 + 5 * p4 + 3 * p5 + 1 * p6 + 4 * p7 + 3 * hs

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowF (a b c d u : E) (s : ℝ) (hs : 0 ≤ s)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖b‖) (g1 : 0 ≤ ‖b‖ - ‖c‖)
    (g2 : 0 ≤ 4 * ‖d‖ - ‖c‖) (g3 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, s), (b, 0), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 7 80 (by norm_num))
            (oneEdge (dist a c) 10 104 (by norm_num)))
          (oneEdge (dist a d) 11 192 (by norm_num)))
        (fuse (oneEdge (dist a u) 5 88 (by norm_num))
          (oneEdge (dist b c) 12 130 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b d) 14 240 (by norm_num))
            (oneEdge (dist b u) 6 110 (by norm_num)))
          (oneEdge (dist c d) 18 312 (by norm_num)))
        (fuse (oneEdge (dist c u) 8 143 (by norm_num))
          (oneEdge (dist d u) 5 264 (by norm_num)))))
  refine exclude hc
    (44997 * ‖a‖ / 1250 + 44997 * ‖b‖ / 1250 + 44997 * ‖c‖ / 1250 +
      44997 * ‖d‖ / 1250)
    (528 * ‖a‖ ^ 2 + 660 * ‖b‖ ^ 2 + 858 * ‖c‖ ^ 2 + 1584 * ‖d‖ ^ 2 + 726 * ‖u‖ ^ 2)
    (177/28) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread5 a b c d u 8 10 13 24 11
  · rw [hra]
    linear_combination
      (64251/14) * radiusSquare (norm_nonneg u) hu +
        (31459702437/87500000) * mul_nonneg g0 g1 +
        (11115020345967/192500000000) * mul_nonneg g0 g2 +
        (19181610927/1925000000) * mul_nonneg g0 g3 +
        (3632183377299/3007812500) * mul_nonneg g1 g2 +
        (5736212973/60156250) * mul_nonneg g1 g3 +
        (20791676241/156250000) * mul_nonneg g2 g3
  · exact mixF a b c d u s hs h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixG (a b c u : E) (s t : ℝ)
    (h3 : Over u [(a, s), (b, t), (c, 0)]) :
    164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000 <
    (((10 * dist a b + 17 * dist a c) + 6 * dist a u) +
      ((17 * dist b c + 6 * dist b u) + 10 * dist c u)) := by
  let f3 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h3 [(a, s), (c, 0), (b, t)]
    ((show List.Perm ([0, 2, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p2 := h3 [(b, t), (c, 0), (a, s)]
    ((show List.Perm ([1, 2, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  have p3 := h3 [(c, 0), (a, s), (b, t)]
    ((show List.Perm ([2, 0, 1] : List ℕ) [0, 1, 2] by decide).map f3)
  have p4 := h3 [(c, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 1, 0] : List ℕ) [0, 1, 2] by decide).map f3)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 ⊢
  linear_combination
    6 * p1 + 6 * p2 + 5 * p3 + 5 * p4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowG (a b c u : E) (s t : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (hrb : ‖b‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 4)
    (h3 : Over u [(a, s), (b, t), (c, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (oneEdge (dist a b) 10 49 (by norm_num))
          (oneEdge (dist a c) 17 77 (by norm_num)))
        (oneEdge (dist a u) 6 49 (by norm_num)))
      (fuse (fuse (oneEdge (dist b c) 17 77 (by norm_num))
          (oneEdge (dist b u) 6 49 (by norm_num)))
        (oneEdge (dist c u) 10 77 (by norm_num))))
  refine exclude hc
    (164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000)
    (224 * ‖a‖ ^ 2 + 224 * ‖b‖ ^ 2 + 352 * ‖c‖ ^ 2 + 224 * ‖u‖ ^ 2)
    (234/19) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread4 a b c u 7 7 11 7
  · rw [hra, hrb]
    linear_combination
      (52416/19) * radiusSquare (norm_nonneg u) hu +
        (79019458531/7600000000) * mul_nonneg g0 g0
  · exact mixG a b c u s t h3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixH (a b c d u : E) (s t : ℝ)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) :
    164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000 +
      164989 * ‖d‖ / 5000 <
    ((((7 * dist a b + 10 * dist a c) + 11 * dist a d) +
        (5 * dist a u + 10 * dist b c)) +
      (((11 * dist b d + 5 * dist b u) + 17 * dist c d) +
        (7 * dist c u + 5 * dist d u))) := by
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h4 [(a, s), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p2 := h4 [(a, s), (d, 0), (c, 0), (b, t)]
    ((show List.Perm ([0, 3, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p3 := h4 [(b, t), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 2, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p4 := h4 [(c, 0), (a, s), (d, 0), (b, t)]
    ((show List.Perm ([2, 0, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p5 := h4 [(c, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 3, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p6 := h4 [(d, 0), (b, t), (c, 0), (a, s)]
    ((show List.Perm ([3, 1, 2, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p7 := h4 [(d, 0), (c, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 2, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 ⊢
  linear_combination
    2 * p1 + 3 * p2 + 5 * p3 + 3 * p4 + 4 * p5 + 2 * p6 + 3 * p7

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowH (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (hrb : ‖b‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 4 * ‖d‖ - ‖c‖)
    (g1 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 7 16 (by norm_num))
            (oneEdge (dist a c) 10 24 (by norm_num)))
          (oneEdge (dist a d) 11 44 (by norm_num)))
        (fuse (oneEdge (dist a u) 5 20 (by norm_num))
          (oneEdge (dist b c) 10 24 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b d) 11 44 (by norm_num))
            (oneEdge (dist b u) 5 20 (by norm_num)))
          (oneEdge (dist c d) 17 66 (by norm_num)))
        (fuse (oneEdge (dist c u) 7 30 (by norm_num))
          (oneEdge (dist d u) 5 55 (by norm_num)))))
  refine exclude hc
    (164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000 +
      164989 * ‖d‖ / 5000)
    (120 * ‖a‖ ^ 2 + 120 * ‖b‖ ^ 2 + 180 * ‖c‖ ^ 2 + 330 * ‖d‖ ^ 2 + 150 * ‖u‖ ^ 2)
    (207/8) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread5 a b c d u 4 4 6 11 5
  · rw [hra, hrb]
    linear_combination
      (15525/4) * radiusSquare (norm_nonneg u) hu +
        (15850363038841/48400000000) * mul_nonneg g0 g0 +
        (614246045767/3025000000) * mul_nonneg g0 g1 +
        (4519010929/756250000) * mul_nonneg g1 g1
  · exact mixH a b c d u s t h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixI (a b c d u : E) (s t : ℝ)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) :
    164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000 +
      164989 * ‖d‖ / 5000 <
    ((((7 * dist a b + 10 * dist a c) + 11 * dist a d) +
        (5 * dist a u + 10 * dist b c)) +
      (((11 * dist b d + 5 * dist b u) + 17 * dist c d) +
        (7 * dist c u + 5 * dist d u))) := by
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h4 [(a, s), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p2 := h4 [(b, t), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 2, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p3 := h4 [(c, 0), (d, 0), (a, s), (b, t)]
    ((show List.Perm ([2, 3, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p4 := h4 [(c, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 3, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p5 := h4 [(d, 0), (a, s), (c, 0), (b, t)]
    ((show List.Perm ([3, 0, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 ⊢
  linear_combination
    5 * p1 + 5 * p2 + 1 * p3 + 6 * p4 + 5 * p5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowI (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 25 * ‖d‖ - 9 * ‖c‖)
    (g1 : 0 ≤ 13 * ‖c‖ - 20 * ‖d‖) (hu : ‖u‖ ≤ 3 * ‖c‖ / 10)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 7 36 (by norm_num))
            (oneEdge (dist a c) 10 48 (by norm_num)))
          (oneEdge (dist a d) 11 78 (by norm_num)))
        (fuse (oneEdge (dist a u) 5 36 (by norm_num))
          (oneEdge (dist b c) 10 48 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b d) 11 78 (by norm_num))
            (oneEdge (dist b u) 5 36 (by norm_num)))
          (oneEdge (dist c d) 17 104 (by norm_num)))
        (fuse (oneEdge (dist c u) 7 48 (by norm_num))
          (oneEdge (dist d u) 5 78 (by norm_num)))))
  refine exclude hc
    (164989 * ‖a‖ / 5000 + 164989 * ‖b‖ / 5000 + 164989 * ‖c‖ / 5000 +
      164989 * ‖d‖ / 5000)
    (234 * ‖a‖ ^ 2 + 234 * ‖b‖ ^ 2 + 312 * ‖c‖ ^ 2 + 507 * ‖d‖ ^ 2 + 234 * ‖u‖ ^ 2)
    (99/7) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread5 a b c d u 6 6 8 13 6
  · rw [hra, hrb]
    linear_combination
      (23166/7) * radiusSquare (norm_nonneg u) hu +
        (10323944623663/3679375000000) * mul_nonneg g0 g0 +
        (7580954018451/459921875000) * mul_nonneg g0 g1 +
        (233587532277/229960937500) * mul_nonneg g1 g1
  · exact mixI a b c d u s t h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixJ (a b c d u : E) (s t : ℝ)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) :
    134991 * ‖a‖ / 2500 + 134991 * ‖b‖ / 2500 + 134991 * ‖c‖ / 2500 +
      134991 * ‖d‖ / 2500 <
    ((((12 * dist a b + 18 * dist a c) + 17 * dist a d) +
        (7 * dist a u + 17 * dist b c)) +
      (((18 * dist b d + 7 * dist b u) + 26 * dist c d) +
        (11 * dist c u + 11 * dist d u))) := by
  let f4 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h4 [(a, s), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 2, 3, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p2 := h4 [(b, t), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 2, 3, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p3 := h4 [(c, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 3, 1, 0] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p4 := h4 [(d, 0), (a, s), (c, 0), (b, t)]
    ((show List.Perm ([3, 0, 2, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  have p5 := h4 [(d, 0), (c, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 2, 0, 1] : List ℕ) [0, 1, 2, 3] by decide).map f4)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 ⊢
  linear_combination
    7 * p1 + 7 * p2 + 11 * p3 + 10 * p4 + 1 * p5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowJ (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 20 * ‖d‖ - 13 * ‖c‖) (g1 : 0 ≤ ‖c‖ - ‖d‖)
    (hu : ‖u‖ ≤ 17 * ‖c‖ / 50)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 12 196 (by norm_num))
            (oneEdge (dist a c) 18 266 (by norm_num)))
          (oneEdge (dist a d) 17 280 (by norm_num)))
        (fuse (oneEdge (dist a u) 7 182 (by norm_num))
          (oneEdge (dist b c) 17 266 (by norm_num))))
      (fuse (fuse (fuse (oneEdge (dist b d) 18 280 (by norm_num))
            (oneEdge (dist b u) 7 182 (by norm_num)))
          (oneEdge (dist c d) 26 380 (by norm_num)))
        (fuse (oneEdge (dist c u) 11 247 (by norm_num))
          (oneEdge (dist d u) 11 260 (by norm_num)))))
  refine exclude hc
    (134991 * ‖a‖ / 2500 + 134991 * ‖b‖ / 2500 + 134991 * ‖c‖ / 2500 +
      134991 * ‖d‖ / 2500)
    (1120 * ‖a‖ ^ 2 + 1120 * ‖b‖ ^ 2 + 1520 * ‖c‖ ^ 2 + 1600 * ‖d‖ ^ 2 +
      1040 * ‖u‖ ^ 2)
    (1012/119) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread5 a b c d u 14 14 19 20 13
  · rw [hra, hrb]
    linear_combination
      (1052480/119) * radiusSquare (norm_nonneg u) hu +
        (2084789639/2277734375) * mul_nonneg g0 g0 +
        (2697382293647/4555468750) * mul_nonneg g0 g1 +
        (28614319436231/36443750000) * mul_nonneg g1 g1
  · exact mixJ a b c d u s t h4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixK (a b c d e u : E) (s t : ℝ)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) :
    44997 * ‖a‖ / 1250 + 44997 * ‖b‖ / 1250 + 44997 * ‖c‖ / 1250 +
      44997 * ‖d‖ / 1250 + 44997 * ‖e‖ / 1250 <
    ((((6 * dist a b + 8 * dist a c) +
          (9 * dist a d + 9 * dist a e)) +
        ((4 * dist a u + 8 * dist b c) +
          (9 * dist b d + 9 * dist b e))) +
      (((4 * dist b u + 13 * dist c d) +
          (13 * dist c e + 6 * dist c u)) +
        ((12 * dist d e + 5 * dist d u) + 5 * dist e u))) := by
  let f5 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h5 [(a, s), (e, 0), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 4, 2, 3, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p2 := h5 [(b, t), (d, 0), (c, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 3, 2, 4, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p3 := h5 [(b, t), (d, 0), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 3, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p4 := h5 [(b, t), (e, 0), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p5 := h5 [(c, 0), (a, s), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([2, 0, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p6 := h5 [(c, 0), (b, t), (d, 0), (e, 0), (a, s)]
    ((show List.Perm ([2, 1, 3, 4, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p7 := h5 [(d, 0), (c, 0), (e, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 2, 4, 0, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p8 := h5 [(d, 0), (e, 0), (b, t), (c, 0), (a, s)]
    ((show List.Perm ([3, 4, 1, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p9 := h5 [(e, 0), (c, 0), (b, t), (d, 0), (a, s)]
    ((show List.Perm ([4, 2, 1, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p10 := h5 [(e, 0), (d, 0), (c, 0), (b, t), (a, s)]
    ((show List.Perm ([4, 3, 2, 1, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ⊢
  linear_combination
    4 * p1 + 1 * p2 + 1 * p3 + 2 * p4 + 5 * p5 + 1 * p6 + 3 * p7 + 2 * p8 + 2 * p9 + 3 * p10

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowK (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 25 * ‖d‖ - 9 * ‖c‖)
    (g1 : 0 ≤ 13 * ‖c‖ - 20 * ‖d‖) (g2 : 0 ≤ 10 * ‖e‖ - 3 * ‖c‖) (g3 : 0 ≤ ‖d‖ - ‖e‖)
    (hu : ‖u‖ ≤ ‖e‖) (hcap : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 6 81 (by norm_num))
            (oneEdge (dist a c) 8 117 (by norm_num)))
          (fuse (oneEdge (dist a d) 9 180 (by norm_num))
            (oneEdge (dist a e) 9 189 (by norm_num))))
        (fuse (fuse (oneEdge (dist a u) 4 90 (by norm_num))
            (oneEdge (dist b c) 8 117 (by norm_num)))
          (fuse (oneEdge (dist b d) 9 180 (by norm_num))
            (oneEdge (dist b e) 9 189 (by norm_num)))))
      (fuse (fuse (fuse (oneEdge (dist b u) 4 90 (by norm_num))
            (oneEdge (dist c d) 13 260 (by norm_num)))
          (fuse (oneEdge (dist c e) 13 273 (by norm_num))
            (oneEdge (dist c u) 6 130 (by norm_num))))
        (fuse (fuse (oneEdge (dist d e) 12 420 (by norm_num))
            (oneEdge (dist d u) 5 200 (by norm_num)))
          (oneEdge (dist e u) 5 210 (by norm_num)))))
  refine exclude hc
    (44997 * ‖a‖ / 1250 + 44997 * ‖b‖ / 1250 + 44997 * ‖c‖ / 1250 +
      44997 * ‖d‖ / 1250 + 44997 * ‖e‖ / 1250)
    (738 * ‖a‖ ^ 2 + 738 * ‖b‖ ^ 2 + 1066 * ‖c‖ ^ 2 + 1640 * ‖d‖ ^ 2 + 1722 * ‖e‖ ^ 2 +
      820 * ‖u‖ ^ 2)
    (81/14) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread6 a b c d e u 9 9 13 20 21 10
  · rw [hra, hrb]
    rcases le_total (25 * ‖e‖) (11 * ‖c‖) with hsmall | hlarge
    · have g4 : 0 ≤ 11 * ‖c‖ - 25 * ‖e‖ := sub_nonneg.mpr hsmall
      linear_combination
        (33210/7) * radiusSquare (norm_nonneg u) hu +
          (169821374739/13876953125) * mul_nonneg g0 g1 +
          (779979903183/11101562500) * mul_nonneg g0 g3 +
          (297387978507/388554687500) * mul_nonneg g1 g1 +
          (32145350632077/155421875000) * mul_nonneg g1 g3 +
          (113399108493/5359375000) * mul_nonneg g2 g3 +
          (176857610898/3349609375) * mul_nonneg g2 g4
    · have g4 : 0 ≤ 25 * ‖e‖ - 11 * ‖c‖ := sub_nonneg.mpr hlarge
      linear_combination
        (33210/7) * radiusSquare (norm_nonneg u) hcap +
          (6840813986001/555078125000) * mul_nonneg g0 g1 +
          (63315370431/13876953125) * mul_nonneg g0 g2 +
          (4508824435209/44406250000) * mul_nonneg g1 g3 +
          (1466499190113/79296875000) * mul_nonneg g1 g4 +
          (2438287854741/10718750000) * mul_nonneg g2 g3 +
          (1370367596817/5359375000) * mul_nonneg g3 g4
  · exact mixK a b c d e u s t h5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixL (a b c d e u : E) (s t : ℝ)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) :
    464969 * ‖a‖ / 5000 + 464969 * ‖b‖ / 5000 + 464969 * ‖c‖ / 5000 +
      464969 * ‖d‖ / 5000 + 464969 * ‖e‖ / 5000 <
    ((((16 * dist a b + 22 * dist a c) +
          (22 * dist a d + 23 * dist a e)) +
        ((10 * dist a u + 22 * dist b c) +
          (22 * dist b d + 23 * dist b e))) +
      (((10 * dist b u + 32 * dist c d) +
          (33 * dist c e + 15 * dist c u)) +
        ((33 * dist d e + 15 * dist d u) + 12 * dist e u))) := by
  let f5 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h5 [(a, s), (e, 0), (d, 0), (c, 0), (b, t)]
    ((show List.Perm ([0, 4, 3, 2, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p2 := h5 [(b, t), (d, 0), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 3, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p3 := h5 [(b, t), (e, 0), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p4 := h5 [(c, 0), (a, s), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([2, 0, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p5 := h5 [(c, 0), (e, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 4, 3, 1, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p6 := h5 [(d, 0), (b, t), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([3, 1, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p7 := h5 [(d, 0), (c, 0), (b, t), (e, 0), (a, s)]
    ((show List.Perm ([3, 2, 1, 4, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p8 := h5 [(d, 0), (c, 0), (e, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 2, 4, 0, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p9 := h5 [(e, 0), (b, t), (d, 0), (c, 0), (a, s)]
    ((show List.Perm ([4, 1, 3, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p10 := h5 [(e, 0), (c, 0), (b, t), (d, 0), (a, s)]
    ((show List.Perm ([4, 2, 1, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p11 := h5 [(e, 0), (d, 0), (c, 0), (b, t), (a, s)]
    ((show List.Perm ([4, 3, 2, 1, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  linear_combination
    10 * p1 + 6 * p2 + 4 * p3 + 11 * p4 + 4 * p5 + 2 * p6 + 3 * p7 + 10 * p8 + 3 * p9 +
      7 * p10 + 2 * p11

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowL (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 20 * ‖d‖ - 13 * ‖c‖) (g1 : 0 ≤ ‖c‖ - ‖d‖)
    (g2 : 0 ≤ 50 * ‖e‖ - 17 * ‖c‖) (g3 : 0 ≤ 13 * ‖c‖ - 20 * ‖e‖) (hu : ‖u‖ ≤ ‖e‖)
    (hcap : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 16 841 (by norm_num))
            (oneEdge (dist a c) 22 1160 (by norm_num)))
          (fuse (oneEdge (dist a d) 22 1189 (by norm_num))
            (oneEdge (dist a e) 23 1769 (by norm_num))))
        (fuse (fuse (oneEdge (dist a u) 10 812 (by norm_num))
            (oneEdge (dist b c) 22 1160 (by norm_num)))
          (fuse (oneEdge (dist b d) 22 1189 (by norm_num))
            (oneEdge (dist b e) 23 1769 (by norm_num)))))
      (fuse (fuse (fuse (oneEdge (dist b u) 10 812 (by norm_num))
            (oneEdge (dist c d) 32 1640 (by norm_num)))
          (fuse (oneEdge (dist c e) 33 2440 (by norm_num))
            (oneEdge (dist c u) 15 1120 (by norm_num))))
        (fuse (fuse (oneEdge (dist d e) 33 2501 (by norm_num))
            (oneEdge (dist d u) 15 1148 (by norm_num)))
          (oneEdge (dist e u) 12 1708 (by norm_num)))))
  refine exclude hc
    (464969 * ‖a‖ / 5000 + 464969 * ‖b‖ / 5000 + 464969 * ‖c‖ / 5000 +
      464969 * ‖d‖ / 5000 + 464969 * ‖e‖ / 5000)
    (6612 * ‖a‖ ^ 2 + 6612 * ‖b‖ ^ 2 + 9120 * ‖c‖ ^ 2 + 9348 * ‖d‖ ^ 2 +
      13908 * ‖e‖ ^ 2 + 6384 * ‖u‖ ^ 2)
    (378/79) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread6 a b c d e u 29 29 40 41 61 28
  · rw [hra, hrb]
    rcases le_total (25 * ‖e‖) (11 * ‖c‖) with hsmall | hlarge
    · have g4 : 0 ≤ 11 * ‖c‖ - 25 * ‖e‖ := sub_nonneg.mpr hsmall
      linear_combination
        (2413152/79) * radiusSquare (norm_nonneg u) hu +
          (71259102494081/39500000000) * mul_nonneg g0 g1 +
          (16355922317113/30612500000000) * mul_nonneg g0 g3 +
          (2467829729556907/128572500000000) * mul_nonneg g1 g3 +
          (142056253559501/207375000000) * mul_nonneg g1 g4 +
          (275583290163751/214287500000000) * mul_nonneg g2 g3 +
          (1494174890435523/21428750000000) * mul_nonneg g2 g4
    · have g4 : 0 ≤ 25 * ‖e‖ - 11 * ‖c‖ := sub_nonneg.mpr hlarge
      linear_combination
        (2413152/79) * radiusSquare (norm_nonneg u) hcap +
          (71259102494081/39500000000) * mul_nonneg g0 g1 +
          (807818931959019/4285750000000000) * mul_nonneg g0 g2 +
          (348647577569473/9875000000000) * mul_nonneg g0 g4 +
          (11696620444231/1071437500000) * mul_nonneg g1 g2 +
          (1053008812975829/612250000000000) * mul_nonneg g2 g3 +
          (34395832960189281/306125000000000) * mul_nonneg g3 g4
  · exact mixL a b c d e u s t h5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma mixM (a b c d e u : E) (s t : ℝ)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) :
    134991 * ‖a‖ / 2500 + 134991 * ‖b‖ / 2500 + 134991 * ‖c‖ / 2500 +
      134991 * ‖d‖ / 2500 + 134991 * ‖e‖ / 2500 <
    ((((9 * dist a b + 13 * dist a c) +
          (13 * dist a d + 13 * dist a e)) +
        ((6 * dist a u + 13 * dist b c) +
          (13 * dist b d + 13 * dist b e))) +
      (((6 * dist b u + 19 * dist c d) +
          (19 * dist c e + 8 * dist c u)) +
        ((19 * dist d e + 8 * dist d u) + 8 * dist e u))) := by
  let f5 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h5 [(a, s), (d, 0), (e, 0), (c, 0), (b, t)]
    ((show List.Perm ([0, 3, 4, 2, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p2 := h5 [(a, s), (e, 0), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 4, 2, 3, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p3 := h5 [(b, t), (d, 0), (c, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 3, 2, 4, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p4 := h5 [(b, t), (d, 0), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 3, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p5 := h5 [(b, t), (e, 0), (c, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p6 := h5 [(c, 0), (a, s), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([2, 0, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p7 := h5 [(d, 0), (c, 0), (e, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 2, 4, 0, 1] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p8 := h5 [(d, 0), (e, 0), (b, t), (c, 0), (a, s)]
    ((show List.Perm ([3, 4, 1, 2, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p9 := h5 [(e, 0), (c, 0), (b, t), (d, 0), (a, s)]
    ((show List.Perm ([4, 2, 1, 3, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  have p10 := h5 [(e, 0), (d, 0), (c, 0), (b, t), (a, s)]
    ((show List.Perm ([4, 3, 2, 1, 0] : List ℕ) [0, 1, 2, 3, 4] by decide).map f5)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ⊢
  linear_combination
    1 * p1 + 5 * p2 + 4 * p3 + 1 * p4 + 1 * p5 + 8 * p6 + 4 * p7 + 4 * p8 + 3 * p9 + 5 * p10

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma rowM (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ 20 * ‖e‖ - 13 * ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 2)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (oneEdge (dist a b) 9 289 (by norm_num))
            (oneEdge (dist a c) 13 391 (by norm_num)))
          (fuse (oneEdge (dist a d) 13 408 (by norm_num))
            (oneEdge (dist a e) 13 442 (by norm_num))))
        (fuse (fuse (oneEdge (dist a u) 6 255 (by norm_num))
            (oneEdge (dist b c) 13 391 (by norm_num)))
          (fuse (oneEdge (dist b d) 13 408 (by norm_num))
            (oneEdge (dist b e) 13 442 (by norm_num)))))
      (fuse (fuse (fuse (oneEdge (dist b u) 6 255 (by norm_num))
            (oneEdge (dist c d) 19 552 (by norm_num)))
          (fuse (oneEdge (dist c e) 19 598 (by norm_num))
            (oneEdge (dist c u) 8 345 (by norm_num))))
        (fuse (fuse (oneEdge (dist d e) 19 624 (by norm_num))
            (oneEdge (dist d u) 8 360 (by norm_num)))
          (oneEdge (dist e u) 8 390 (by norm_num)))))
  refine exclude hc
    (134991 * ‖a‖ / 2500 + 134991 * ‖b‖ / 2500 + 134991 * ‖c‖ / 2500 +
      134991 * ‖d‖ / 2500 + 134991 * ‖e‖ / 2500)
    (2074 * ‖a‖ ^ 2 + 2074 * ‖b‖ ^ 2 + 2806 * ‖c‖ ^ 2 + 2928 * ‖d‖ ^ 2 +
      3172 * ‖e‖ ^ 2 + 1830 * ‖u‖ ^ 2)
    (70/13) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread6 a b c d e u 17 17 23 24 26 15
  · rw [hra, hrb]
    linear_combination
      (128100/13) * radiusSquare (norm_nonneg u) hu +
        (1008104536997/995312500) * mul_nonneg g0 g0 +
        (15035625800947/995312500) * mul_nonneg g0 g1 +
        (231979175279/199062500) * mul_nonneg g0 g2 +
        (4948862197397/3981250000) * mul_nonneg g1 g1 +
        (328812227929/398125000) * mul_nonneg g1 g2 +
        (442161053/159250000) * mul_nonneg g2 g2
  · exact mixM a b c d e u s t h5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 20000000 in
private lemma mixN (a b c d e f u : E) (s t : ℝ)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) :
    584961 * ‖a‖ / 5000 + 584961 * ‖b‖ / 5000 + 584961 * ‖c‖ / 5000 +
      584961 * ‖d‖ / 5000 + 584961 * ‖e‖ / 5000 + 584961 * ‖f‖ / 5000 <
    (((((15 * dist a b + 22 * dist a c) + 21 * dist a d) +
          ((24 * dist a e + 24 * dist a f) + 11 * dist a u)) +
        (((21 * dist b c + 22 * dist b d) + 24 * dist b e) +
          (24 * dist b f + 11 * dist b u))) +
      ((((32 * dist c d + 33 * dist c e) + 33 * dist c f) +
          (15 * dist c u + 33 * dist d e)) +
        (((33 * dist d f + 15 * dist d u) + 29 * dist e f) +
          (13 * dist e u + 13 * dist f u)))) := by
  let f6 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h6 [(a, s), (c, 0), (f, 0), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([0, 2, 5, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p2 := h6 [(a, s), (d, 0), (c, 0), (e, 0), (f, 0), (b, t)]
    ((show List.Perm ([0, 3, 2, 4, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p3 := h6 [(a, s), (f, 0), (d, 0), (c, 0), (e, 0), (b, t)]
    ((show List.Perm ([0, 5, 3, 2, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p4 := h6 [(b, t), (d, 0), (c, 0), (f, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 3, 2, 5, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p5 := h6 [(b, t), (f, 0), (d, 0), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 5, 3, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p6 := h6 [(c, 0), (d, 0), (f, 0), (b, t), (e, 0), (a, s)]
    ((show List.Perm ([2, 3, 5, 1, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p7 := h6 [(c, 0), (e, 0), (f, 0), (a, s), (d, 0), (b, t)]
    ((show List.Perm ([2, 4, 5, 0, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p8 := h6 [(c, 0), (f, 0), (e, 0), (d, 0), (a, s), (b, t)]
    ((show List.Perm ([2, 5, 4, 3, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p9 := h6 [(d, 0), (c, 0), (a, s), (f, 0), (e, 0), (b, t)]
    ((show List.Perm ([3, 2, 0, 5, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p10 := h6 [(d, 0), (e, 0), (a, s), (f, 0), (c, 0), (b, t)]
    ((show List.Perm ([3, 4, 0, 5, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p11 := h6 [(d, 0), (f, 0), (e, 0), (a, s), (c, 0), (b, t)]
    ((show List.Perm ([3, 5, 4, 0, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p12 := h6 [(e, 0), (a, s), (d, 0), (c, 0), (f, 0), (b, t)]
    ((show List.Perm ([4, 0, 3, 2, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p13 := h6 [(e, 0), (b, t), (c, 0), (f, 0), (d, 0), (a, s)]
    ((show List.Perm ([4, 1, 2, 5, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p14 := h6 [(e, 0), (d, 0), (c, 0), (b, t), (f, 0), (a, s)]
    ((show List.Perm ([4, 3, 2, 1, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p15 := h6 [(f, 0), (c, 0), (e, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([5, 2, 4, 3, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p16 := h6 [(f, 0), (e, 0), (a, s), (d, 0), (c, 0), (b, t)]
    ((show List.Perm ([5, 4, 0, 3, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 ⊢
  linear_combination
    3 * p1 + 3 * p2 + 5 * p3 + 4 * p4 + 7 * p5 + 6 * p6 + 6 * p7 + 3 * p8 + 5 * p9 + 3 * p10 +
      7 * p11 + 3 * p12 + 5 * p13 + 5 * p14 + 12 * p15 + 1 * p16

set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
private lemma rowN (a b c d e f u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ 13 * ‖c‖ - 20 * ‖e‖) (g4 : 0 ≤ 25 * ‖f‖ - 11 * ‖c‖)
    (hu : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (fuse (oneEdge (dist a b) 15 144 (by norm_num))
              (oneEdge (dist a c) 22 192 (by norm_num)))
            (oneEdge (dist a d) 21 228 (by norm_num)))
          (fuse (fuse (oneEdge (dist a e) 24 300 (by norm_num))
              (oneEdge (dist a f) 24 300 (by norm_num)))
            (oneEdge (dist a u) 11 144 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist b c) 21 192 (by norm_num))
              (oneEdge (dist b d) 22 228 (by norm_num)))
            (oneEdge (dist b e) 24 300 (by norm_num)))
          (fuse (oneEdge (dist b f) 24 300 (by norm_num))
            (oneEdge (dist b u) 11 144 (by norm_num)))))
      (fuse (fuse (fuse (fuse (oneEdge (dist c d) 32 304 (by norm_num))
              (oneEdge (dist c e) 33 400 (by norm_num)))
            (oneEdge (dist c f) 33 400 (by norm_num)))
          (fuse (oneEdge (dist c u) 15 192 (by norm_num))
            (oneEdge (dist d e) 33 475 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist d f) 33 475 (by norm_num))
              (oneEdge (dist d u) 15 228 (by norm_num)))
            (oneEdge (dist e f) 29 625 (by norm_num)))
          (fuse (oneEdge (dist e u) 13 300 (by norm_num))
            (oneEdge (dist f u) 13 300 (by norm_num))))))
  refine exclude hc
    (584961 * ‖a‖ / 5000 + 584961 * ‖b‖ / 5000 + 584961 * ‖c‖ / 5000 +
      584961 * ‖d‖ / 5000 + 584961 * ‖e‖ / 5000 + 584961 * ‖f‖ / 5000)
    (1452 * ‖a‖ ^ 2 + 1452 * ‖b‖ ^ 2 + 1936 * ‖c‖ ^ 2 + 2299 * ‖d‖ ^ 2 +
      3025 * ‖e‖ ^ 2 + 3025 * ‖f‖ ^ 2 + 1452 * ‖u‖ ^ 2)
    (227/6) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread7 a b c d e f u 12 12 16 19 25 25 12
  · rw [hra, hrb]
    linear_combination
      (54934) * radiusSquare (norm_nonneg u) hu +
        (31954375973/18750000) * mul_nonneg g0 g0 +
        (1460643711689/18750000) * mul_nonneg g0 g1 +
        (9377991935097/109375000) * mul_nonneg g0 g2 +
        (2273540415631/525000000) * mul_nonneg g0 g4 +
        (217882957427/75000000) * mul_nonneg g1 g1 +
        (6730697615323/164062500) * mul_nonneg g1 g2 +
        (636452201003/175000000) * mul_nonneg g1 g4 +
        (2569159689923/820312500) * mul_nonneg g2 g3 +
        (7556899385437/1875000000) * mul_nonneg g2 g4 +
        (45216323419/262500000) * mul_nonneg g3 g4
  · exact mixN a b c d e f u s t h6

set_option maxRecDepth 4000 in
set_option maxHeartbeats 20000000 in
private lemma mixO (a b c d e f u : E) (s t : ℝ)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) :
    164989 * ‖a‖ / 2500 + 164989 * ‖b‖ / 2500 + 164989 * ‖c‖ / 2500 +
      164989 * ‖d‖ / 2500 + 164989 * ‖e‖ / 2500 + 164989 * ‖f‖ / 2500 <
    (((((9 * dist a b + 12 * dist a c) + 13 * dist a d) +
          ((13 * dist a e + 13 * dist a f) + 6 * dist a u)) +
        (((13 * dist b c + 12 * dist b d) + 13 * dist b e) +
          (13 * dist b f + 6 * dist b u))) +
      ((((19 * dist c d + 18 * dist c e) + 18 * dist c f) +
          (8 * dist c u + 18 * dist d e)) +
        (((18 * dist d f + 8 * dist d u) + 18 * dist e f) +
          (8 * dist e u + 8 * dist f u)))) := by
  let f6 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h6 [(a, s), (c, 0), (f, 0), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([0, 2, 5, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p2 := h6 [(a, s), (d, 0), (c, 0), (e, 0), (f, 0), (b, t)]
    ((show List.Perm ([0, 3, 2, 4, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p3 := h6 [(b, t), (c, 0), (f, 0), (e, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 2, 5, 4, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p4 := h6 [(b, t), (d, 0), (c, 0), (f, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 3, 2, 5, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p5 := h6 [(b, t), (e, 0), (c, 0), (d, 0), (f, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 3, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p6 := h6 [(c, 0), (d, 0), (f, 0), (e, 0), (b, t), (a, s)]
    ((show List.Perm ([2, 3, 5, 4, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p7 := h6 [(c, 0), (e, 0), (d, 0), (b, t), (f, 0), (a, s)]
    ((show List.Perm ([2, 4, 3, 1, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p8 := h6 [(d, 0), (c, 0), (a, s), (f, 0), (e, 0), (b, t)]
    ((show List.Perm ([3, 2, 0, 5, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p9 := h6 [(d, 0), (e, 0), (f, 0), (b, t), (c, 0), (a, s)]
    ((show List.Perm ([3, 4, 5, 1, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p10 := h6 [(d, 0), (f, 0), (a, s), (e, 0), (c, 0), (b, t)]
    ((show List.Perm ([3, 5, 0, 4, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p11 := h6 [(d, 0), (f, 0), (e, 0), (c, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 5, 4, 2, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p12 := h6 [(e, 0), (a, s), (d, 0), (c, 0), (f, 0), (b, t)]
    ((show List.Perm ([4, 0, 3, 2, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p13 := h6 [(e, 0), (f, 0), (c, 0), (b, t), (d, 0), (a, s)]
    ((show List.Perm ([4, 5, 2, 1, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p14 := h6 [(f, 0), (c, 0), (e, 0), (d, 0), (b, t), (a, s)]
    ((show List.Perm ([5, 2, 4, 3, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  have p15 := h6 [(f, 0), (d, 0), (e, 0), (a, s), (c, 0), (b, t)]
    ((show List.Perm ([5, 3, 4, 0, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5] by decide).map f6)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ⊢
  linear_combination
    3 * p1 + 3 * p2 + 2 * p3 + 1 * p4 + 3 * p5 + 4 * p6 + 4 * p7 + 3 * p8 + 1 * p9 + 3 * p10 +
      1 * p11 + 5 * p12 + 3 * p13 + 4 * p14 + 4 * p15

set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
private lemma rowO (a b c d e f u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ 2 * ‖f‖ - ‖c‖) (hu : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (fuse (oneEdge (dist a b) 9 81 (by norm_num))
              (oneEdge (dist a c) 12 108 (by norm_num)))
            (oneEdge (dist a d) 13 117 (by norm_num)))
          (fuse (fuse (oneEdge (dist a e) 13 135 (by norm_num))
              (oneEdge (dist a f) 13 144 (by norm_num)))
            (oneEdge (dist a u) 6 72 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist b c) 13 108 (by norm_num))
              (oneEdge (dist b d) 12 117 (by norm_num)))
            (oneEdge (dist b e) 13 135 (by norm_num)))
          (fuse (oneEdge (dist b f) 13 144 (by norm_num))
            (oneEdge (dist b u) 6 72 (by norm_num)))))
      (fuse (fuse (fuse (fuse (oneEdge (dist c d) 19 156 (by norm_num))
              (oneEdge (dist c e) 18 180 (by norm_num)))
            (oneEdge (dist c f) 18 192 (by norm_num)))
          (fuse (oneEdge (dist c u) 8 96 (by norm_num))
            (oneEdge (dist d e) 18 195 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist d f) 18 208 (by norm_num))
              (oneEdge (dist d u) 8 104 (by norm_num)))
            (oneEdge (dist e f) 18 240 (by norm_num)))
          (fuse (oneEdge (dist e u) 8 120 (by norm_num))
            (oneEdge (dist f u) 8 128 (by norm_num))))))
  refine exclude hc
    (164989 * ‖a‖ / 2500 + 164989 * ‖b‖ / 2500 + 164989 * ‖c‖ / 2500 +
      164989 * ‖d‖ / 2500 + 164989 * ‖e‖ / 2500 + 164989 * ‖f‖ / 2500)
    (738 * ‖a‖ ^ 2 + 738 * ‖b‖ ^ 2 + 984 * ‖c‖ ^ 2 + 1066 * ‖d‖ ^ 2 + 1230 * ‖e‖ ^ 2 +
      1312 * ‖f‖ ^ 2 + 656 * ‖u‖ ^ 2)
    (176/7) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread7 a b c d e f u 9 9 12 13 15 16 8
  · rw [hra, hrb]
    linear_combination
      (115456/7) * radiusSquare (norm_nonneg u) hu +
        (11844259801/6250000) * mul_nonneg g0 g0 +
        (62525613623/2187500) * mul_nonneg g0 g1 +
        (141028921979/3125000) * mul_nonneg g0 g2 +
        (314737192869/10937500) * mul_nonneg g0 g3 +
        (1855520447/437500) * mul_nonneg g1 g1 +
        (73804795317/2187500) * mul_nonneg g1 g2 +
        (4286942363/156250) * mul_nonneg g1 g3 +
        (18299064641/6250000) * mul_nonneg g2 g2 +
        (195234737951/10937500) * mul_nonneg g2 g3 +
        (11320877623/10937500) * mul_nonneg g3 g3
  · exact mixO a b c d e f u s t h6

set_option maxRecDepth 4000 in
set_option maxHeartbeats 20000000 in
private lemma mixP (a b c d e f g u : E) (s t : ℝ)
    (h7 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0)]) :
    119992 * ‖a‖ / 625 + 119992 * ‖b‖ / 625 + 119992 * ‖c‖ / 625 +
      119992 * ‖d‖ / 625 + 119992 * ‖e‖ / 625 + 119992 * ‖f‖ / 625 +
      119992 * ‖g‖ / 625 <
    (((((22 * dist a b + 31 * dist a c) +
            (31 * dist a d + 31 * dist a e)) +
          ((31 * dist a f + 31 * dist a g) + 15 * dist a u)) +
        (((31 * dist b c + 31 * dist b d) +
            (31 * dist b e + 31 * dist b f)) +
          ((31 * dist b g + 15 * dist b u) + 43 * dist c d))) +
      ((((43 * dist c e + 44 * dist c f) +
            (44 * dist c g + 20 * dist c u)) +
          ((44 * dist d e + 43 * dist d f) + 44 * dist d g)) +
        (((20 * dist d u + 44 * dist e f) +
            (43 * dist e g + 20 * dist e u)) +
          ((44 * dist f g + 19 * dist f u) + 19 * dist g u)))) := by
  let f7 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h7 [(a, s), (g, 0), (c, 0), (e, 0), (f, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 6, 2, 4, 5, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p2 := h7 [(a, s), (g, 0), (e, 0), (d, 0), (c, 0), (f, 0), (b, t)]
    ((show List.Perm ([0, 6, 4, 3, 2, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p3 := h7 [(b, t), (d, 0), (f, 0), (c, 0), (g, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 3, 5, 2, 6, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p4 := h7 [(b, t), (e, 0), (c, 0), (d, 0), (f, 0), (g, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 3, 5, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p5 := h7 [(b, t), (g, 0), (f, 0), (e, 0), (d, 0), (c, 0), (a, s)]
    ((show List.Perm ([1, 6, 5, 4, 3, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p6 := h7 [(c, 0), (e, 0), (g, 0), (b, t), (f, 0), (d, 0), (a, s)]
    ((show List.Perm ([2, 4, 6, 1, 5, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p7 := h7 [(c, 0), (f, 0), (d, 0), (e, 0), (a, s), (g, 0), (b, t)]
    ((show List.Perm ([2, 5, 3, 4, 0, 6, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p8 := h7 [(c, 0), (f, 0), (g, 0), (d, 0), (a, s), (e, 0), (b, t)]
    ((show List.Perm ([2, 5, 6, 3, 0, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p9 := h7 [(d, 0), (c, 0), (b, t), (f, 0), (e, 0), (g, 0), (a, s)]
    ((show List.Perm ([3, 2, 1, 5, 4, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p10 := h7 [(d, 0), (f, 0), (g, 0), (b, t), (e, 0), (c, 0), (a, s)]
    ((show List.Perm ([3, 5, 6, 1, 4, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p11 := h7 [(d, 0), (g, 0), (c, 0), (e, 0), (f, 0), (a, s), (b, t)]
    ((show List.Perm ([3, 6, 2, 4, 5, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p12 := h7 [(e, 0), (d, 0), (b, t), (c, 0), (g, 0), (f, 0), (a, s)]
    ((show List.Perm ([4, 3, 1, 2, 6, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p13 := h7 [(e, 0), (f, 0), (c, 0), (d, 0), (a, s), (g, 0), (b, t)]
    ((show List.Perm ([4, 5, 2, 3, 0, 6, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p14 := h7 [(e, 0), (g, 0), (c, 0), (a, s), (f, 0), (d, 0), (b, t)]
    ((show List.Perm ([4, 6, 2, 0, 5, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p15 := h7 [(e, 0), (g, 0), (d, 0), (f, 0), (c, 0), (b, t), (a, s)]
    ((show List.Perm ([4, 6, 3, 5, 2, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p16 := h7 [(f, 0), (b, t), (e, 0), (d, 0), (g, 0), (c, 0), (a, s)]
    ((show List.Perm ([5, 1, 4, 3, 6, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p17 := h7 [(f, 0), (c, 0), (a, s), (g, 0), (e, 0), (d, 0), (b, t)]
    ((show List.Perm ([5, 2, 0, 6, 4, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p18 := h7 [(f, 0), (d, 0), (c, 0), (g, 0), (e, 0), (b, t), (a, s)]
    ((show List.Perm ([5, 3, 2, 6, 4, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p19 := h7 [(f, 0), (g, 0), (b, t), (d, 0), (c, 0), (e, 0), (a, s)]
    ((show List.Perm ([5, 6, 1, 3, 2, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p20 := h7 [(g, 0), (c, 0), (d, 0), (b, t), (f, 0), (e, 0), (a, s)]
    ((show List.Perm ([6, 2, 3, 1, 5, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p21 := h7 [(g, 0), (d, 0), (c, 0), (b, t), (e, 0), (f, 0), (a, s)]
    ((show List.Perm ([6, 3, 2, 1, 4, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  have p22 := h7 [(g, 0), (f, 0), (d, 0), (a, s), (e, 0), (c, 0), (b, t)]
    ((show List.Perm ([6, 5, 3, 0, 4, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6] by decide).map f7)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 ⊢
  linear_combination
    4 * p1 + 11 * p2 + 4 * p3 + 1 * p4 + 10 * p5 + 8 * p6 + 2 * p7 + 10 * p8 + 2 * p9 +
      4 * p10 + 14 * p11 + 7 * p12 + 4 * p13 + 3 * p14 + 6 * p15 + 7 * p16 + 7 * p17 +
      2 * p18 + 3 * p19 + 3 * p20 + 7 * p21 + 9 * p22

set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
private lemma rowP (a b c d e f g u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ 25 * ‖g‖ - 11 * ‖c‖)
    (hu : ‖u‖ ≤ 9 * ‖c‖ / 20)
    (h7 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (fuse (oneEdge (dist a b) 22 1764 (by norm_num))
              (oneEdge (dist a c) 31 2394 (by norm_num)))
            (fuse (oneEdge (dist a d) 31 2688 (by norm_num))
              (oneEdge (dist a e) 31 2982 (by norm_num))))
          (fuse (fuse (oneEdge (dist a f) 31 3276 (by norm_num))
              (oneEdge (dist a g) 31 3570 (by norm_num)))
            (oneEdge (dist a u) 15 1680 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist b c) 31 2394 (by norm_num))
              (oneEdge (dist b d) 31 2688 (by norm_num)))
            (fuse (oneEdge (dist b e) 31 2982 (by norm_num))
              (oneEdge (dist b f) 31 3276 (by norm_num))))
          (fuse (fuse (oneEdge (dist b g) 31 3570 (by norm_num))
              (oneEdge (dist b u) 15 1680 (by norm_num)))
            (oneEdge (dist c d) 43 3648 (by norm_num)))))
      (fuse (fuse (fuse (fuse (oneEdge (dist c e) 43 4047 (by norm_num))
              (oneEdge (dist c f) 44 4446 (by norm_num)))
            (fuse (oneEdge (dist c g) 44 4845 (by norm_num))
              (oneEdge (dist c u) 20 2280 (by norm_num))))
          (fuse (fuse (oneEdge (dist d e) 44 4544 (by norm_num))
              (oneEdge (dist d f) 43 4992 (by norm_num)))
            (oneEdge (dist d g) 44 5440 (by norm_num))))
        (fuse (fuse (fuse (oneEdge (dist d u) 20 2560 (by norm_num))
              (oneEdge (dist e f) 44 5538 (by norm_num)))
            (fuse (oneEdge (dist e g) 43 6035 (by norm_num))
              (oneEdge (dist e u) 20 2840 (by norm_num))))
          (fuse (fuse (oneEdge (dist f g) 44 6630 (by norm_num))
              (oneEdge (dist f u) 19 3120 (by norm_num)))
            (oneEdge (dist g u) 19 3400 (by norm_num))))))
  refine exclude hc
    (119992 * ‖a‖ / 625 + 119992 * ‖b‖ / 625 + 119992 * ‖c‖ / 625 +
      119992 * ‖d‖ / 625 + 119992 * ‖e‖ / 625 + 119992 * ‖f‖ / 625 +
      119992 * ‖g‖ / 625)
    (20118 * ‖a‖ ^ 2 + 20118 * ‖b‖ ^ 2 + 27303 * ‖c‖ ^ 2 + 30656 * ‖d‖ ^ 2 +
      34009 * ‖e‖ ^ 2 + 37362 * ‖f‖ ^ 2 + 40715 * ‖g‖ ^ 2 + 19160 * ‖u‖ ^ 2)
    (278/33) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread8 a b c d e f g u 42 42 57 64 71 78 85 40
  · rw [hra, hrb]
    linear_combination
      (5326480/33) * radiusSquare (norm_nonneg u) hu +
        (5523554963657/2526562500) * mul_nonneg g0 g0 +
        (284427500722249/1263281250) * mul_nonneg g0 g1 +
        (507257760543341/1263281250) * mul_nonneg g0 g2 +
        (674014334426933/1263281250) * mul_nonneg g0 g3 +
        (31387888894921/1263281250) * mul_nonneg g0 g4 +
        (3964428334793/2526562500) * mul_nonneg g1 g1 +
        (106640490003279/421093750) * mul_nonneg g1 g2 +
        (193268275249127/421093750) * mul_nonneg g1 g3 +
        (31344579821897/1263281250) * mul_nonneg g1 g4 +
        (5144984163833/2526562500) * mul_nonneg g2 g2 +
        (358155121755329/1263281250) * mul_nonneg g2 g3 +
        (26203662936373/1263281250) * mul_nonneg g2 g4 +
        (9065222450777/2526562500) * mul_nonneg g3 g3 +
        (15965138238349/1263281250) * mul_nonneg g3 g4 +
        (25160229113/2526562500) * mul_nonneg g4 g4
  · exact mixP a b c d e f g u s t h7

set_option maxRecDepth 4000 in
set_option maxHeartbeats 20000000 in
private lemma mixQ (a b c d e f g h u : E) (s t : ℝ)
    (h8 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0)]) :
    104993 * ‖a‖ / 625 + 104993 * ‖b‖ / 625 + 104993 * ‖c‖ / 625 +
      104993 * ‖d‖ / 625 + 104993 * ‖e‖ / 625 + 104993 * ‖f‖ / 625 +
      104993 * ‖g‖ / 625 + 104993 * ‖h‖ / 625 <
    ((((((16 * dist a b + 23 * dist a c) + 23 * dist a d) +
            (24 * dist a e + 24 * dist a f)) +
          ((24 * dist a g + 23 * dist a h) +
            (11 * dist a u + 23 * dist b c))) +
        ((((23 * dist b d + 24 * dist b e) + 25 * dist b f) +
            (23 * dist b g + 23 * dist b h)) +
          ((11 * dist b u + 33 * dist c d) +
            (32 * dist c e + 32 * dist c f)))) +
      (((((33 * dist c g + 33 * dist c h) + 15 * dist c u) +
            (32 * dist d e + 32 * dist d f)) +
          ((33 * dist d g + 33 * dist d h) +
            (15 * dist d u + 32 * dist e f))) +
        ((((32 * dist e g + 33 * dist e h) + 15 * dist e u) +
            (32 * dist f g + 32 * dist f h)) +
          ((15 * dist f u + 32 * dist g h) +
            (15 * dist g u + 15 * dist h u))))) := by
  let f8 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h8 [(a, s), (c, 0), (e, 0), (g, 0), (h, 0), (f, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 2, 4, 6, 7, 5, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p2 := h8 [(a, s), (d, 0), (e, 0), (h, 0), (c, 0), (f, 0), (g, 0), (b, t)]
    ((show List.Perm ([0, 3, 4, 7, 2, 5, 6, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p3 := h8 [(b, t), (c, 0), (g, 0), (f, 0), (h, 0), (d, 0), (e, 0), (a, s)]
    ((show List.Perm ([1, 2, 6, 5, 7, 3, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p4 := h8 [(b, t), (g, 0), (e, 0), (c, 0), (h, 0), (f, 0), (d, 0), (a, s)]
    ((show List.Perm ([1, 6, 4, 2, 7, 5, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p5 := h8 [(b, t), (h, 0), (g, 0), (e, 0), (d, 0), (c, 0), (f, 0), (a, s)]
    ((show List.Perm ([1, 7, 6, 4, 3, 2, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p6 := h8 [(c, 0), (b, t), (g, 0), (h, 0), (f, 0), (e, 0), (d, 0), (a, s)]
    ((show List.Perm ([2, 1, 6, 7, 5, 4, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p7 := h8 [(c, 0), (d, 0), (g, 0), (a, s), (e, 0), (h, 0), (f, 0), (b, t)]
    ((show List.Perm ([2, 3, 6, 0, 4, 7, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p8 := h8 [(c, 0), (g, 0), (d, 0), (f, 0), (h, 0), (b, t), (e, 0), (a, s)]
    ((show List.Perm ([2, 6, 3, 5, 7, 1, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p9 := h8 [(d, 0), (c, 0), (g, 0), (f, 0), (e, 0), (h, 0), (b, t), (a, s)]
    ((show List.Perm ([3, 2, 6, 5, 4, 7, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p10 := h8 [(d, 0), (h, 0), (c, 0), (g, 0), (a, s), (f, 0), (e, 0), (b, t)]
    ((show List.Perm ([3, 7, 2, 6, 0, 5, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p11 := h8 [(d, 0), (h, 0), (g, 0), (e, 0), (a, s), (c, 0), (f, 0), (b, t)]
    ((show List.Perm ([3, 7, 6, 4, 0, 2, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p12 := h8 [(e, 0), (b, t), (c, 0), (f, 0), (h, 0), (g, 0), (d, 0), (a, s)]
    ((show List.Perm ([4, 1, 2, 5, 7, 6, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p13 := h8 [(e, 0), (b, t), (d, 0), (g, 0), (f, 0), (c, 0), (h, 0), (a, s)]
    ((show List.Perm ([4, 1, 3, 6, 5, 2, 7, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p14 := h8 [(e, 0), (c, 0), (d, 0), (f, 0), (g, 0), (a, s), (h, 0), (b, t)]
    ((show List.Perm ([4, 2, 3, 5, 6, 0, 7, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p15 := h8 [(e, 0), (d, 0), (g, 0), (h, 0), (c, 0), (a, s), (f, 0), (b, t)]
    ((show List.Perm ([4, 3, 6, 7, 2, 0, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p16 := h8 [(e, 0), (g, 0), (h, 0), (d, 0), (c, 0), (f, 0), (a, s), (b, t)]
    ((show List.Perm ([4, 6, 7, 3, 2, 5, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p17 := h8 [(f, 0), (b, t), (d, 0), (e, 0), (c, 0), (h, 0), (g, 0), (a, s)]
    ((show List.Perm ([5, 1, 3, 4, 2, 7, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p18 := h8 [(f, 0), (d, 0), (g, 0), (e, 0), (h, 0), (c, 0), (b, t), (a, s)]
    ((show List.Perm ([5, 3, 6, 4, 7, 2, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p19 := h8 [(f, 0), (e, 0), (h, 0), (a, s), (d, 0), (c, 0), (g, 0), (b, t)]
    ((show List.Perm ([5, 4, 7, 0, 3, 2, 6, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p20 := h8 [(g, 0), (a, s), (c, 0), (f, 0), (e, 0), (d, 0), (h, 0), (b, t)]
    ((show List.Perm ([6, 0, 2, 5, 4, 3, 7, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p21 := h8 [(g, 0), (c, 0), (e, 0), (h, 0), (b, t), (d, 0), (f, 0), (a, s)]
    ((show List.Perm ([6, 2, 4, 7, 1, 3, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p22 := h8 [(g, 0), (f, 0), (b, t), (e, 0), (h, 0), (d, 0), (c, 0), (a, s)]
    ((show List.Perm ([6, 5, 1, 4, 7, 3, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p23 := h8 [(g, 0), (h, 0), (c, 0), (d, 0), (f, 0), (e, 0), (a, s), (b, t)]
    ((show List.Perm ([6, 7, 2, 3, 5, 4, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p24 := h8 [(h, 0), (a, s), (d, 0), (c, 0), (g, 0), (e, 0), (f, 0), (b, t)]
    ((show List.Perm ([7, 0, 3, 2, 6, 4, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p25 := h8 [(h, 0), (a, s), (f, 0), (g, 0), (d, 0), (c, 0), (e, 0), (b, t)]
    ((show List.Perm ([7, 0, 5, 6, 3, 2, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p26 := h8 [(h, 0), (d, 0), (c, 0), (e, 0), (f, 0), (b, t), (g, 0), (a, s)]
    ((show List.Perm ([7, 3, 2, 4, 5, 1, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  have p27 := h8 [(h, 0), (e, 0), (d, 0), (f, 0), (c, 0), (g, 0), (a, s), (b, t)]
    ((show List.Perm ([7, 4, 3, 5, 2, 6, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7] by decide).map f8)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 ⊢
  linear_combination
    6 * p1 + 5 * p2 + 7 * p3 + 3 * p4 + 1 * p5 + 7 * p6 + 4 * p7 + 4 * p8 + 3 * p9 + 4 * p10 +
      8 * p11 + 1 * p12 + 7 * p13 + 2 * p14 + 2 * p15 + 3 * p16 + 3 * p17 + 8 * p18 +
      4 * p19 + 6 * p20 + 7 * p21 + 1 * p22 + 1 * p23 + 3 * p24 + 7 * p25 + 4 * p26 +
      1 * p27

set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
private lemma rowQ (a b c d e f g h u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ ‖g‖ - ‖h‖)
    (g5 : 0 ≤ 20 * ‖h‖ - 9 * ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 2)
    (h8 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (fuse (fuse (oneEdge (dist a b) 16 1156 (by norm_num))
                (oneEdge (dist a c) 23 1530 (by norm_num)))
              (oneEdge (dist a d) 23 1700 (by norm_num)))
            (fuse (oneEdge (dist a e) 24 1870 (by norm_num))
              (oneEdge (dist a f) 24 2040 (by norm_num))))
          (fuse (fuse (oneEdge (dist a g) 24 2210 (by norm_num))
              (oneEdge (dist a h) 23 2278 (by norm_num)))
            (fuse (oneEdge (dist a u) 11 1054 (by norm_num))
              (oneEdge (dist b c) 23 1530 (by norm_num)))))
        (fuse (fuse (fuse (fuse (oneEdge (dist b d) 23 1700 (by norm_num))
                (oneEdge (dist b e) 24 1870 (by norm_num)))
              (oneEdge (dist b f) 25 2040 (by norm_num)))
            (fuse (oneEdge (dist b g) 23 2210 (by norm_num))
              (oneEdge (dist b h) 23 2278 (by norm_num))))
          (fuse (fuse (oneEdge (dist b u) 11 1054 (by norm_num))
              (oneEdge (dist c d) 33 2250 (by norm_num)))
            (fuse (oneEdge (dist c e) 32 2475 (by norm_num))
              (oneEdge (dist c f) 32 2700 (by norm_num))))))
      (fuse (fuse (fuse (fuse (fuse (oneEdge (dist c g) 33 2925 (by norm_num))
                (oneEdge (dist c h) 33 3015 (by norm_num)))
              (oneEdge (dist c u) 15 1395 (by norm_num)))
            (fuse (oneEdge (dist d e) 32 2750 (by norm_num))
              (oneEdge (dist d f) 32 3000 (by norm_num))))
          (fuse (fuse (oneEdge (dist d g) 33 3250 (by norm_num))
              (oneEdge (dist d h) 33 3350 (by norm_num)))
            (fuse (oneEdge (dist d u) 15 1550 (by norm_num))
              (oneEdge (dist e f) 32 3300 (by norm_num)))))
        (fuse (fuse (fuse (fuse (oneEdge (dist e g) 32 3575 (by norm_num))
                (oneEdge (dist e h) 33 3685 (by norm_num)))
              (oneEdge (dist e u) 15 1705 (by norm_num)))
            (fuse (oneEdge (dist f g) 32 3900 (by norm_num))
              (oneEdge (dist f h) 32 4020 (by norm_num))))
          (fuse (fuse (oneEdge (dist f u) 15 1860 (by norm_num))
              (oneEdge (dist g h) 32 4355 (by norm_num)))
            (fuse (oneEdge (dist g u) 15 2015 (by norm_num))
              (oneEdge (dist h u) 15 2077 (by norm_num)))))))
  refine exclude hc
    (104993 * ‖a‖ / 625 + 104993 * ‖b‖ / 625 + 104993 * ‖c‖ / 625 +
      104993 * ‖d‖ / 625 + 104993 * ‖e‖ / 625 + 104993 * ‖f‖ / 625 +
      104993 * ‖g‖ / 625 + 104993 * ‖h‖ / 625)
    (14994 * ‖a‖ ^ 2 + 14994 * ‖b‖ ^ 2 + 19845 * ‖c‖ ^ 2 + 22050 * ‖d‖ ^ 2 +
      24255 * ‖e‖ ^ 2 + 26460 * ‖f‖ ^ 2 + 28665 * ‖g‖ ^ 2 + 29547 * ‖h‖ ^ 2 +
      13671 * ‖u‖ ^ 2)
    (341/35) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread9 a b c d e f g h u 34 34 45 50 55 60 65 67 31
  · rw [hra, hrb]
    linear_combination
      (665973/5) * radiusSquare (norm_nonneg u) hu +
        (3734779734/1890625) * mul_nonneg g0 g0 +
        (1807067117478/9453125) * mul_nonneg g0 g1 +
        (3244471281366/9453125) * mul_nonneg g0 g2 +
        (4349560289004/9453125) * mul_nonneg g0 g3 +
        (5122334140392/9453125) * mul_nonneg g0 g4 +
        (288109096464/9453125) * mul_nonneg g0 g5 +
        (121739011219/47265625) * mul_nonneg g1 g1 +
        (10098193113736/47265625) * mul_nonneg g1 g2 +
        (18291332423784/47265625) * mul_nonneg g1 g3 +
        (24822895952582/47265625) * mul_nonneg g1 g4 +
        (1534491458444/47265625) * mul_nonneg g1 g5 +
        (140819597821/47265625) * mul_nonneg g2 g2 +
        (11142472777548/47265625) * mul_nonneg g2 g3 +
        (20341730578204/47265625) * mul_nonneg g2 g4 +
        (1443817903318/47265625) * mul_nonneg g2 g5 +
        (150611253156/47265625) * mul_nonneg g3 g3 +
        (12168174578826/47265625) * mul_nonneg g3 g4 +
        (1168524816942/47265625) * mul_nonneg g3 g5 +
        (151113977224/47265625) * mul_nonneg g4 g4 +
        (708612199316/47265625) * mul_nonneg g4 g5 +
        (17485176919/189062500) * mul_nonneg g5 g5
  · exact mixQ a b c d e f g h u s t h8

set_option maxRecDepth 4000 in
set_option maxHeartbeats 20000000 in
private lemma mixR (a b c d e f g h i u : E) (s t : ℝ)
    (h9 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0), (i, 0)]) :
    464969 * ‖a‖ / 2500 + 464969 * ‖b‖ / 2500 + 464969 * ‖c‖ / 2500 +
      464969 * ‖d‖ / 2500 + 464969 * ‖e‖ / 2500 + 464969 * ‖f‖ / 2500 +
      464969 * ‖g‖ / 2500 + 464969 * ‖h‖ / 2500 + 464969 * ‖i‖ / 2500 <
    ((((((17 * dist a b + 23 * dist a c) + 22 * dist a d) +
            ((23 * dist a e + 22 * dist a f) + 23 * dist a g)) +
          (((22 * dist a h + 23 * dist a i) + 11 * dist a u) +
            ((22 * dist b c + 23 * dist b d) + 23 * dist b e))) +
        ((((23 * dist b f + 23 * dist b g) + 22 * dist b h) +
            ((22 * dist b i + 11 * dist b u) + 31 * dist c d)) +
          (((32 * dist c e + 31 * dist c f) + 32 * dist c g) +
            (32 * dist c h + 31 * dist c i)))) +
      (((((14 * dist c u + 32 * dist d e) + 31 * dist d f) +
            ((31 * dist d g + 32 * dist d h) + 32 * dist d i)) +
          (((14 * dist d u + 30 * dist e f) + 31 * dist e g) +
            (32 * dist e h + 31 * dist e i))) +
        ((((14 * dist e u + 32 * dist f g) + 32 * dist f h) +
            ((32 * dist f i + 15 * dist f u) + 30 * dist g h)) +
          (((31 * dist g i + 15 * dist g u) + 31 * dist h i) +
            (15 * dist h u + 15 * dist i u))))) := by
  let f9 : ℕ → E × ℝ := fun j =>
    ([(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0), (i, 0)] : List (E × ℝ)).getD j (a, 0)
  have p1 := h9 [(a, s), (d, 0), (h, 0), (c, 0), (i, 0), (f, 0), (g, 0), (e, 0), (b, t)]
    ((show List.Perm ([0, 3, 7, 2, 8, 5, 6, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p2 := h9 [(a, s), (e, 0), (g, 0), (d, 0), (f, 0), (c, 0), (i, 0), (h, 0), (b, t)]
    ((show List.Perm ([0, 4, 6, 3, 5, 2, 8, 7, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p3 := h9 [(a, s), (g, 0), (c, 0), (f, 0), (e, 0), (h, 0), (i, 0), (d, 0), (b, t)]
    ((show List.Perm ([0, 6, 2, 5, 4, 7, 8, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p4 := h9 [(b, t), (d, 0), (i, 0), (c, 0), (h, 0), (g, 0), (e, 0), (f, 0), (a, s)]
    ((show List.Perm ([1, 3, 8, 2, 7, 6, 4, 5, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p5 := h9 [(b, t), (e, 0), (c, 0), (g, 0), (f, 0), (h, 0), (d, 0), (i, 0), (a, s)]
    ((show List.Perm ([1, 4, 2, 6, 5, 7, 3, 8, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p6 := h9 [(b, t), (h, 0), (c, 0), (d, 0), (e, 0), (i, 0), (f, 0), (g, 0), (a, s)]
    ((show List.Perm ([1, 7, 2, 3, 4, 8, 5, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p7 := h9 [(c, 0), (b, t), (e, 0), (f, 0), (i, 0), (h, 0), (g, 0), (d, 0), (a, s)]
    ((show List.Perm ([2, 1, 4, 5, 8, 7, 6, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p8 := h9 [(c, 0), (e, 0), (f, 0), (d, 0), (h, 0), (b, t), (i, 0), (g, 0), (a, s)]
    ((show List.Perm ([2, 4, 5, 3, 7, 1, 8, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p9 := h9 [(c, 0), (f, 0), (e, 0), (h, 0), (d, 0), (g, 0), (a, s), (i, 0), (b, t)]
    ((show List.Perm ([2, 5, 4, 7, 3, 6, 0, 8, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p10 := h9 [(c, 0), (g, 0), (e, 0), (d, 0), (f, 0), (i, 0), (b, t), (h, 0), (a, s)]
    ((show List.Perm ([2, 6, 4, 3, 5, 8, 1, 7, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p11 := h9 [(d, 0), (c, 0), (h, 0), (a, s), (e, 0), (i, 0), (g, 0), (f, 0), (b, t)]
    ((show List.Perm ([3, 2, 7, 0, 4, 8, 6, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p12 := h9 [(d, 0), (e, 0), (c, 0), (i, 0), (a, s), (f, 0), (g, 0), (h, 0), (b, t)]
    ((show List.Perm ([3, 4, 2, 8, 0, 5, 6, 7, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p13 := h9 [(d, 0), (f, 0), (i, 0), (h, 0), (e, 0), (g, 0), (b, t), (c, 0), (a, s)]
    ((show List.Perm ([3, 5, 8, 7, 4, 6, 1, 2, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p14 := h9 [(d, 0), (g, 0), (c, 0), (i, 0), (f, 0), (e, 0), (b, t), (h, 0), (a, s)]
    ((show List.Perm ([3, 6, 2, 8, 5, 4, 1, 7, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p15 := h9 [(e, 0), (c, 0), (h, 0), (f, 0), (b, t), (g, 0), (d, 0), (i, 0), (a, s)]
    ((show List.Perm ([4, 2, 7, 5, 1, 6, 3, 8, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p16 := h9 [(e, 0), (d, 0), (c, 0), (f, 0), (h, 0), (g, 0), (i, 0), (b, t), (a, s)]
    ((show List.Perm ([4, 3, 2, 5, 7, 6, 8, 1, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p17 := h9 [(e, 0), (i, 0), (c, 0), (g, 0), (f, 0), (d, 0), (h, 0), (a, s), (b, t)]
    ((show List.Perm ([4, 8, 2, 6, 5, 3, 7, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p18 := h9 [(f, 0), (b, t), (i, 0), (e, 0), (c, 0), (g, 0), (d, 0), (h, 0), (a, s)]
    ((show List.Perm ([5, 1, 8, 4, 2, 6, 3, 7, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p19 := h9 [(f, 0), (c, 0), (i, 0), (g, 0), (h, 0), (e, 0), (b, t), (d, 0), (a, s)]
    ((show List.Perm ([5, 2, 8, 6, 7, 4, 1, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p20 := h9 [(f, 0), (h, 0), (d, 0), (c, 0), (g, 0), (e, 0), (i, 0), (a, s), (b, t)]
    ((show List.Perm ([5, 7, 3, 2, 6, 4, 8, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p21 := h9 [(g, 0), (h, 0), (c, 0), (i, 0), (d, 0), (f, 0), (e, 0), (a, s), (b, t)]
    ((show List.Perm ([6, 7, 2, 8, 3, 5, 4, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p22 := h9 [(g, 0), (h, 0), (e, 0), (i, 0), (d, 0), (c, 0), (f, 0), (a, s), (b, t)]
    ((show List.Perm ([6, 7, 4, 8, 3, 2, 5, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p23 := h9 [(g, 0), (i, 0), (e, 0), (d, 0), (h, 0), (f, 0), (a, s), (c, 0), (b, t)]
    ((show List.Perm ([6, 8, 4, 3, 7, 5, 0, 2, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p24 := h9 [(g, 0), (i, 0), (f, 0), (b, t), (c, 0), (d, 0), (h, 0), (e, 0), (a, s)]
    ((show List.Perm ([6, 8, 5, 1, 2, 3, 7, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p25 := h9 [(h, 0), (b, t), (c, 0), (f, 0), (g, 0), (e, 0), (i, 0), (d, 0), (a, s)]
    ((show List.Perm ([7, 1, 2, 5, 6, 4, 8, 3, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p26 := h9 [(h, 0), (f, 0), (d, 0), (e, 0), (i, 0), (c, 0), (b, t), (g, 0), (a, s)]
    ((show List.Perm ([7, 5, 3, 4, 8, 2, 1, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p27 := h9 [(h, 0), (f, 0), (i, 0), (e, 0), (c, 0), (g, 0), (a, s), (d, 0), (b, t)]
    ((show List.Perm ([7, 5, 8, 4, 2, 6, 0, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p28 := h9 [(h, 0), (i, 0), (g, 0), (f, 0), (a, s), (c, 0), (d, 0), (e, 0), (b, t)]
    ((show List.Perm ([7, 8, 6, 5, 0, 2, 3, 4, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p29 := h9 [(i, 0), (b, t), (d, 0), (h, 0), (c, 0), (g, 0), (f, 0), (e, 0), (a, s)]
    ((show List.Perm ([8, 1, 3, 7, 2, 6, 5, 4, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p30 := h9 [(i, 0), (c, 0), (f, 0), (b, t), (e, 0), (d, 0), (h, 0), (g, 0), (a, s)]
    ((show List.Perm ([8, 2, 5, 1, 4, 3, 7, 6, 0] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p31 := h9 [(i, 0), (c, 0), (g, 0), (d, 0), (a, s), (e, 0), (h, 0), (f, 0), (b, t)]
    ((show List.Perm ([8, 2, 6, 3, 0, 4, 7, 5, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p32 := h9 [(i, 0), (f, 0), (g, 0), (h, 0), (a, s), (e, 0), (c, 0), (d, 0), (b, t)]
    ((show List.Perm ([8, 5, 6, 7, 0, 4, 2, 3, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p33 := h9 [(i, 0), (g, 0), (c, 0), (h, 0), (e, 0), (d, 0), (f, 0), (a, s), (b, t)]
    ((show List.Perm ([8, 6, 2, 7, 4, 3, 5, 0, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  have p34 := h9 [(i, 0), (h, 0), (a, s), (d, 0), (c, 0), (f, 0), (e, 0), (g, 0), (b, t)]
    ((show List.Perm ([8, 7, 0, 3, 2, 5, 4, 6, 1] : List ℕ) [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide).map f9)
  simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    lastFee, route, dist_comm]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 ⊢
  linear_combination
    2 * p1 + 4 * p2 + 5 * p3 + 3 * p4 + 3 * p5 + 5 * p6 + 2 * p7 + 3 * p8 + 5 * p9 + 4 * p10 +
      2 * p11 + 2 * p12 + 9 * p13 + 1 * p14 + 10 * p15 + 3 * p16 + 1 * p17 + 6 * p18 +
      6 * p19 + 3 * p20 + 7 * p21 + 1 * p22 + 6 * p23 + 1 * p24 + 3 * p25 + 1 * p26 +
      3 * p27 + 8 * p28 + 1 * p29 + 1 * p30 + 3 * p31 + 5 * p32 + 2 * p33 + 3 * p34

set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
private lemma rowR (a b c d e f g h i u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ ‖g‖ - ‖h‖) (g5 : 0 ≤ ‖h‖ - ‖i‖)
    (g6 : 0 ≤ 2 * ‖i‖ - ‖c‖) (hu : ‖u‖ ≤ ‖i‖)
    (h9 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0), (i, 0)]) : False := by
  have hc :=
    (fuse (fuse (fuse (fuse (fuse (fuse (oneEdge (dist a b) 17 441 (by norm_num))
                (oneEdge (dist a c) 23 588 (by norm_num)))
              (oneEdge (dist a d) 22 588 (by norm_num)))
            (fuse (fuse (oneEdge (dist a e) 23 630 (by norm_num))
                (oneEdge (dist a f) 22 672 (by norm_num)))
              (oneEdge (dist a g) 23 672 (by norm_num))))
          (fuse (fuse (fuse (oneEdge (dist a h) 22 672 (by norm_num))
                (oneEdge (dist a i) 23 672 (by norm_num)))
              (oneEdge (dist a u) 11 315 (by norm_num)))
            (fuse (fuse (oneEdge (dist b c) 22 588 (by norm_num))
                (oneEdge (dist b d) 23 588 (by norm_num)))
              (oneEdge (dist b e) 23 630 (by norm_num)))))
        (fuse (fuse (fuse (fuse (oneEdge (dist b f) 23 672 (by norm_num))
                (oneEdge (dist b g) 23 672 (by norm_num)))
              (oneEdge (dist b h) 22 672 (by norm_num)))
            (fuse (fuse (oneEdge (dist b i) 22 672 (by norm_num))
                (oneEdge (dist b u) 11 315 (by norm_num)))
              (oneEdge (dist c d) 31 784 (by norm_num))))
          (fuse (fuse (fuse (oneEdge (dist c e) 32 840 (by norm_num))
                (oneEdge (dist c f) 31 896 (by norm_num)))
              (oneEdge (dist c g) 32 896 (by norm_num)))
            (fuse (oneEdge (dist c h) 32 896 (by norm_num))
              (oneEdge (dist c i) 31 896 (by norm_num))))))
      (fuse (fuse (fuse (fuse (fuse (oneEdge (dist c u) 14 420 (by norm_num))
                (oneEdge (dist d e) 32 840 (by norm_num)))
              (oneEdge (dist d f) 31 896 (by norm_num)))
            (fuse (fuse (oneEdge (dist d g) 31 896 (by norm_num))
                (oneEdge (dist d h) 32 896 (by norm_num)))
              (oneEdge (dist d i) 32 896 (by norm_num))))
          (fuse (fuse (fuse (oneEdge (dist d u) 14 420 (by norm_num))
                (oneEdge (dist e f) 30 960 (by norm_num)))
              (oneEdge (dist e g) 31 960 (by norm_num)))
            (fuse (oneEdge (dist e h) 32 960 (by norm_num))
              (oneEdge (dist e i) 31 960 (by norm_num)))))
        (fuse (fuse (fuse (fuse (oneEdge (dist e u) 14 450 (by norm_num))
                (oneEdge (dist f g) 32 1024 (by norm_num)))
              (oneEdge (dist f h) 32 1024 (by norm_num)))
            (fuse (fuse (oneEdge (dist f i) 32 1024 (by norm_num))
                (oneEdge (dist f u) 15 480 (by norm_num)))
              (oneEdge (dist g h) 30 1024 (by norm_num))))
          (fuse (fuse (fuse (oneEdge (dist g i) 31 1024 (by norm_num))
                (oneEdge (dist g u) 15 480 (by norm_num)))
              (oneEdge (dist h i) 31 1024 (by norm_num)))
            (fuse (oneEdge (dist h u) 15 480 (by norm_num))
              (oneEdge (dist i u) 15 480 (by norm_num)))))))
  refine exclude hc
    (464969 * ‖a‖ / 2500 + 464969 * ‖b‖ / 2500 + 464969 * ‖c‖ / 2500 +
      464969 * ‖d‖ / 2500 + 464969 * ‖e‖ / 2500 + 464969 * ‖f‖ / 2500 +
      464969 * ‖g‖ / 2500 + 464969 * ‖h‖ / 2500 + 464969 * ‖i‖ / 2500)
    (5691 * ‖a‖ ^ 2 + 5691 * ‖b‖ ^ 2 + 7588 * ‖c‖ ^ 2 + 7588 * ‖d‖ ^ 2 +
      8130 * ‖e‖ ^ 2 + 8672 * ‖f‖ ^ 2 + 8672 * ‖g‖ ^ 2 + 8672 * ‖h‖ ^ 2 +
      8672 * ‖i‖ ^ 2 + 4065 * ‖u‖ ^ 2)
    (343/9) (by norm_num) ?_ ?_ (by positivity) ?_
  · linear_combination spread10 a b c d e f g h i u 21 21 28 28 30 32 32 32 32 15
  · rw [hra, hrb]
    linear_combination
      (464765/3) * radiusSquare (norm_nonneg u) hu +
        (46892582216/3515625) * mul_nonneg g0 g0 +
        (1958173194811/7031250) * mul_nonneg g0 g1 +
        (1719148967879/3515625) * mul_nonneg g0 g2 +
        (925588910341/1406250) * mul_nonneg g0 g3 +
        (323199509314/390625) * mul_nonneg g0 g4 +
        (7007237783599/7031250) * mul_nonneg g0 g5 +
        (3009149231023/7031250) * mul_nonneg g0 g6 +
        (594094781681/56250000) * mul_nonneg g1 g1 +
        (4230179642059/14062500) * mul_nonneg g1 g2 +
        (1010980752437/1875000) * mul_nonneg g1 g3 +
        (2733632911124/3515625) * mul_nonneg g1 g4 +
        (28573415291429/28125000) * mul_nonneg g1 g5 +
        (1475745752437/3125000) * mul_nonneg g1 g6 +
        (210925456301/14062500) * mul_nonneg g2 g2 +
        (316460645543/937500) * mul_nonneg g2 g3 +
        (2267992113422/3515625) * mul_nonneg g2 g4 +
        (13397027224231/14062500) * mul_nonneg g2 g5 +
        (2227485686629/4687500) * mul_nonneg g2 g6 +
        (59964097841/2250000) * mul_nonneg g3 g3 +
        (33597182016/78125) * mul_nonneg g3 g4 +
        (4538173721099/5625000) * mul_nonneg g3 g5 +
        (2457240793523/5625000) * mul_nonneg g3 g6 +
        (377877134009/3515625) * mul_nonneg g4 g4 +
        (774486781772/1171875) * mul_nonneg g4 g5 +
        (1400936726932/3515625) * mul_nonneg g4 g6 +
        (14484496919561/56250000) * mul_nonneg g5 g5 +
        (1125420407033/3125000) * mul_nonneg g5 g6 +
        (167864880569/56250000) * mul_nonneg g6 g6
  · exact mixR a b c d e f g h i u s t h9

/- If a list is a counterexample, each available block has an incoming
point for which every order fails. No relation between the different
incoming points is needed apart from their individual radius bounds. -/

private def Denied (l : List E) (r : E) : Prop :=
  ∃ u : E, ‖u‖ ≤ ‖r‖ ∧ Fails u l

set_option maxHeartbeats 2000000 in
private lemma smallFourth (a b c d e : E)
    (hab : ‖b‖ ≤ ‖a‖) (hbc : ‖c‖ ≤ ‖b‖) (hde : ‖e‖ ≤ ‖d‖)
    (hd : 25 * ‖d‖ ≤ 9 * ‖c‖)
    (bad3 : Denied [a, b, c] d) (bad4 : 0 < ‖d‖ → Denied [a, b, c, d] e) : False := by
  obtain ⟨u, hu, h3⟩ := bad3
  have nc := norm_nonneg c
  have start : 2 * ‖c‖ ≤ ‖a‖ + ‖b‖ := by linarith only [hab, hbc]
  by_cases ha : 8 * ‖a‖ ≤ 9 * ‖c‖
  · have g0 := sub_nonneg.mpr ha
    have g1 := sub_nonneg.mpr hab
    have g2 := sub_nonneg.mpr hbc
    have t3 := moveTwo (stayPut a) (stayPut b) h3 start
    by_cases hA : 200 * ‖d‖ ≤ 47 * ‖c‖
    · exact rowA a b c u g0 g1 g2 nc (by linarith only [hu, hA]) t3
    obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hA])
    have t4 := moveTwo (stayPut a) (stayPut b) h4 start
    by_cases hB : 100 * ‖d‖ ≤ 27 * ‖c‖
    · exact rowB a b c d u v g0 g1 g2 (by linarith only [hA]) (sub_nonneg.mpr hB)
        hu (hv.trans hde) t3 t4
    by_cases hC : 200 * ‖d‖ ≤ 63 * ‖c‖
    · exact rowC a b c d u v g0 g1 g2 (by linarith only [hB]) (sub_nonneg.mpr hC)
        hu (hv.trans hde) t3 t4
    exact rowD a b c d v g0 g1 g2 (by linarith only [hC]) (sub_nonneg.mpr hd)
      (hv.trans hde) t4
  have hax : 9 * ‖c‖ / 8 ≤ ‖a‖ := by linarith only [ha]
  obtain ⟨x, hx, mx⟩ := contractTo a (9 * ‖c‖ / 8) (by positivity) hax
  have left : 2 * ‖c‖ ≤ ‖x‖ + ‖b‖ := by linarith only [hx, hbc, nc]
  by_cases hb : 8 * ‖b‖ ≤ 9 * ‖c‖
  · have g0 := sub_nonneg.mpr hb
    have g1 := sub_nonneg.mpr hbc
    by_cases hE : 4 * ‖d‖ ≤ ‖c‖
    · exact rowE x b c u _ hx g0 g1 (by linarith only [hu, hE])
        (moveTwo mx (stayPut b) h3 left)
    obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hE])
    exact rowF x b c d v _ (sub_nonneg.mpr hax) hx g0 g1 (by linarith only [hE])
      (sub_nonneg.mpr hd) (hv.trans hde) (moveTwo mx (stayPut b) h4 left)
  obtain ⟨y, hy, my⟩ := contractTo b (9 * ‖c‖ / 8) (by positivity) (by linarith only [hb])
  have both : 2 * ‖c‖ ≤ ‖x‖ + ‖y‖ := by linarith only [hx, hy, nc]
  by_cases hG : 4 * ‖d‖ ≤ ‖c‖
  · exact rowG x y c u _ _ hx hy nc (by linarith only [hu, hG]) (moveTwo mx my h3 both)
  obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hG])
  exact rowH x y c d v _ _ hx hy (by linarith only [hG]) (sub_nonneg.mpr hd)
    (hv.trans hde) (moveTwo mx my h4 both)

set_option maxHeartbeats 3000000 in
private lemma largeFourth (x y c d e f g h i : E)
    (hxy : ‖y‖ ≤ ‖x‖) (hyc : ‖c‖ ≤ ‖y‖) (hcd : ‖d‖ ≤ ‖c‖)
    (hde : ‖e‖ ≤ ‖d‖) (hef : ‖f‖ ≤ ‖e‖) (hfg : ‖g‖ ≤ ‖f‖)
    (hgh : ‖h‖ ≤ ‖g‖) (hhi : ‖i‖ ≤ ‖h‖)
    (hd : 9 * ‖c‖ < 25 * ‖d‖)
    (bad4 : 0 < ‖d‖ → Denied [x, y, c, d] e)
    (bad5 : 0 < ‖e‖ → Denied [x, y, c, d, e] f)
    (bad6 : 0 < ‖f‖ → Denied [x, y, c, d, e, f] g)
    (bad7 : 0 < ‖g‖ → Denied [x, y, c, d, e, f, g] h)
    (bad8 : 0 < ‖h‖ → Denied [x, y, c, d, e, f, g, h] i)
    (bad9 : 0 < ‖i‖ → Denied [x, y, c, d, e, f, g, h, i] i) : False := by
  have nc := norm_nonneg c
  obtain ⟨a, ha, ma⟩ := contractTo x ‖c‖ nc (hyc.trans hxy)
  obtain ⟨b, hb, mb⟩ := contractTo y ‖c‖ nc hyc
  have both : 2 * ‖c‖ ≤ ‖a‖ + ‖b‖ := by linarith only [ha, hb]
  have cd := sub_nonneg.mpr hcd
  have de := sub_nonneg.mpr hde
  have ef := sub_nonneg.mpr hef
  have fg := sub_nonneg.mpr hfg
  have gh := sub_nonneg.mpr hgh
  have hi := sub_nonneg.mpr hhi
  by_cases many : 11 * ‖c‖ < 25 * ‖g‖
  · by_cases hP : 20 * ‖h‖ ≤ 9 * ‖c‖
    · obtain ⟨u, hu, h7⟩ := bad7 (by linarith only [many, nc])
      exact rowP a b c d e f g u _ _ ha hb cd de ef fg (by linarith only [many])
        (by linarith only [hu, hP]) (moveTwo ma mb h7 both)
    by_cases hQ : 2 * ‖i‖ ≤ ‖c‖
    · obtain ⟨u, hu, h8⟩ := bad8 (by linarith only [hP, nc])
      exact rowQ a b c d e f g h u _ _ ha hb cd de ef fg gh (by linarith only [hP])
        (by linarith only [hu, hQ]) (moveTwo ma mb h8 both)
    obtain ⟨u, hu, h9⟩ := bad9 (by linarith only [hQ, nc])
    exact rowR a b c d e f g h i u _ _ ha hb cd de ef fg gh hi (by linarith only [hQ])
      hu (moveTwo ma mb h9 both)
  obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [hd, nc])
  have t4 := moveTwo ma mb h4 both
  by_cases small : 10 * ‖e‖ ≤ 3 * ‖c‖
  · by_cases hI : 20 * ‖d‖ ≤ 13 * ‖c‖
    · exact rowI a b c d v _ _ ha hb (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hI)
        (by linarith only [hv, small]) t4
    exact rowJ a b c d v _ _ ha hb (by linarith only [hI]) cd
      (by linarith only [hv, small, nc]) t4
  obtain ⟨u, hu, h5⟩ := bad5 (by linarith only [small, nc])
  have t5 := moveTwo ma mb h5 both
  by_cases mid : 20 * ‖e‖ ≤ 13 * ‖c‖
  · by_cases hkl : 25 * ‖f‖ ≤ 11 * ‖c‖
    · have cap : ‖u‖ ≤ 11 * ‖c‖ / 25 := by linarith only [hu, hkl]
      by_cases hK : 20 * ‖d‖ ≤ 13 * ‖c‖
      · exact rowK a b c d e u _ _ ha hb (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hK)
          (by linarith only [small]) de (hu.trans hef) cap t5
      by_cases hJ : 50 * ‖e‖ ≤ 17 * ‖c‖
      · exact rowJ a b c d v _ _ ha hb (by linarith only [hK]) cd
          (by linarith only [hv, hJ]) t4
      exact rowL a b c d e u _ _ ha hb (by linarith only [hK]) cd (by linarith only [hJ])
        (sub_nonneg.mpr mid) (hu.trans hef) cap t5
    obtain ⟨w, hw, h6⟩ := bad6 (by linarith only [hkl, nc])
    exact rowN a b c d e f w _ _ ha hb cd de ef (sub_nonneg.mpr mid) (by linarith only [hkl])
      (by linarith only [hw, many]) (moveTwo ma mb h6 both)
  by_cases hM : 2 * ‖f‖ ≤ ‖c‖
  · exact rowM a b c d e u _ _ ha hb cd de (by linarith only [mid])
      (by linarith only [hu, hM]) t5
  obtain ⟨w, hw, h6⟩ := bad6 (by linarith only [hM, nc])
  exact rowO a b c d e f w _ _ ha hb cd de ef (by linarith only [hM])
    (by linarith only [hw, many]) (moveTwo ma mb h6 both)

/- The induction uses one path on each smaller list. Its last label
supplies the incoming point. On an empty list this is the origin. -/

private noncomputable def pathBudget (l : List E) : ℝ :=
  3 / 2 * radii l - radii (l.drop 2) / 10000

private def Affordable (l : List E) : Prop :=
  ∃ w : List E, w.Perm l ∧ route 0 w ≤ pathBudget l

private lemma radiiAppend (l w : List E) : radii (l ++ w) = radii l + radii w := by
  simp only [radii, List.map_append, List.sum_append]

private lemma firstTwo (v : E) (l : List E) (h : ∀ x ∈ l, ‖x‖ ≤ ‖v‖) :
    radii l ≤ 2 * ‖v‖ + radii (l.drop 2) := by
  cases l with
  | nil =>
    simp only [radii, List.drop_nil, List.map_nil, List.sum_nil]
    linarith only [norm_nonneg v]
  | cons x t =>
    have hx := h x (by simp)
    cases t with
    | nil =>
      change radii [x] ≤ 2 * ‖v‖ + radii ([] : List E)
      simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith only [hx, norm_nonneg v]
    | cons y t =>
      have hy := h y (by simp)
      change radii (x :: y :: t) ≤ 2 * ‖v‖ + radii t
      simp only [radii, List.map_cons, List.sum_cons]
      linarith only [hx, hy]

private lemma splitCredit (s t : List E) (hl : 3 ≤ s.length)
    (hs : (s ++ t).Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) :
    radii ((s ++ t).drop 2) ≤ credit s + radii (t.drop 2) := by
  cases s with
  | nil => simp at hl
  | cons a s =>
    cases s with
    | nil => simp at hl
    | cons b s =>
      cases s with
      | nil => simp at hl
      | cons c l =>
        have ht : ∀ x ∈ t, ‖x‖ ≤ ‖c‖ := by
          intro x hx
          have h : (c :: (l ++ t)).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := hs.tail.tail
          exact (List.pairwise_cons.mp h).1 x (List.mem_append_right l hx)
        change radii ((c :: l) ++ t) ≤ 2 * ‖c‖ + radii (c :: l) + radii (t.drop 2)
        rw [radiiAppend]
        linarith only [firstTwo c t ht]

private def finishAt : E → List E → E
  | b, [] => b
  | _, x :: l => finishAt x l

private lemma routeAppend (x : E) (l w : List E) :
    route x (l ++ w) = route x l + route (finishAt x l) w := by
  induction l generalizing x with
  | nil => simp [route, finishAt]
  | cons y l ih => simp only [List.cons_append, route, finishAt, ih, add_assoc]

private lemma finishMem (x : E) (l : List E) : finishAt x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [finishAt]
  | cons y l ih => exact List.mem_cons_of_mem x (ih y)

private lemma tailRadius {t w : List E}
    (hs : t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) (hw : w.Perm t) :
    ‖finishAt 0 w‖ ≤ ‖t.headD 0‖ := by
  have hm := (hw.cons (0 : E)).mem_iff.mp (finishMem 0 w)
  rcases List.mem_cons.mp hm with hz | hz
  · rw [hz, norm_zero]
    exact norm_nonneg _
  cases t with
  | nil => simp at hz
  | cons x l =>
    rw [List.headD_cons]
    rcases List.mem_cons.mp hz with he | he
    · exact le_of_eq (congrArg (fun z : E => ‖z‖) he)
    · exact (List.pairwise_cons.mp hs).1 _ he

private def sampleAt (l : List E) (k : ℕ) : E := l.getD k 0

private lemma sampleHead (l : List E) (k : ℕ) :
    sampleAt l k = (l.drop k).headD 0 := by
  simp only [sampleAt, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

private lemma sampleOrder {l : List E} (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) (k : ℕ) :
    ‖sampleAt l (k + 1)‖ ≤ ‖sampleAt l k‖ := by
  rw [sampleHead, sampleHead, List.drop_add_one_eq_tail_drop]
  have h : (l.drop k).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := hs.drop
  generalize l.drop k = t at h ⊢
  cases t with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t => exact (List.pairwise_cons.mp h).1 b (by simp)

private lemma actualLabel {l : List E} {k : ℕ} (h : 0 < ‖sampleAt l k‖) :
    k + 1 ≤ l.length := by
  by_contra ht
  have hh : l.length ≤ k := by omega
  rw [sampleAt, List.getD_eq_default l 0 hh, norm_zero] at h
  exact (lt_irrefl _ h)

private lemma takeSamples (l : List E) (k : ℕ) :
    k ≤ l.length → l.take k = (List.range k).map (sampleAt l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have hk : k < l.length := h
    rw [List.take_succ_eq_append_getElem hk, List.range_succ, List.map_append, ih hk.le]
    have he : sampleAt l k = l[k] := List.getD_eq_getElem l 0 hk
    rw [List.map_cons, List.map_nil, he]

private lemma denial {l : List E} (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖))
    (hf : ∀ w : List E, w.Perm l → pathBudget l < route 0 w)
    (ih : ∀ t : List E, t.length < l.length →
      t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable t)
    (k : ℕ) (hk : 3 ≤ k) (hl : k ≤ l.length) :
    Denied ((List.range k).map (sampleAt l)) (sampleAt l k) := by
  have ht : (l.drop k).length < l.length := by rw [List.length_drop]; omega
  obtain ⟨w, hw, hc⟩ := ih (l.drop k) ht hs.drop
  rw [← takeSamples l k hl, sampleHead]
  refine ⟨finishAt 0 w, tailRadius hs.drop hw, ?_⟩
  intro z hz
  have hperm := (hw.append hz).trans List.perm_append_comm
  rw [List.take_append_drop] at hperm
  have bad := hf (w ++ z) hperm
  rw [routeAppend] at bad
  have hr := radiiAppend (l.take k) (l.drop k)
  have hd := splitCredit (l.take k) (l.drop k) (by rwa [List.length_take_of_le hl])
    (by rwa [List.take_append_drop])
  rw [List.take_append_drop] at hr hd
  unfold pathBudget at bad hc
  linarith only [bad, hc, hr, hd]

set_option maxHeartbeats 1500000 in
private lemma longerPath (l : List E) (hl : 3 ≤ l.length)
    (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖))
    (ih : ∀ t : List E, t.length < l.length →
      t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable t) :
    Affordable l := by
  by_contra hn
  have hf : ∀ w : List E, w.Perm l → pathBudget l < route 0 w := by
    intro w hw
    exact lt_of_not_ge (fun h => hn ⟨w, hw, h⟩)
  let x := sampleAt l
  have step := denial hs hf ih
  have ord := sampleOrder hs
  have d3 : Denied [x 0, x 1, x 2] (x 3) := step 3 (by decide) hl
  have d4 : 0 < ‖x 3‖ → Denied [x 0, x 1, x 2, x 3] (x 4) :=
    fun h => step 4 (by decide) (actualLabel (l := l) (k := 3) h)
  rcases le_or_gt (25 * ‖x 3‖) (9 * ‖x 2‖) with hd | hd
  · exact smallFourth (x 0) (x 1) (x 2) (x 3) (x 4)
      (ord 0) (ord 1) (ord 3) hd d3 d4
  have d5 : 0 < ‖x 4‖ → Denied [x 0, x 1, x 2, x 3, x 4] (x 5) :=
    fun h => step 5 (by decide) (actualLabel (l := l) (k := 4) h)
  have d6 : 0 < ‖x 5‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5] (x 6) :=
    fun h => step 6 (by decide) (actualLabel (l := l) (k := 5) h)
  have d7 : 0 < ‖x 6‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6] (x 7) :=
    fun h => step 7 (by decide) (actualLabel (l := l) (k := 6) h)
  have d8 : 0 < ‖x 7‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] (x 8) :=
    fun h => step 8 (by decide) (actualLabel (l := l) (k := 7) h)
  have d9 : 0 < ‖x 8‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] (x 8) := by
    intro h
    obtain ⟨u, hu, bad⟩ := step 9 (by decide) (actualLabel (l := l) (k := 8) h)
    exact ⟨u, hu.trans (ord 8), bad⟩
  exact largeFourth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    (ord 0) (ord 1) (ord 2) (ord 3) (ord 4) (ord 5) (ord 6) (ord 7)
    hd d4 d5 d6 d7 d8 d9

private lemma shorterPath (l : List E) (hl : ¬ 3 ≤ l.length)
    (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) : Affordable l := by
  cases l with
  | nil => exact ⟨[], List.Perm.refl _, by simp [route, pathBudget, radii]⟩
  | cons a l =>
    cases l with
    | nil =>
      refine ⟨[a], List.Perm.refl _, ?_⟩
      change route 0 [a] ≤ 3 / 2 * radii [a] - radii ([] : List E) / 10000
      simp only [route, radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        dist_zero_left]
      linarith only [norm_nonneg a]
    | cons b l =>
      cases l with
      | nil =>
        have hba : ‖b‖ ≤ ‖a‖ := (List.pairwise_cons.mp hs).1 _ (by simp)
        have ht : dist b a ≤ ‖b‖ + ‖a‖ := by
          simpa only [dist_zero_right, dist_zero_left] using dist_triangle b (0 : E) a
        refine ⟨[b, a], List.Perm.swap a b [], ?_⟩
        change route 0 [b, a] ≤ 3 / 2 * radii [a, b] - radii ([] : List E) / 10000
        simp only [route, radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          dist_zero_left]
        linarith only [hba, ht]
      | cons c t =>
        simp only [List.length_cons] at hl
        omega

private lemma boundedPaths (n : ℕ) :
    ∀ l : List E, l.length ≤ n → l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable l := by
  induction n with
  | zero =>
    intro l h hs
    exact shorterPath l (by omega) hs
  | succ n ih =>
    intro l h hs
    by_cases h3 : 3 ≤ l.length
    · exact longerPath l h3 hs (fun t ht st => ih t (by omega) st)
    · exact shorterPath l h3 hs

private lemma radialSort (l : List E) :
    ∃ q : List E, q.Perm l ∧ q.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := by
  let rel : E → E → Bool := fun x y => decide (‖y‖ ≤ ‖x‖)
  have tr : ∀ a b c, rel a b → rel b c → rel a c := by
    intro a b c hab hbc
    simp only [rel, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have tot : ∀ a b, (rel a b || rel b a) = true := by
    intro a b
    simpa only [rel, Bool.or_eq_true, decide_eq_true_eq] using le_total ‖b‖ ‖a‖
  have hs : (l.mergeSort rel).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := by
    apply (List.pairwise_mergeSort (le := rel) tr tot l).imp
    intro a b hab
    exact of_decide_eq_true (show decide (‖b‖ ≤ ‖a‖) = true from hab)
  exact ⟨_, List.mergeSort_perm l rel, hs⟩

end Geometry

/- In the new tree, the parent of each child is the preceding vertex in
its original star order. The old parent precedes the first child. -/

section Orders

variable {α : Type} [DecidableEq α]

private def preceding : α → List α → α → α
  | v, [], _ => v
  | v, x :: l, y => if y = x then v else preceding x l y

private lemma precedingMem (v : α) (l : List α) (x : α) : preceding v l x ∈ v :: l := by
  induction l generalizing v with
  | nil => simp [preceding]
  | cons y l ih =>
    rw [preceding]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem v (ih y)

private lemma precedingInj (l : List α) :
    ∀ v : α, (v :: l).Nodup → ∀ x ∈ l, ∀ y ∈ l,
      preceding v l x = preceding v l y → x = y := by
  induction l with
  | nil => simp
  | cons z l ih =>
    intro v hd x hx y hy h
    obtain ⟨hv, hz⟩ := List.nodup_cons.mp hd
    simp only [preceding] at h
    by_cases ex : x = z
    · by_cases ey : y = z
      · exact ex.trans ey.symm
      rw [if_pos ex, if_neg ey] at h
      exfalso
      apply hv
      rw [h]
      exact precedingMem z l y
    by_cases ey : y = z
    · rw [if_neg ex, if_pos ey] at h
      exfalso
      apply hv
      rw [← h]
      exact precedingMem z l x
    rw [if_neg ex, if_neg ey] at h
    exact ih z hz x ((List.mem_cons.mp hx).resolve_left ex)
      y ((List.mem_cons.mp hy).resolve_left ey) h

private lemma alongOrder (P : α → Prop) (l : List α) :
    ∀ v : α, l.Nodup → P v → (∀ x ∈ l, P (preceding v l x) → P x) → ∀ x ∈ l, P x := by
  induction l with
  | nil => simp
  | cons z l ih =>
    intro v hd hv step x hx
    obtain ⟨hz, hl⟩ := List.nodup_cons.mp hd
    have pz : P z := step z (by simp) (by simpa [preceding] using hv)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pz
    refine ih z hl pz ?_ x hx
    intro y hy hpy
    have hne : y ≠ z := by
      intro he
      exact hz (he ▸ hy)
    apply step y (List.mem_cons_of_mem _ hy)
    simpa only [preceding, if_neg hne] using hpy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma routeSum (p : α → E) (o : E) (l : List α) :
    ∀ v : α, l.Nodup →
      route (p v - o) (l.map fun x => p x - o) =
        ∑ x ∈ l.toFinset, dist (p (preceding v l x)) (p x) := by
  induction l with
  | nil => simp [route]
  | cons z l ih =>
    intro v hd
    obtain ⟨hz, hl⟩ := List.nodup_cons.mp hd
    have hnot : z ∉ l.toFinset := fun h => hz (List.mem_toFinset.mp h)
    have hdist : dist (p v - o) (p z - o) = dist (p v) (p z) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : p v - o - (p z - o) = p v - p z := by abel
      rw [hsub]
    rw [List.map_cons, route, hdist, ih z hl, List.toFinset_cons, Finset.sum_insert hnot]
    apply congrArg₂ (fun a b : ℝ => a + b)
    · simp [preceding]
    · refine Finset.sum_congr rfl ?_
      intro y hy
      have hne : y ≠ z := by
        intro he
        exact hnot (he ▸ hy)
      simp only [preceding, if_neg hne]

private lemma radialSum (p : α → E) (v : α) (l : List α) (hl : l.Nodup) :
    radii (l.map (fun x => p x - p v)) = ∑ x ∈ l.toFinset, dist (p v) (p x) := by
  rw [List.sum_toFinset _ hl, radii, List.map_map]
  apply congrArg (fun t : List ℝ => t.sum)
  apply List.map_congr_left
  intro x _
  change ‖p x - p v‖ = dist (p v) (p x)
  rw [dist_comm, dist_eq_norm]

end Orders

section Trees

variable {n d : ℕ} {r : Fin n} {t : Fin n → Fin n} {L : Fin n → List (Fin n)}

private lemma childIff {x v : Fin n} :
    x ∈ children r t v ↔ x ≠ r ∧ t x = v := by
  simp [children]

private lemma orderIff (hL : ∀ v, (L v).toFinset = children r t v) {x v : Fin n} :
    x ∈ L v ↔ x ≠ r ∧ t x = v := by
  rw [← List.mem_toFinset, hL, childIff]

private def rewire (r : Fin n) (t : Fin n → Fin n) (L : Fin n → List (Fin n)) (x : Fin n) :=
  if x = r then r else preceding (t x) (L (t x)) x

private lemma rewireEdge (hL : ∀ v, (L v).toFinset = children r t v)
    {x v : Fin n} (h : x ∈ L v) : rewire r t L x = preceding v (L v) x := by
  obtain ⟨hx, he⟩ := (orderIff hL).mp h
  simp only [rewire, if_neg hx, he]

private lemma rewireTree (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v) :
    RootedTree r (rewire r t L) := by
  let u := rewire r t L
  let P : Fin n → Prop := fun x => ∃ k : ℕ, (u^[k]) x = r
  have down : ∀ v, P v → ∀ x ∈ L v, P x := by
    intro v hv
    apply alongOrder P (L v) v (hn v) hv
    intro x hx hp
    obtain ⟨j, hj⟩ := hp
    refine ⟨j + 1, ?_⟩
    have hu : u x = preceding v (L v) x := rewireEdge hL hx
    rw [Function.iterate_succ_apply, hu]
    exact hj
  refine ⟨by simp [rewire], ?_⟩
  intro x
  obtain ⟨k, hk⟩ := ht.2 x
  change P x
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    rw [Function.iterate_succ_apply] at hk
    exact down (t x) (ih (t x) hk) x ((orderIff hL).mpr ⟨hx, rfl⟩)

private lemma rewireDegree (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v)
    (v : Fin n) : treeDegree r (rewire r t L) v ≤ 3 := by
  have hd : ∀ w, (w :: L w).Nodup := by
    intro w
    refine List.nodup_cons.mpr ⟨?_, hn w⟩
    intro hw
    obtain ⟨hne, hfix⟩ := (orderIff hL).mp hw
    obtain ⟨k, hk⟩ := ht.2 w
    exact hne ((Function.iterate_fixed hfix k).symm.trans hk)
  let S := children r (rewire r t L) v
  let part := fun w => S.filter fun x => t x = w
  have one : ∀ w : Fin n, (part w).card ≤ 1 := by
    intro w
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hxw⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyw⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxr, hxv⟩ := childIff.mp hxS
    obtain ⟨hyr, hyv⟩ := childIff.mp hyS
    have hxL : x ∈ L w := (orderIff hL).mpr ⟨hxr, hxw⟩
    have hyL : y ∈ L w := (orderIff hL).mpr ⟨hyr, hyw⟩
    rw [rewireEdge hL hxL] at hxv
    rw [rewireEdge hL hyL] at hyv
    exact precedingInj (L w) w (hd w) x hxL y hyL (hxv.trans hyv.symm)
  have hsub : S ⊆ part v ∪ part (t v) := by
    intro x hx
    obtain ⟨hxr, hxv⟩ := childIff.mp hx
    have hxL : x ∈ L (t x) := (orderIff hL).mpr ⟨hxr, rfl⟩
    rw [rewireEdge hL hxL] at hxv
    have hv : v ∈ t x :: L (t x) := by
      rw [← hxv]
      exact precedingMem (t x) (L (t x)) x
    rcases List.mem_cons.mp hv with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h.symm⟩))
    · have he : t v = t x := ((orderIff hL).mp h).2
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, he.symm⟩))
  have htwo : S.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (one v) (one (t v))))
  change S.card + (if v = r then 0 else 1) ≤ 3
  split <;> omega

private lemma groupStars (p : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n) (t u : Fin n → Fin n) :
    (∑ v, ∑ x ∈ children r t v, dist (p (u x)) (p x)) = treeLength p r u :=
  Finset.sum_fiberwise (Finset.univ.erase r) t (fun x => dist (p (u x)) (p x))

private def HasTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n) (C : ℝ) : Prop :=
  ∃ u : Fin n → Fin n, RootedTree r u ∧ (∀ v, treeDegree r u v ≤ 3) ∧
    treeLength p r u ≤ C

private lemma rewireCost (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v)
    (budget : Fin n → ℝ) (hcost : ∀ v,
      (∑ x ∈ children r t v, dist (p (preceding v (L v) x)) (p x)) ≤ budget v) :
    HasTree p r (∑ v, budget v) := by
  refine ⟨rewire r t L, rewireTree ht hn hL, rewireDegree ht hn hL, ?_⟩
  rw [← groupStars p r t (rewire r t L)]
  apply Finset.sum_le_sum
  intro v _
  refine le_trans ?_ (hcost v)
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hm : x ∈ L v := (orderIff hL).mpr (childIff.mp hx)
  rw [rewireEdge hL hm]

end Trees

/- Separate the two longest edges of every star having at least two
children. The remaining children form the side list. -/

section Plans

variable {n d : ℕ} {r : Fin n} {t : Fin n → Fin n}

private structure Plan (n : ℕ) where
  side : List (Fin n)
  lo : Fin n
  hi : Fin n
  live : Bool

private def Plan.members (s : Plan n) : List (Fin n) :=
  if s.live then s.hi :: s.lo :: s.side else s.side

private def Plan.front (s : Plan n) (k : Bool) : Fin n :=
  if k then s.hi else s.lo

private def Plan.back (s : Plan n) (k : Bool) : Fin n :=
  if k then s.lo else s.hi

private def Plan.stem (s : Plan n) (k : Bool) : List (Fin n) :=
  if s.live then s.side ++ [s.front k] else s.side

private structure Good (r : Fin n) (t : Fin n → Fin n) (v : Fin n) (s : Plan n) : Prop where
  clean : (v :: s.members).Nodup
  cover : s.members.toFinset = children r t v
  idle : s.live = false → s.lo = v ∧ s.hi = v ∧ s.side.length ≤ 1

private noncomputable def major (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : ℝ := dist (p v) (p s.lo) + dist (p v) (p s.hi)

private noncomputable def minor (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : ℝ := radii (s.side.map (fun x => p x - p v))

private lemma majorNonneg (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : 0 ≤ major p v s := add_nonneg dist_nonneg dist_nonneg

private lemma minorNonneg (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : 0 ≤ minor p v s := by
  unfold minor radii
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

private lemma majorIdle {s : Plan n} {v : Fin n} (hs : Good r t v s)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (h : s.live = false) : major p v s = 0 := by
  obtain ⟨hl, hh, _⟩ := hs.idle h
  simp [major, hl, hh]

private lemma radiiCons (p : Fin n → EuclideanSpace ℝ (Fin d)) (v x : Fin n)
    (l : List (Fin n)) :
    radii ((x :: l).map (fun y => p y - p v)) =
      dist (p v) (p x) + radii (l.map (fun y => p y - p v)) := by
  simp only [radii, List.map_cons, List.sum_cons]
  rw [dist_comm (p v) (p x), dist_eq_norm]

private lemma starValue (p : Fin n → EuclideanSpace ℝ (Fin d)) {v : Fin n} {s : Plan n}
    (hs : Good r t v s) :
    (∑ x ∈ children r t v, dist (p v) (p x)) = major p v s + minor p v s := by
  rw [← hs.cover, ← radialSum p v s.members (List.nodup_cons.mp hs.clean).2]
  cases h : s.live with
  | false =>
    rw [majorIdle hs p h, zero_add]
    simp [Plan.members, h, minor]
  | true =>
    have hm : s.members = s.hi :: s.lo :: s.side := by simp [Plan.members, h]
    rw [hm, radiiCons, radiiCons]
    unfold major minor
    ring

set_option maxHeartbeats 1500000 in
private lemma starData (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (v : Fin n) :
    ∃ s : Plan n, Good r t v s ∧ dist (p v) (p s.lo) ≤ dist (p v) (p s.hi) ∧
      ∃ w : List (Fin n), w.Nodup ∧ w.toFinset = children r t v ∧
        (∑ x ∈ children r t v, dist (p (preceding v w x)) (p x)) ≤
          3 / 2 * major p v s + 14999 / 10000 * minor p v s := by
  let f := fun x => p x - p v
  obtain ⟨q, hq, hs⟩ := radialSort ((children r t v).toList.map f)
  obtain ⟨l, hl, he⟩ := liftOrder hq
  rw [← he] at hs
  have nd := hl.nodup_iff.mpr (children r t v).nodup_toList
  have cov := (List.toFinset_eq_of_perm _ _ hl).trans (children r t v).toList_toFinset
  have clean : (v :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, nd⟩
    intro hv
    have hv' : v ∈ children r t v := by rw [← cov]; exact List.mem_toFinset.mpr hv
    obtain ⟨hne, hfix⟩ := childIff.mp hv'
    obtain ⟨k, hk⟩ := ht.2 v
    exact hne ((Function.iterate_fixed hfix k).symm.trans hk)
  cases l with
  | nil =>
    refine ⟨⟨[], v, v, false⟩, ⟨clean, cov, fun _ => ⟨rfl, rfl, by simp⟩⟩,
      le_rfl, [], nd, cov, ?_⟩
    rw [← cov]
    simp [major, minor, radii]
  | cons b l =>
    cases l with
    | nil =>
      refine ⟨⟨[b], v, v, false⟩, ⟨clean, cov, fun _ => ⟨rfl, rfl, by simp⟩⟩,
        le_rfl, [b], nd, cov, ?_⟩
      have h : dist (p v) (p b) ≤ 14999 / 10000 * dist (p v) (p b) := by
        linarith only [dist_nonneg (x := p v) (y := p b)]
      have hm : minor p v ⟨[b], v, v, false⟩ = dist (p v) (p b) := by
        change radii ([b].map (fun x => p x - p v)) = dist (p v) (p b)
        rw [radiiCons]
        simp [radii]
      rw [← cov, hm]
      simpa [preceding, major] using h
    | cons a l =>
      have hab : ‖p a - p v‖ ≤ ‖p b - p v‖ := by
        change (f b :: f a :: l.map f).Pairwise (fun x y => ‖y‖ ≤ ‖x‖) at hs
        exact (List.pairwise_cons.mp hs).1 (f a) List.mem_cons_self
      have ord : dist (p v) (p a) ≤ dist (p v) (p b) := by
        rw [dist_comm (p v) (p a), dist_comm (p v) (p b), dist_eq_norm, dist_eq_norm]
        exact hab
      obtain ⟨z, hz, cost⟩ := boundedPaths ((b :: a :: l).map f).length
        ((b :: a :: l).map f) le_rfl hs
      obtain ⟨w, hw, hwz⟩ := liftOrder hz
      have nw := hw.nodup_iff.mpr nd
      have cw := (List.toFinset_eq_of_perm _ _ hw).trans cov
      refine ⟨⟨l, a, b, true⟩, ⟨clean, cov, by simp⟩, ord, w, nw, cw, ?_⟩
      rw [← hwz] at cost
      have hh := routeSum p (p v) w v nw
      rw [sub_self, cw] at hh
      refine (hh.symm.le.trans cost).trans (le_of_eq ?_)
      change 3 / 2 * radii ((b :: a :: l).map (fun x => p x - p v)) -
        radii (l.map (fun x => p x - p v)) / 10000 =
        3 / 2 * (dist (p v) (p a) + dist (p v) (p b)) +
        14999 / 10000 * radii (l.map (fun x => p x - p v))
      rw [radiiCons, radiiCons]
      ring

private lemma pathTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (F : Fin n → Plan n)
    (ho : ∀ v, ∃ w : List (Fin n), w.Nodup ∧ w.toFinset = children r t v ∧
      (∑ x ∈ children r t v, dist (p (preceding v w x)) (p x)) ≤
        3 / 2 * major p v (F v) + 14999 / 10000 * minor p v (F v)) :
    HasTree p r (3 / 2 * (∑ v, major p v (F v)) +
      14999 / 10000 * (∑ v, minor p v (F v))) := by
  choose L hn hl hc using ho
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact rewireCost p ht hn hl _ hc

private lemma treeValue (p : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n)
    (t : Fin n → Fin n) (F : Fin n → Plan n) (h : ∀ v, Good r t v (F v)) :
    treeLength p r t = (∑ v, major p v (F v)) + ∑ v, minor p v (F v) := by
  rw [← groupStars p r t t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [← starValue p (h v)]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [(childIff.mp hx).2]

end Plans

section LocalOrder

variable {n : ℕ} {r v x : Fin n} {t : Fin n → Fin n} {s : Plan n}

private lemma Good.kid (h : Good r t v s) :
    x ∈ s.members ↔ x ≠ r ∧ t x = v := by
  rw [← List.mem_toFinset, h.cover, childIff]

private lemma Plan.activePerm (s : Plan n) (k : Bool) (hs : s.live = true) :
    (s.back k :: s.stem k).Perm s.members := by
  rw [Plan.stem, if_pos hs, Plan.members, if_pos hs]
  refine ((List.perm_append_singleton (s.front k) s.side).cons (s.back k)).trans ?_
  cases k with
  | false => exact List.Perm.refl _
  | true => exact List.Perm.swap s.hi s.lo s.side

private lemma Plan.sideIn (hx : x ∈ s.side) (k : Bool) : x ∈ s.stem k := by
  unfold Plan.stem
  split
  · exact List.mem_append_left _ hx
  · exact hx

private lemma Plan.stemIn (k : Bool) (hx : x ∈ s.stem k) : x ∈ s.members := by
  cases h : s.live with
  | false => simpa [Plan.stem, Plan.members, h] using hx
  | true => exact (s.activePerm k h).mem_iff.mp (List.mem_cons_of_mem _ hx)

private lemma Plan.frontIn (s : Plan n) (k : Bool) (ha : s.live = true) :
    s.front k ∈ s.stem k := by
  simp [Plan.stem, ha]

private lemma Plan.backIn (s : Plan n) (k : Bool) (ha : s.live = true) :
    s.back k ∈ s.members := (s.activePerm k ha).mem_iff.mp List.mem_cons_self

private lemma Good.frontKid (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ≠ r ∧ t (s.front k) = v :=
  h.kid.mp (Plan.stemIn k (s.frontIn k ha))

private lemma Good.backKid (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.back k ≠ r ∧ t (s.back k) = v := h.kid.mp (s.backIn k ha)

private lemma Good.ordered (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    (s.back k :: s.stem k).Nodup :=
  (s.activePerm k ha).nodup_iff.mpr (List.nodup_cons.mp h.clean).2

private lemma Good.stemClean (h : Good r t v s) (k : Bool) : (v :: s.stem k).Nodup := by
  cases he : s.live with
  | false => simpa [Plan.members, Plan.stem, he] using h.clean
  | true =>
    refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp (h.ordered k he)).2⟩
    exact fun hx => (List.nodup_cons.mp h.clean).1 (Plan.stemIn k hx)

private lemma Good.backOff (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.back k ∉ s.stem k := (List.nodup_cons.mp (h.ordered k ha)).1

private lemma Good.frontOff (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ∉ s.side := by
  have hn := (List.nodup_cons.mp (h.stemClean k)).2
  rw [Plan.stem, if_pos ha] at hn
  exact (List.nodup_cons.mp ((List.perm_append_singleton _ _).nodup hn)).1

private lemma Good.sideClean (h : Good r t v s) : s.side.Nodup := by
  have hn := (List.nodup_cons.mp h.clean).2
  unfold Plan.members at hn
  split at hn
  · exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
  · exact hn

private lemma Good.separate (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ≠ s.back k := by
  intro he
  exact h.backOff k ha (he ▸ s.frontIn k ha)

private lemma stemPred (a x v : Fin n) (l : List (Fin n)) (hx : x ∈ l ++ [a]) :
    preceding v (l ++ [a]) x ∈ v :: l := by
  induction l generalizing v with
  | nil =>
    have he : x = a := by simpa using hx
    simp [preceding, he]
  | cons y l ih =>
    rw [List.cons_append, preceding]
    split
    · exact List.mem_cons_self
    · rename_i hne
      rw [List.cons_append, List.mem_cons] at hx
      exact List.mem_cons_of_mem _ (ih y (hx.resolve_left hne))

private def LowChild (t : Fin n → Fin n) (F : Fin n → Plan n) (x : Fin n) : Prop :=
  (F (t x)).live = true ∧ x ∈ (F (t x)).side

private instance lowDec (t : Fin n → Fin n) (F : Fin n → Plan n) (x : Fin n) :
    Decidable (LowChild t F x) := by
  unfold LowChild
  infer_instance

variable {F : Fin n → Plan n}

private lemma lowInfo (h : ∀ v, Good r t v (F v)) (hx : LowChild t F x) :
    x ≠ r ∧ x ≠ t x := by
  have hm := Plan.stemIn false (Plan.sideIn hx.2 false)
  refine ⟨((h (t x)).kid.mp hm).1, ?_⟩
  intro he
  apply (List.nodup_cons.mp (h (t x)).clean).1
  exact Eq.mp (congrArg (fun y => y ∈ (F (t x)).members) he) hm

private lemma frontNotLow (h : ∀ v, Good r t v (F v)) (k : Bool)
    (hv : (F v).live = true) : ¬ LowChild t F ((F v).front k) := by
  intro hl
  have hmem := hl.2
  rw [((h v).frontKid k hv).2] at hmem
  exact (h v).frontOff k hv hmem

private lemma backNotLow (h : ∀ v, Good r t v (F v)) (k : Bool)
    (hv : (F v).live = true) : ¬ LowChild t F ((F v).back k) := by
  intro hl
  have hmem := hl.2
  rw [((h v).backKid k hv).2] at hmem
  exact (h v).backOff k hv (Plan.sideIn hmem k)

private lemma prevLow (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hx : x ∈ (F v).stem k) (hne : preceding v ((F v).stem k) x ≠ v) :
    LowChild t F (preceding v ((F v).stem k) x) := by
  cases hv : (F v).live with
  | true =>
    have hm : preceding v ((F v).stem k) x ∈ v :: (F v).side := by
      rw [Plan.stem, if_pos hv] at hx ⊢
      exact stemPred _ _ _ _ hx
    have hs := (List.mem_cons.mp hm).resolve_left hne
    have ht := ((h v).kid.mp (Plan.stemIn k (Plan.sideIn hs k))).2
    unfold LowChild
    rw [ht]
    exact ⟨hv, hs⟩
  | false =>
    exfalso
    apply hne
    have hl := ((h v).idle hv).2.2
    have hn : ¬ (F v).live = true := by simp [hv]
    rw [Plan.stem, if_neg hn] at hx ⊢
    generalize (F v).side = l at hx hl ⊢
    cases l with
    | nil => simp at hx
    | cons a l =>
      cases l with
      | nil =>
        have he : x = a := by simpa using hx
        simp [preceding, he]
      | cons b l =>
        simp only [List.length_cons] at hl
        omega

end LocalOrder

/- In each alternative tree, follow the side list and then the front
child. Attach the back child separately, at a vertex q v. The safety
conditions are local, including when centers are parent and child. -/

section Rebuild

variable {n d : ℕ} {r v x : Fin n} {t : Fin n → Fin n} {F : Fin n → Plan n}
    {k : Fin n → Bool} {q : Fin n → Fin n}

private def Near (t : Fin n → Fin n) (F : Fin n → Plan n) (v w : Fin n) : Prop :=
  (w = t v ∧ LowChild t F v) ∨ (v = t w ∧ LowChild t F w) ∨
    (t v = t w ∧ LowChild t F v ∧ LowChild t F w)

private lemma Near.flip {w : Fin n} (h : Near t F v w) : Near t F w v := by
  rcases h with h | h | ⟨he, hv, hw⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨he.symm, hw, hv⟩)

private structure Safe (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) : Prop where
  free : ∀ v, (F v).live = true → ¬ LowChild t F (q v)
  unique : ∀ v w, (F v).live = true → (F w).live = true → q v = q w → v = w
  source : ∀ v, (F v).live = true →
    q v = v ∨ q v = (F v).front (k v) ∨
      ∃ w, (F w).live = true ∧ Near t F v w ∧
        q w = (F w).front (k w) ∧ q v = (F w).back (k w)

private def rebuild (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) (x : Fin n) : Fin n :=
  if x = r then r
  else if (F (t x)).live = true ∧ x = (F (t x)).back (k (t x)) then q (t x)
  else preceding (t x) ((F (t x)).stem (k (t x))) x

private lemma stemEdge (h : ∀ v, Good r t v (F v))
    (k : Fin n → Bool) (q : Fin n → Fin n) (hx : x ∈ (F v).stem (k v)) :
    rebuild r t F k q x = preceding v ((F v).stem (k v)) x := by
  obtain ⟨hr, hv⟩ := (h v).kid.mp (Plan.stemIn (k v) hx)
  rw [rebuild, if_neg hr, hv]
  have hn : ¬ ((F v).live = true ∧ x = (F v).back (k v)) := by
    rintro ⟨ha, he⟩
    exact (h v).backOff (k v) ha (he ▸ hx)
  rw [if_neg hn]

private lemma backEdge (h : ∀ v, Good r t v (F v))
    (k : Fin n → Bool) (q : Fin n → Fin n) (hv : (F v).live = true) :
    rebuild r t F k q ((F v).back (k v)) = q v := by
  obtain ⟨hr, ht⟩ := (h v).backKid (k v) hv
  have hb : (F v).live = true ∧ (F v).back (k v) = (F v).back (k v) := ⟨hv, rfl⟩
  rw [rebuild, if_neg hr, ht, if_pos hb]

private lemma childRoles (h : ∀ v, Good r t v (F v)) (k : Fin n → Bool)
    (hx : x ≠ r) (ht : t x = v) :
    x ∈ (F v).stem (k v) ∨ ((F v).live = true ∧ x = (F v).back (k v)) := by
  have hm := (h v).kid.mpr ⟨hx, ht⟩
  cases hv : (F v).live with
  | false =>
    left
    simpa [Plan.stem, Plan.members, hv] using hm
  | true =>
    rcases List.mem_cons.mp (((F v).activePerm (k v) hv).mem_iff.mpr hm) with he | he
    · exact Or.inr ⟨by simp [hv], he⟩
    · exact Or.inl he

set_option maxHeartbeats 1500000 in
private lemma rebuildTree (ht : RootedTree r t) (h : ∀ v, Good r t v (F v))
    (hs : Safe t F k q) : RootedTree r (rebuild r t F k q) := by
  let u := rebuild r t F k q
  let P : Fin n → Prop := fun y => ∃ j : ℕ, (u^[j]) y = r
  have root : P r := ⟨0, rfl⟩
  have step : ∀ x, P (u x) → P x := by
    rintro x ⟨j, hj⟩
    exact ⟨j + 1, hj⟩
  have stem : ∀ v, P v → ∀ x ∈ (F v).stem (k v), P x := by
    intro v hv
    apply alongOrder P _ v (List.nodup_cons.mp ((h v).stemClean (k v))).2 hv
    intro x hx hp
    apply step x
    have he : u x = preceding v ((F v).stem (k v)) x := stemEdge h k q hx
    rw [he]
    exact hp
  have side : ∀ w, LowChild t F w → P (t w) → P w := by
    intro w hw hp
    exact stem (t w) hp w (Plan.sideIn hw.2 _)
  have close : ∀ v w, P (t v) → P v → Near t F v w → P w := by
    intro v w hp hv hw
    rcases hw with ⟨he, _⟩ | ⟨he, hw⟩ | ⟨he, _, hw⟩
    · exact he.symm ▸ hp
    · exact side w hw (he ▸ hv)
    · exact side w hw (he ▸ hp)
  have reachBack : ∀ v, P v → (F v).live = true →
      q v = (F v).front (k v) → P ((F v).back (k v)) := by
    intro v hv ha he
    apply step
    have hu : u ((F v).back (k v)) = q v := backEdge h k q ha
    rw [hu, he]
    exact stem v hv _ ((F v).frontIn _ ha)
  have down : ∀ v, P (t v) → P v → ∀ x, x ≠ r → t x = v → P x := by
    intro v hp hv x hx htx
    rcases childRoles h k hx htx with hm | ⟨ha, he⟩
    · exact stem v hv x hm
    rw [he]
    apply step
    have hu : u ((F v).back (k v)) = q v := backEdge h k q ha
    rw [hu]
    rcases hs.source v ha with H | H | ⟨w, hw, hn, hq, H⟩
    · rw [H]; exact hv
    · rw [H]; exact stem v hv _ ((F v).frontIn _ ha)
    · rw [H]; exact reachBack w (close v w hp hv hn) hw hq
  refine ⟨by simp [rebuild], ?_⟩
  intro x
  obtain ⟨j, hj⟩ := ht.2 x
  suffices hh : P (t x) ∧ P x from hh.2
  induction j generalizing x with
  | zero =>
    change x = r at hj
    rw [hj, ht.1]
    exact ⟨root, root⟩
  | succ j ih =>
    by_cases hx : x = r
    · rw [hx, ht.1]
      exact ⟨root, root⟩
    rw [Function.iterate_succ_apply] at hj
    obtain ⟨h1, h2⟩ := ih (t x) hj
    exact ⟨h2, down (t x) h1 h2 x hx rfl⟩

private lemma otherChild (h : ∀ v, Good r t v (F v))
    (hx : x ∈ children r (rebuild r t F k q) v) (hn : x ∉ (F v).stem (k v)) :
    (LowChild t F v ∧ x ∈ (F (t v)).stem (k (t v))) ∨
      ∃ w, (F w).live = true ∧ x = (F w).back (k w) ∧ q w = v := by
  obtain ⟨hr, he⟩ := childIff.mp hx
  rcases childRoles h k hr (rfl : t x = t x) with hm | ⟨ha, hb⟩
  · have hne : v ≠ t x := by intro H; rw [← H] at hm; exact hn hm
    rw [stemEdge h k q hm] at he
    have hl := prevLow h hm (fun eq => hne (he.symm.trans eq))
    rw [he] at hl
    have hh := precedingMem (t x) ((F (t x)).stem (k (t x))) x
    rw [he] at hh
    have hv := (List.mem_cons.mp hh).resolve_left hne
    have ht := ((h (t x)).kid.mp (Plan.stemIn _ hv)).2
    left
    refine ⟨hl, ?_⟩
    rw [ht]
    exact hm
  · refine Or.inr ⟨t x, ha, hb, ?_⟩
    exact (backEdge h k q ha).symm.trans ((congrArg (rebuild r t F k q) hb.symm).trans he)

set_option maxHeartbeats 1500000 in
private lemma rebuildDegree (h : ∀ v, Good r t v (F v)) (hs : Safe t F k q)
    (v : Fin n) : treeDegree r (rebuild r t F k q) v ≤ 3 := by
  let S := children r (rebuild r t F k q) v
  let A := S.filter fun x => x ∈ (F v).stem (k v)
  let B := S.filter fun x => x ∉ (F v).stem (k v)
  have one : ∀ w, ∀ x ∈ S, ∀ y ∈ S, x ∈ (F w).stem (k w) → y ∈ (F w).stem (k w) → x = y := by
    intro w x hx y hy hxw hyw
    have ex := (childIff.mp hx).2
    have ey := (childIff.mp hy).2
    rw [stemEdge h k q hxw] at ex
    rw [stemEdge h k q hyw] at ey
    exact precedingInj _ w ((h w).stemClean (k w)) x hxw y hyw (ex.trans ey.symm)
  have ha : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyv⟩ := Finset.mem_filter.mp hy
    exact one v x hx y hy hxv hyv
  have hb : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyv⟩ := Finset.mem_filter.mp hy
    have ox := otherChild h hx hxv
    have oy := otherChild h hy hyv
    rcases ox with ⟨hl, hxs⟩ | ⟨w, hw, he, hwv⟩
    · rcases oy with ⟨_, hys⟩ | ⟨w, hw, _, hwv⟩
      · exact one (t v) x hx y hy hxs hys
      · exact False.elim (hs.free w hw (hwv.symm ▸ hl))
    · rcases oy with ⟨hl, _⟩ | ⟨z, hz, he', hzv⟩
      · exact False.elim (hs.free w hw (hwv.symm ▸ hl))
      · have ew := hs.unique w z hw hz (hwv.trans hzv.symm)
        rw [he, he', ew]
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    by_cases hm : x ∈ (F v).stem (k v)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, hm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hm⟩))
  have htwo : S.card ≤ 2 := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
  change S.card + (if v = r then 0 else 1) ≤ 3
  split <;> omega

private noncomputable def price (p : Fin n → EuclideanSpace ℝ (Fin d)) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) (v : Fin n) : ℝ :=
  if (F v).live then
    dist (p v) (p ((F v).front (k v))) + dist (p (q v)) (p ((F v).back (k v)))
  else 0

private lemma routeSlack {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (l z : List E) : route x (l ++ z) ≤ ‖x‖ + 2 * radii l + route 0 z := by
  induction l generalizing x with
  | nil =>
    cases z with
    | nil => simpa [route, radii] using norm_nonneg x
    | cons a z =>
      have ht := dist_triangle x (0 : E) a
      rw [dist_zero_right] at ht
      simp only [List.nil_append, route, radii, List.map_nil, List.sum_nil]
      linarith only [ht]
  | cons a l ih =>
    have ht := dist_triangle x (0 : E) a
    rw [dist_zero_right, dist_zero_left] at ht
    simp only [List.cons_append, route, radii, List.map_cons, List.sum_cons]
    have hb := ih a
    unfold radii at hb
    linarith only [ht, hb]

set_option maxHeartbeats 900000 in
private lemma rebuildLocal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) (k : Fin n → Bool) (q : Fin n → Fin n) (v : Fin n) :
    (∑ x ∈ children r t v, dist (p (rebuild r t F k q x)) (p x)) ≤
      price p F k q v + 2 * minor p v (F v) := by
  let L := (F v).stem (k v)
  let f := fun x => p x - p v
  let cost := fun x => dist (p (rebuild r t F k q x)) (p x)
  have eq : (∑ x ∈ L.toFinset, cost x) = route 0 (L.map f) := by
    have hh := routeSum p (p v) L v (List.nodup_cons.mp ((h v).stemClean (k v))).2
    rw [sub_self] at hh
    refine Eq.trans ?_ hh.symm
    refine Finset.sum_congr rfl ?_
    intro x hx
    unfold cost
    rw [stemEdge h k q (show x ∈ (F v).stem (k v) from List.mem_toFinset.mp hx)]
  change (∑ x ∈ children r t v, cost x) ≤ price p F k q v + 2 * minor p v (F v)
  have bound := routeSlack (0 : EuclideanSpace ℝ (Fin d)) ((F v).side.map f)
  cases hv : (F v).live with
  | false =>
    have hl : L = (F v).side := by simp [L, Plan.stem, hv]
    have hcov : children r t v = L.toFinset := by
      rw [← (h v).cover, hl]
      simp [Plan.members, hv]
    rw [hcov, eq, hl]
    simpa [price, hv, minor, f, route] using bound []
  | true =>
    let a := (F v).front (k v)
    let b := (F v).back (k v)
    have hcov : children r t v = insert b L.toFinset := by
      have hh := List.toFinset_eq_of_perm _ _ ((F v).activePerm (k v) hv)
      rw [← (h v).cover, ← hh, List.toFinset_cons]
    have hb : b ∉ L.toFinset := fun hh => (h v).backOff _ hv (List.mem_toFinset.mp hh)
    have he : cost b = dist (p (q v)) (p b) := by
      unfold cost b
      rw [backEdge h k q hv]
    have hl : L.map f = (F v).side.map f ++ [f a] := by
      simp [L, Plan.stem, hv, a]
    have ho : route 0 [f a] = dist (p v) (p a) := by
      simp only [route, add_zero, dist_zero_left]
      unfold f
      rw [dist_comm (p v) (p a), dist_eq_norm]
    have hc := bound [f a]
    rw [norm_zero, zero_add, ho] at hc
    rw [hcov, Finset.sum_insert hb, he, eq, hl, price, if_pos hv]
    change dist (p (q v)) (p b) + route 0 ((F v).side.map f ++ [f a]) ≤
      dist (p v) (p a) + dist (p (q v)) (p b) + 2 * radii ((F v).side.map f)
    linarith only [hc]

private lemma branchTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v)) (hs : Safe t F k q) :
    HasTree p r ((∑ v, price p F k q v) + 2 * ∑ v, minor p v (F v)) := by
  refine ⟨rebuild r t F k q, rebuildTree ht h hs, rebuildDegree h hs, ?_⟩
  rw [← groupStars p r t (rebuild r t F k q), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => rebuildLocal p h k q v

end Rebuild

/- One order keeps both large children at the end of the path. In each
of two complementary orders a free center attaches its last child directly. -/

section Split

variable {n d : ℕ} {r v w : Fin n} {t : Fin n → Fin n} {F : Fin n → Plan n}

private def CanSplit (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Prop :=
  v = r ∨ (F (t v)).live = false ∨ v = (F (t v)).back k

private instance canDec (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Decidable (CanSplit r t F k v) := by
  unfold CanSplit
  infer_instance

private def plainQ (F : Fin n → Plan n) (v : Fin n) := (F v).front false

private def splitQ (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Fin n :=
  if CanSplit r t F k v then v else (F v).front k

private noncomputable def lowMass (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  if LowChild t F v then major p v (F v) else 0

private lemma oneSplit (h : ∀ v, Good r t v (F v)) (hv : ¬ LowChild t F v) :
    CanSplit r t F false v ∨ CanSplit r t F true v := by
  by_cases hr : v = r
  · exact Or.inl (Or.inl hr)
  cases ha : (F (t v)).live with
  | false => exact Or.inl (Or.inr (Or.inl ha))
  | true =>
    have hm := (h (t v)).kid.mpr ⟨hr, rfl⟩
    rw [Plan.members, if_pos ha, List.mem_cons, List.mem_cons] at hm
    rcases hm with hh | hl | hs
    · exact Or.inl (Or.inr (Or.inr hh))
    · exact Or.inr (Or.inr (Or.inr hl))
    · exact False.elim (hv ⟨ha, hs⟩)

private lemma splitFree (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hf : CanSplit r t F k v) : ¬ LowChild t F v := by
  intro hl
  rcases hf with hr | hi | hb
  · exact (lowInfo h hl).1 hr
  · rw [hl.1] at hi
    contradiction
  · exact (h (t v)).backOff k hl.1
      (Eq.mp (congrArg (fun z => z ∈ (F (t v)).stem k) hb) (Plan.sideIn hl.2 k))

private lemma noSplitFront (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hf : CanSplit r t F k v) (hw : (F w).live = true) : v ≠ (F w).front k := by
  intro he
  obtain ⟨hr, ht⟩ := (h w).frontKid k hw
  have hv : t v = w := (congrArg t he).trans ht
  rcases hf with hroot | hi | hb
  · exact hr (he.symm.trans hroot)
  · rw [hv, hw] at hi
    contradiction
  · rw [hv] at hb
    exact (h w).separate k hw (he.symm.trans hb)

private lemma plainSafe (h : ∀ v, Good r t v (F v)) :
    Safe t F (fun _ => false) (plainQ F) := by
  refine ⟨fun v hv => frontNotLow h false hv, ?_, fun _ _ => Or.inr (Or.inl rfl)⟩
  intro v w hv hw he
  exact ((h v).frontKid false hv).2.symm.trans
    ((congrArg t he).trans ((h w).frontKid false hw).2)

private lemma splitSafe (h : ∀ v, Good r t v (F v)) (k : Bool) :
    Safe t F (fun _ => k) (splitQ r t F k) := by
  constructor
  · intro v hv
    unfold splitQ
    split
    · rename_i hf
      exact splitFree h hf
    · exact frontNotLow h k hv
  · intro v w hv hw he
    by_cases hf : CanSplit r t F k v
    · by_cases hg : CanSplit r t F k w
      · simpa only [splitQ, if_pos hf, if_pos hg] using he
      · simp only [splitQ, if_pos hf, if_neg hg] at he
        exact False.elim (noSplitFront h hf hw he)
    by_cases hg : CanSplit r t F k w
    · simp only [splitQ, if_neg hf, if_pos hg] at he
      exact False.elim (noSplitFront h hg hv he.symm)
    simp only [splitQ, if_neg hf, if_neg hg] at he
    exact ((h v).frontKid k hv).2.symm.trans ((congrArg t he).trans ((h w).frontKid k hw).2)
  · intro v _
    by_cases hf : CanSplit r t F k v
    · exact Or.inl (if_pos hf)
    · exact Or.inr (Or.inl (if_neg hf))

private lemma twoRadii (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) (k : Bool) :
    dist (p v) (p (s.front k)) + dist (p v) (p (s.back k)) = major p v s := by
  cases k with
  | false => rfl
  | true => exact add_comm _ _

private lemma ownBound (p : Fin n → EuclideanSpace ℝ (Fin d))
    {k : Fin n → Bool} {q : Fin n → Fin n}
    (hv : (F v).live = true) (hq : q v = v ∨ q v = (F v).front (k v)) :
    price p F k q v ≤ dist (p v) (p ((F v).front (k v))) + major p v (F v) := by
  rw [price, if_pos hv]
  apply add_le_add_right
  rw [← twoRadii p v (F v) (k v)]
  rcases hq with he | he
  · rw [he]
    exact le_add_of_nonneg_left dist_nonneg
  · rw [he, dist_comm (p v) (p ((F v).front (k v)))]
    exact dist_triangle _ _ _

private lemma splitOwn (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) :
    splitQ r t F k v = v ∨ splitQ r t F k v = (F v).front k := by
  unfold splitQ
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma splitDirect (p : Fin n → EuclideanSpace ℝ (Fin d)) (k : Bool)
    (hv : (F v).live = true) (hf : CanSplit r t F k v) :
    price p F (fun _ => k) (splitQ r t F k) v = major p v (F v) := by
  rw [price, if_pos hv, splitQ, if_pos hf]
  exact twoRadii p v (F v) k

set_option maxHeartbeats 1200000 in
private lemma threePrices (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) (v : Fin n)
    (hs : dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi)) :
    price p F (fun _ => false) (plainQ F) v +
      price p F (fun _ => false) (splitQ r t F false) v +
      price p F (fun _ => true) (splitQ r t F true) v ≤
        4 * major p v (F v) + lowMass p t F v / 2 := by
  cases hv : (F v).live with
  | false =>
    simp [price, hv, lowMass, majorIdle (h v) p hv]
  | true =>
    have hp : price p F (fun _ => false) (plainQ F) v ≤
        dist (p v) (p (F v).lo) + major p v (F v) :=
      ownBound p (k := fun _ => false) (q := plainQ F) hv (Or.inr rfl)
    have h0 : price p F (fun _ => false) (splitQ r t F false) v ≤
        dist (p v) (p (F v).lo) + major p v (F v) :=
      ownBound p (k := fun _ => false) (q := splitQ r t F false) hv (splitOwn r t F false v)
    have h1 : price p F (fun _ => true) (splitQ r t F true) v ≤
        dist (p v) (p (F v).hi) + major p v (F v) :=
      ownBound p (k := fun _ => true) (q := splitQ r t F true) hv (splitOwn r t F true v)
    have eq : major p v (F v) = dist (p v) (p (F v).lo) + dist (p v) (p (F v).hi) := rfl
    by_cases hl : LowChild t F v
    · rw [lowMass, if_pos hl]
      linarith only [hs, hp, h0, h1, eq]
    rw [lowMass, if_neg hl]
    rcases oneSplit h hl with hf | hf
    · linarith only [hp, h1, eq, splitDirect p false hv hf]
    · linarith only [hp, h0, eq, hs, splitDirect p true hv hf]

private lemma splitTotal (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v)) (hs : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (Z : ℝ) (bad : ∀ C : ℝ, HasTree p r C → Z < C) :
    3 * Z < 4 * (∑ v, major p v (F v)) + (∑ v, lowMass p t F v) / 2 +
      6 * ∑ v, minor p v (F v) := by
  have hp := bad _ (branchTree p ht h (plainSafe h))
  have h0 := bad _ (branchTree p ht h (splitSafe h false))
  have h1 := bad _ (branchTree p ht h (splitSafe h true))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun v _ => threePrices p h v (hs v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hh
  linarith only [hp, h0, h1, hh]

end Split

/- A matching on active centers. A fixed point is unmatched. The extra
unit in the maximized quantity rules out two adjacent unmatched centers
even when both pairs of radii have total length zero. -/

section Matching

variable {n d : ℕ} {r x y : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private def Eligible (t : Fin n → Fin n) (F : Fin n → Plan n) (x y : Fin n) : Prop :=
  x ≠ y ∧ (F x).live = true ∧ (F y).live = true ∧ Near t F x y

private lemma Eligible.flip (h : Eligible t F x y) : Eligible t F y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.flip⟩

private structure Pairing (t : Fin n → Fin n) (F : Fin n → Plan n)
    (m : Fin n → Fin n) : Prop where
  inv : Function.Involutive m
  edge : ∀ x, m x ≠ x → Eligible t F x (m x)

private def trade (m : Fin n → Fin n) (x y w : Fin n) :=
  if w = x then y else if w = y then x else if w = m y then w else m w

private lemma tradePair (hm : Pairing t F m) (hx : m x = x) (he : Eligible t F x y) :
    Pairing t F (trade m x y) := by
  have hne := he.1
  have gx : trade m x y x = y := by simp [trade]
  have gy : trade m x y y = x := by simp [trade, hne.symm]
  constructor
  · intro w
    by_cases hwx : w = x
    · rw [hwx, gx, gy]
    by_cases hwy : w = y
    · rw [hwy, gy, gx]
    by_cases hwz : w = m y
    · have hh : trade m x y w = w := by simp only [trade, if_neg hwx, if_neg hwy, if_pos hwz]
      rw [hh, hh]
    have e1 : m w ≠ x := fun H => hwx (hm.inv.injective (H.trans hx.symm))
    have e2 : m w ≠ y := fun H => hwz ((hm.inv w).symm.trans (congrArg m H))
    have e3 : m w ≠ m y := fun H => hwy (hm.inv.injective H)
    have hh : trade m x y w = m w := by simp [trade, hwx, hwy, hwz]
    rw [hh]
    simp only [trade, if_neg e1, if_neg e2, if_neg e3, hm.inv w]
  · intro w hne'
    by_cases hwx : w = x
    · rw [hwx, gx]
      exact he
    by_cases hwy : w = y
    · rw [hwy, gy]
      exact he.flip
    by_cases hwz : w = m y
    · exact False.elim (hne' (by simp only [trade, if_neg hwx, if_neg hwy, if_pos hwz]))
    have hh : trade m x y w = m w := by simp [trade, hwx, hwy, hwz]
    rw [hh] at hne' ⊢
    exact hm.edge w hne'

private noncomputable def reward (B : Fin n → ℝ) (m : Fin n → Fin n) (x : Fin n) :=
  if m x = x then 0 else B x + 1

private noncomputable def earned (B : Fin n → ℝ) (m : Fin n → Fin n) (x : Fin n) :=
  if m x = x then 0 else B x

private lemma earnedNonneg {B : Fin n → ℝ} (hB : ∀ v, 0 ≤ B v)
    (m : Fin n → Fin n) (v : Fin n) : 0 ≤ earned B m v := by
  unfold earned
  split
  · exact le_rfl
  · exact hB v

set_option maxHeartbeats 900000 in
private lemma tradeValue (hm : Function.Involutive m) (hx : m x = x) (hne : x ≠ y)
    (B : Fin n → ℝ) :
    (∑ w, reward B (trade m x y) w) = (∑ w, reward B m w) + (B x + 1) +
      (if m y = y then B y + 1 else -(B (m y) + 1)) := by
  let A := if m y = y then B y + 1 else -(B (m y) + 1)
  have hz : m y ≠ x := fun e => hne.symm (hm.injective (e.trans hx.symm))
  have step : ∀ w, reward B (trade m x y) w =
      reward B m w + (if w = x then B x + 1 else 0) + (if w = m y then A else 0) := by
    intro w
    by_cases hwx : w = x
    · subst w
      simp [reward, trade, hx, hne.symm, hz.symm]
    by_cases hwy : w = y
    · subst w
      by_cases e : m y = y
      · simp [reward, trade, hne, hne.symm, e, A]
      · simp [reward, trade, hne, hne.symm, e, Ne.symm e]
    by_cases hwz : w = m y
    · subst w
      simp [reward, trade, hz, hwy, Ne.symm hwy, hm y, A]
    simp [reward, trade, hwx, hwy, hwz]
  calc
    _ = ∑ w, (reward B m w + (if w = x then B x + 1 else 0) +
        (if w = m y then A else 0)) := Finset.sum_congr rfl (fun w _ => step w)
    _ = _ := by simp [Finset.sum_add_distrib, A]

private lemma bestPair (t : Fin n → Fin n) (F : Fin n → Plan n)
    (B : Fin n → ℝ) (hB : ∀ v, 0 ≤ B v) :
    ∃ m : Fin n → Fin n, Pairing t F m ∧
      ∀ x y, m x = x → Eligible t F x y → m y ≠ y ∧ B x ≤ B (m y) := by
  classical
  let candidates : Finset (Fin n → Fin n) := Finset.univ.filter (Pairing t F)
  have idle : Pairing t F id := ⟨fun _ => rfl, fun _ h => False.elim (h rfl)⟩
  have hn : candidates.Nonempty :=
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idle⟩⟩
  obtain ⟨m, hm, best⟩ := candidates.exists_max_image (fun f => ∑ v, reward B f v) hn
  have hp : Pairing t F m := (Finset.mem_filter.mp hm).2
  refine ⟨m, hp, ?_⟩
  intro x y hx he
  have hmem : trade m x y ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, tradePair hp hx he⟩
  have hh : (∑ v, reward B (trade m x y) v) ≤ ∑ v, reward B m v := best _ hmem
  rw [tradeValue hp.inv hx he.1] at hh
  by_cases hy : m y = y
  · rw [if_pos hy] at hh
    linarith only [hh, hB x, hB y]
  rw [if_neg hy] at hh
  exact ⟨hy, by linarith only [hh]⟩

set_option maxHeartbeats 1800000 in
private lemma captureHalf (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) :
    ∃ m : Fin n → Fin n, Pairing t F m ∧
      (∑ v, lowMass p t F v) ≤ 2 * ∑ v, earned (fun x => major p x (F x)) m v := by
  let B := fun v => major p v (F v)
  have hB : ∀ v, 0 ≤ B v := fun v => majorNonneg p v (F v)
  obtain ⟨m, hm, win⟩ := bestPair t F B hB
  let U := Finset.univ.filter fun v => LowChild t F v ∧ (F v).live = true ∧ m v = v
  have info : ∀ v ∈ U, m (t v) ≠ t v ∧ B v ≤ B (m (t v)) := by
    intro v hv
    obtain ⟨hl, ha, hf⟩ := (Finset.mem_filter.mp hv).2
    exact win v (t v) hf ⟨(lowInfo h hl).2, ha, hl.1, Or.inl ⟨rfl, hl⟩⟩
  let f := fun x => m (t x)
  have hinj : Set.InjOn f (↑U : Set (Fin n)) := by
    intro x hx y hy he
    have eq : t x = t y := hm.inv.injective he
    obtain ⟨hl, ha, hf⟩ := (Finset.mem_filter.mp (show x ∈ U from hx)).2
    obtain ⟨hl', ha', hf'⟩ := (Finset.mem_filter.mp (show y ∈ U from hy)).2
    by_contra hne
    have hadj : Eligible t F x y := ⟨hne, ha, ha', Or.inr (Or.inr ⟨eq, hl, hl'⟩)⟩
    exact (win x y hf hadj).1 hf'
  have bound : (∑ x ∈ U, B x) ≤ ∑ v, earned B m v := by
    calc
      _ ≤ ∑ v ∈ U, earned B m (f v) := by
        refine Finset.sum_le_sum ?_
        intro v hv
        obtain ⟨hne, hh⟩ := info v hv
        have hnf : m (f v) ≠ f v := by
          change m (m (t v)) ≠ m (t v)
          rw [hm.inv (t v)]
          exact hne.symm
        rw [earned, if_neg hnf]
        exact hh
      _ = ∑ v ∈ U.image f, earned B m v := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => earnedNonneg hB m v)
  have hpart : (∑ v, lowMass p t F v) ≤
      ∑ v, ((if v ∈ U then B v else 0) + earned B m v) := by
    refine Finset.sum_le_sum ?_
    intro v _
    have hs : 0 ≤ (if v ∈ U then B v else (0 : ℝ)) := by
      split
      · exact hB v
      · exact le_rfl
    have he := earnedNonneg hB m v
    by_cases hl : LowChild t F v
    · rw [lowMass, if_pos hl]
      cases ha : (F v).live with
      | false =>
        rw [majorIdle (h v) p ha]
        exact add_nonneg hs he
      | true =>
        by_cases hf : m v = v
        · have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, ha, hf⟩
          rw [if_pos hv]
          exact le_add_of_nonneg_right he
        · rw [earned, if_neg hf]
          exact le_add_of_nonneg_left hs
    · rw [lowMass, if_neg hl]
      exact add_nonneg hs he
  have he : Finset.univ.filter (fun v => v ∈ U) = U := by ext; simp
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, he] at hpart
  refine ⟨m, hm, ?_⟩
  change (∑ v, lowMass p t F v) ≤ 2 * ∑ v, earned B m v
  linarith only [hpart, bound]

end Matching

/- For a matched pair, use the ordinary paths, or connect the far end
of the second path to either tip of the first star. Translate the two
centers together to bound the sum of the three variable edges. -/

section PairGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1200000 in
private lemma perimeterSquare (a b z : E) :
    (dist a b + dist a z + dist b z) ^ 2 ≤ 9 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖z‖ ^ 2) := by
  linear_combination 3 * spread4 a b z 0 1 1 1 0 +
    sq_nonneg (dist a b - dist a z) + sq_nonneg (dist a b - dist b z) +
    sq_nonneg (dist a z - dist b z)

private lemma shiftDistance (a b p q : E) :
    dist a b ≤ dist (a - p) (b - q) + dist p q := by
  have e : a - b = (a - p - (b - q)) + (p - q) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e]
  exact norm_add_le _ _

private lemma throughCenter (p a b : E) :
    dist a b ≤ dist p a + dist p b := by
  rw [dist_comm p a]
  exact dist_triangle a p b

set_option maxHeartbeats 800000 in
private lemma pairSquares (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) (hxy : c + d ≤ a + b)
    (hd : b - a ≤ (a + b) / 4) :
    a ^ 2 + b ^ 2 + d ^ 2 ≤ (9 * (a + b) / 10 + (d - c) / 2) ^ 2 := by
  have h1 := radiusSquare (sub_nonneg.mpr hab) hd
  have h2 := radiusSquare (add_nonneg hc (hc.trans hcd)) hxy
  have h3 : 0 ≤ 9 * (a + b) / 10 - (c + d) / 2 := by linarith only [ha, hab, hxy]
  have h4 := mul_nonneg h3 (sub_nonneg.mpr hcd)
  linear_combination (1/2) * h1 + (1/4) * h2 + h4 + (23/800) * sq_nonneg (a + b)

set_option maxHeartbeats 1200000 in
private lemma crossBound (p q a b z : E) (R : ℝ) (hr : 0 ≤ R)
    (hs : dist p a ^ 2 + dist p b ^ 2 + dist q z ^ 2 ≤ R ^ 2) :
    dist a b + dist z a + dist z b ≤ 3 * R + 2 * dist p q := by
  have ha : ‖a - p‖ = dist p a := by rw [dist_comm p a, dist_eq_norm]
  have hb : ‖b - p‖ = dist p b := by rw [dist_comm p b, dist_eq_norm]
  have hz : ‖z - q‖ = dist q z := by rw [dist_comm q z, dist_eq_norm]
  have hp := perimeterSquare (a - p) (b - p) (z - q)
  rw [ha, hb, hz] at hp
  have hh : dist (a - p) (b - p) + dist (a - p) (z - q) + dist (b - p) (z - q) ≤
      3 * R := by
    have h0 : 0 ≤ dist (a - p) (b - p) + dist (a - p) (z - q) + dist (b - p) (z - q) :=
      add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
    have hR : 0 ≤ 3 * R := by positivity
    apply (sq_le_sq₀ h0 hR).mp
    linear_combination hp + 9 * hs
  have h := shiftDistance a b p p
  rw [dist_self, add_zero] at h
  rw [dist_comm z a, dist_comm z b]
  linarith only [hh, h, shiftDistance a z p q, shiftDistance b z p q]

set_option maxHeartbeats 1800000 in
private lemma threeWays (p q a b c d : E) (Z : ℝ)
    (hab : dist p a ≤ dist p b) (hcd : dist q c ≤ dist q d)
    (hxy : dist q c + dist q d ≤ dist p a + dist p b)
    (he : Z = 29 / 20 * (dist p a + dist p b + (dist q c + dist q d)) + dist p q) :
    dist p a + dist a b + (dist q c + dist c d) ≤ Z ∨
    dist p a + dist d b + (dist q c + dist c d) ≤ Z ∨
    dist p b + dist d a + (dist q c + dist c d) ≤ Z := by
  have ha : 0 ≤ dist p a := dist_nonneg
  have hc : 0 ≤ dist q c := dist_nonneg
  have ht : 0 ≤ dist p q := dist_nonneg
  have hy := throughCenter q c d
  by_cases hdx : dist p b - dist p a ≤ (dist p a + dist p b) / 4
  · have hs := pairSquares _ _ _ _ ha hc hab hcd hxy hdx
    have hr : 0 ≤ 9 * (dist p a + dist p b) / 10 + (dist q d - dist q c) / 2 :=
      by linarith only [ha, hab, hcd]
    have hp := crossBound p q a b d _ hr hs
    by_contra! hn
    linarith only [hn.1, hn.2.1, hn.2.2, he, hp, hab, hxy, ht, hy]
  · left
    linarith only [throughCenter p a b, hy, ha, ht, hab, hcd, hxy, hdx, he]

end PairGeometry

section Decisions

variable {n d : ℕ} {r v w : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private inductive Action where
  | keep
  | joinHi
  | joinLo

private def Action.turn : Action → Bool
  | .joinLo => true
  | _ => false

private def Action.attach (i : Action) (a b : Plan n) : Fin n :=
  match i with
  | .keep => a.lo
  | _ => b.hi

private noncomputable def bid (p : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Fin n → Plan n) (v w : Fin n) (i : Action) : ℝ :=
  dist (p v) (p ((F v).front i.turn)) +
    dist (p (i.attach (F v) (F w))) (p ((F v).back i.turn))

private def Deal (p : Fin n → EuclideanSpace ℝ (Fin d)) (F : Fin n → Plan n)
    (v w : Fin n) (i j : Action) : Prop :=
  (i = .keep ∨ j = .keep) ∧ bid p F v w i + bid p F w v j ≤
    29 / 20 * (major p v (F v) + major p w (F w)) + dist (p v) (p w)

private lemma Deal.flip {p : Fin n → EuclideanSpace ℝ (Fin d)} {i j : Action}
    (h : Deal p F v w i j) : Deal p F w v j i := by
  refine ⟨h.1.symm, ?_⟩
  rw [dist_comm (p w) (p v), add_comm (major p w (F w)), add_comm (bid p F w v j)]
  exact h.2

private lemma largeFirst (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hvw : major p w (F w) ≤ major p v (F v)) :
    ∃ i j : Action, Deal p F v w i j := by
  have h := threeWays (p v) (p w) (p (F v).lo) (p (F v).hi)
    (p (F w).lo) (p (F w).hi) _ (ord v) (ord w) hvw rfl
  rcases h with h | h | h
  · exact ⟨.keep, .keep, Or.inl rfl, h⟩
  · exact ⟨.joinHi, .keep, Or.inr rfl, h⟩
  · exact ⟨.joinLo, .keep, Or.inr rfl, h⟩

private lemma localDeal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi)) (v w : Fin n) :
    ∃ i j : Action, Deal p F v w i j := by
  rcases le_total (major p w (F w)) (major p v (F v)) with hh | hh
  · exact largeFirst p ord hh
  · obtain ⟨i, j, hij⟩ := largeFirst p ord hh
    exact ⟨j, i, hij.flip⟩

private lemma decisions (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hm : Function.Involutive m) :
    ∃ a : Fin n → Action, (∀ v, m v = v → a v = .keep) ∧
      ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v)) := by
  choose i j hh using fun v => localDeal p ord v (m v)
  let a := fun v => if v < m v then i v else if m v < v then j (m v) else Action.keep
  refine ⟨a, ?_, ?_⟩
  · intro v hv
    simp [a, hv]
  intro v hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : a v = j (m v) := by simp [a, hlt, not_lt.mpr hlt.le]
    have h2 : a (m v) = i (m v) := by simp [a, hm v, hlt]
    have h0 := (hh (m v)).flip
    rw [hm v] at h0
    rw [h1, h2]
    exact h0
  · have h1 : a v = i v := by simp [a, hlt]
    have h2 : a (m v) = j v := by simp [a, hm v, hlt, not_lt.mpr hlt.le]
    rw [h1, h2]
    exact hh v

private def pairK (a : Fin n → Action) (v : Fin n) := (a v).turn

private def pairQ (F : Fin n → Plan n) (m : Fin n → Fin n) (a : Fin n → Action) (v : Fin n) :=
  (a v).attach (F v) (F (m v))

private lemma hooks {a : Fin n → Action} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hm : Pairing t F m) (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) (v : Fin n) :
    pairQ F m a v = (F v).front (pairK a v) ∨
    ((F (m v)).live = true ∧ Near t F v (m v) ∧
      pairQ F m a (m v) = (F (m v)).front (pairK a (m v)) ∧
      pairQ F m a v = (F (m v)).back (pairK a (m v))) := by
  by_cases he : a v = .keep
  · left
    simp [pairQ, pairK, he, Action.attach, Action.turn, Plan.front]
  have hn : m v ≠ v := fun h => he (hf v h)
  have ho := (hd v hn).1.resolve_left he
  obtain ⟨_, _, ha, hnear⟩ := hm.edge v hn
  right
  refine ⟨ha, hnear, ?_, ?_⟩
  · simp [pairQ, pairK, ho, Action.attach, Action.turn, Plan.front]
  · unfold pairQ pairK
    rw [ho]
    cases hv : a v with
    | keep => exact False.elim (he hv)
    | joinHi => rfl
    | joinLo => rfl

set_option maxHeartbeats 1000000 in
private lemma pairSafe {a : Fin n → Action} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ∀ v, Good r t v (F v)) (hm : Pairing t F m)
    (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) :
    Safe t F (pairK a) (pairQ F m a) := by
  have tag := hooks hm hf hd
  constructor
  · intro v hv
    rcases tag v with he | ⟨ha, _, _, he⟩
    · rw [he]
      exact frontNotLow h _ hv
    · rw [he]
      exact backNotLow h _ ha
  · intro v w hv hw he
    rcases tag v with ev | ⟨mv, _, _, ev⟩
    · rcases tag w with ew | ⟨mw, _, _, ew⟩
      · have eq := congrArg t (ev.symm.trans (he.trans ew))
        rw [((h v).frontKid (pairK a v) hv).2, ((h w).frontKid (pairK a w) hw).2] at eq
        exact eq
      · have eq := ev.symm.trans (he.trans ew)
        have hp := congrArg t eq
        rw [((h v).frontKid (pairK a v) hv).2, ((h (m w)).backKid (pairK a (m w)) mw).2] at hp
        rw [hp] at eq
        exact False.elim ((h (m w)).separate _ mw eq)
    · rcases tag w with ew | ⟨mw, _, _, ew⟩
      · have eq := ew.symm.trans (he.symm.trans ev)
        have hp := congrArg t eq
        rw [((h w).frontKid (pairK a w) hw).2, ((h (m v)).backKid (pairK a (m v)) mv).2] at hp
        rw [hp] at eq
        exact False.elim ((h (m v)).separate _ mv eq)
      · have eq := congrArg t (ev.symm.trans (he.trans ew))
        rw [((h (m v)).backKid (pairK a (m v)) mv).2,
          ((h (m w)).backKid (pairK a (m w)) mw).2] at eq
        exact hm.inv.injective eq
  · intro v _
    rcases tag v with hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨m v, hv⟩)

end Decisions

section Accounting

variable {n d : ℕ} {r v w : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private noncomputable def toll (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  if LowChild t F v then dist (p (t v)) (p v) else 0

private lemma tollNonneg (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : 0 ≤ toll p t F v := by
  unfold toll
  split
  · exact dist_nonneg
  · exact le_rfl

private lemma nearToll (p : Fin n → EuclideanSpace ℝ (Fin d)) (h : Near t F v w) :
    dist (p v) (p w) ≤ toll p t F v + toll p t F w := by
  rcases h with ⟨he, hv⟩ | ⟨he, hw⟩ | ⟨he, hv, hw⟩
  · have hc : dist (p v) (p w) = toll p t F v := by rw [toll, if_pos hv, he, dist_comm]
    rw [hc]
    exact le_add_of_nonneg_right (tollNonneg _ _ _ _)
  · have hc : dist (p v) (p w) = toll p t F w := by rw [toll, if_pos hw, he]
    rw [hc]
    exact le_add_of_nonneg_left (tollNonneg _ _ _ _)
  · simp only [toll, if_pos hv, if_pos hw, he]
    exact throughCenter _ _ _

private lemma tollTotal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) :
    (∑ v, toll p t F v) ≤ ∑ v, minor p v (F v) := by
  rw [← Finset.sum_fiberwise Finset.univ t (toll p t F)]
  refine Finset.sum_le_sum ?_
  intro v _
  have sub : (F v).side.toFinset ⊆ Finset.univ.filter (fun x => t x = v) := by
    intro x hx
    have hs := List.mem_toFinset.mp hx
    have ht := ((h v).kid.mp (Plan.stemIn false (Plan.sideIn hs false))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have eq : (∑ x ∈ (F v).side.toFinset, toll p t F x) =
      ∑ x ∈ Finset.univ.filter (fun x => t x = v), toll p t F x := by
    refine Finset.sum_subset sub ?_
    intro x hx hn
    have he := (Finset.mem_filter.mp hx).2
    have hne : ¬ LowChild t F x := by
      intro hl
      have hm := hl.2
      rw [he] at hm
      exact hn (List.mem_toFinset.mpr hm)
    rw [toll, if_neg hne]
  rw [← eq, minor, radialSum p v _ (h v).sideClean]
  refine Finset.sum_le_sum ?_
  intro x hx
  have he := (Finset.mem_filter.mp (sub hx)).2
  unfold toll
  split
  · exact le_of_eq (congrArg (fun y => dist (p y) (p x)) he)
  · exact dist_nonneg

private noncomputable def allowance (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t m : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  3 / 2 * major p v (F v) - earned (fun x => major p x (F x)) m v / 20 + toll p t F v

set_option maxHeartbeats 1300000 in
private lemma pricePair (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hm : Pairing t F m) (a : Fin n → Action) (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) (v : Fin n) :
    price p F (pairK a) (pairQ F m a) v + price p F (pairK a) (pairQ F m a) (m v) ≤
    allowance p t m F v + allowance p t m F (m v) := by
  by_cases hv : m v = v
  · rw [hv]
    suffices hs : price p F (pairK a) (pairQ F m a) v ≤ allowance p t m F v from add_le_add hs hs
    rw [allowance, earned, if_pos hv]
    cases ha : (F v).live with
    | false =>
      have hn : ¬ (F v).live = true := by simp [ha]
      rw [price, if_neg hn]
      linarith only [majorNonneg p v (F v), tollNonneg p t F v]
    | true =>
      have he : pairQ F m a v = (F v).front (pairK a v) := by
        simp [pairQ, pairK, hf v hv, Action.attach, Action.turn, Plan.front]
      have hb := ownBound p (k := pairK a) (q := pairQ F m a) ha (Or.inr he)
      have hlo : (F v).front (pairK a v) = (F v).lo := by
        simp [pairK, hf v hv, Plan.front, Action.turn]
      rw [hlo] at hb
      have hoe : major p v (F v) = dist (p v) (p (F v).lo) + dist (p v) (p (F v).hi) := rfl
      linarith only [hb, hoe, ord v, tollNonneg p t F v]
  obtain ⟨_, lv, lw, hn⟩ := hm.edge v hv
  have hw : m (m v) ≠ m v := by rw [hm.inv v]; exact Ne.symm hv
  have he : ∀ x, (F x).live = true →
      price p F (pairK a) (pairQ F m a) x = bid p F x (m x) (a x) := by
    intro x hx
    simp only [price, if_pos hx, bid, pairK, pairQ]
  have hb := he (m v) lw
  rw [hm.inv v] at hb
  rw [he v lv, hb]
  simp only [allowance, earned, if_neg hv, if_neg hw]
  linarith only [(hd v hv).2, nearToll p hn]

private lemma sumMate (hm : Function.Involutive m) (f : Fin n → ℝ) :
    (∑ v, f (m v)) = ∑ v, f v := by
  refine Finset.sum_bij (fun v _ => m v) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ e => hm.injective e
  · exact fun v _ => ⟨m v, Finset.mem_univ _, hm v⟩

set_option maxHeartbeats 1600000 in
private lemma pairedTotal (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (Z : ℝ) (bad : ∀ C : ℝ, HasTree p r C → Z < C) :
    Z < 3 / 2 * (∑ v, major p v (F v)) - (∑ v, lowMass p t F v) / 40 +
      3 * ∑ v, minor p v (F v) := by
  obtain ⟨m, hm, hcap⟩ := captureHalf p h
  obtain ⟨a, hf, hd⟩ := decisions p ord hm.inv
  have hh := bad _ (branchTree p ht h (pairSafe h hm hf hd))
  have hc := Finset.sum_le_sum (s := Finset.univ) fun v _ => pricePair p ord hm a hf hd v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sumMate hm.inv (price p F (pairK a) (pairQ F m a)), sumMate hm.inv (allowance p t m F)] at hc
  simp only [allowance, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at hc
  linarith only [hh, hc, hcap, tollTotal p h]

/- The path construction saves on the minor edges. The other four
constructions save on the major edges. Use the paired one twice. -/

set_option maxHeartbeats 2500000 in
private lemma transformTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t) :
    HasTree p r (1499999 / 1000000 * treeLength p r t) := by
  choose F h ord ho using fun v => starData p ht v
  let Z : ℝ := 1499999 / 1000000 * treeLength p r t
  change HasTree p r Z
  by_contra hn
  have bad : ∀ C : ℝ, HasTree p r C → Z < C := by
    intro C hh
    obtain ⟨u, hu, hd, hc⟩ := hh
    exact lt_of_not_ge (fun he => hn ⟨u, hu, hd, hc.trans he⟩)
  have h1 := bad _ (pathTree p ht F ho)
  have h2 := splitTotal p ht h ord Z bad
  have h3 := pairedTotal p ht h ord Z bad
  have hnB : 0 ≤ ∑ v, major p v (F v) :=
    Finset.sum_nonneg (fun v _ => majorNonneg p v (F v))
  have hnG : 0 ≤ ∑ v, minor p v (F v) :=
    Finset.sum_nonneg (fun v _ => minorNonneg p v (F v))
  have hH : (∑ v, lowMass p t F v) ≤ ∑ v, major p v (F v) := by
    refine Finset.sum_le_sum ?_
    intro v _
    unfold lowMass
    split
    · exact le_rfl
    · exact majorNonneg p v (F v)
  have hz : Z = 1499999 / 1000000 *
      ((∑ v, major p v (F v)) + ∑ v, minor p v (F v)) := by
    unfold Z
    rw [treeValue p r t F h]
  have combined : 45505 * Z < 1365149 / 20 *
      ((∑ v, major p v (F v)) + ∑ v, minor p v (F v)) := by
    linear_combination 45500 * h1 + h2 + 2 * h3 + (9/20) * hH
  linarith only [combined, hnB, hnG, hz]

end Accounting

end OMA.S_e_deg3_emst_ratio

open OMA.S_e_deg3_emst_ratio

theorem OMA.solution : type_of% @OMA.S_e_deg3_emst_ratio.main := by
  classical
  intro d n p r
  let trees : Finset (Fin n → Fin n) := Finset.univ.filter (RootedTree r)
  have star : RootedTree r (fun _ => r) := ⟨rfl, fun _ => ⟨1, rfl⟩⟩
  have nonempty : trees.Nonempty :=
    ⟨fun _ => r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, star⟩⟩
  obtain ⟨t, ht, hmin⟩ := trees.exists_min_image (treeLength p r) nonempty
  have ht' : RootedTree r t := (Finset.mem_filter.mp ht).2
  obtain ⟨u, hu, hd, hc⟩ := transformTree p ht'
  refine ⟨u, hu, hd, ?_⟩
  intro v hv
  have hm : v ∈ trees := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  exact hc.trans (mul_le_mul_of_nonneg_left (hmin v hm) (by norm_num))

