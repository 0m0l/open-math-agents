import OMAStatements.S_mo_368201

/-!
# A four-point counterexample for products of distance functions

Source: https://mathoverflow.net/questions/368201/do-products-of-distance-functions-separate-points.
Use the four vertices of the closed sup-metric diamond. The first two measurements
in each block are an off-diagonal point and its transpose. Fresh diagonal points
then equalize the running products at all four vertices. At every intermediate
prefix their east-plus-west and north-plus-south sums are equal.
-/

noncomputable section

namespace MO368201

abbrev Diamond := {p : ℝ × ℝ // |p.1| + |p.2| ≤ 1/2}

def east : Diamond := ⟨(1/2,0), by norm_num⟩
def west : Diamond := ⟨(-1/2,0), by norm_num⟩
def north : Diamond := ⟨(0,1/2), by norm_num⟩
def south : Diamond := ⟨(0,-1/2), by norm_num⟩

def swap (p : Diamond) : Diamond := ⟨(p.val.2, p.val.1), by simpa [add_comm] using p.property⟩

def diag (w : ℝ) (hw : |w| < 1/4) : Diamond := ⟨(w,w), by change |w|+|w| ≤ 1/2; linarith⟩

theorem point_bounds (p : Diamond) :
    -(1/2:ℝ) ≤ p.val.1 ∧ p.val.1 ≤ 1/2 ∧ -(1/2:ℝ) ≤ p.val.2 ∧ p.val.2 ≤ 1/2 := by
  have h := p.property
  have h1 := abs_nonneg p.val.1
  have h2 := abs_nonneg p.val.2
  have key (z : ℝ) : -(abs z) ≤ z ∧ z ≤ abs z := ⟨neg_abs_le z, le_abs_self z⟩
  obtain ⟨k1,k2⟩ := key p.val.1
  obtain ⟨k3,k4⟩ := key p.val.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem east_dist (p : Diamond) : dist east p = 1/2 - p.val.1 := by
  change max |1/2-p.val.1| |0-p.val.2| = _
  have h := p.property
  have hp := (point_bounds p).2.1
  rw [abs_of_nonneg (by linarith : 0 ≤ 1/2-p.val.1), zero_sub, abs_neg, max_eq_left]
  linarith [le_abs_self p.val.1]

theorem west_dist (p : Diamond) : dist west p = 1/2 + p.val.1 := by
  change max |-1/2-p.val.1| |0-p.val.2| = _
  have h := p.property
  have hp := (point_bounds p).1
  rw [abs_of_nonpos (by linarith : -1/2-p.val.1 ≤ 0), zero_sub, abs_neg, max_eq_left]
  · ring
  · linarith [neg_abs_le p.val.1]

theorem north_dist (p : Diamond) : dist north p = 1/2 - p.val.2 := by
  change max |0-p.val.1| |1/2-p.val.2| = _
  have h := p.property
  have hp := (point_bounds p).2.2.2
  rw [zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1/2-p.val.2), max_eq_right]
  linarith [le_abs_self p.val.2]

theorem south_dist (p : Diamond) : dist south p = 1/2 + p.val.2 := by
  change max |0-p.val.1| |-1/2-p.val.2| = _
  have h := p.property
  have hp := (point_bounds p).2.2.1
  rw [zero_sub, abs_neg, abs_of_nonpos (by linarith : -1/2-p.val.2 ≤ 0), max_eq_right]
  · ring
  · linarith [neg_abs_le p.val.2]

theorem diamond_diam : Metric.diam (Set.univ : Set Diamond) = 1 := by
  have hd (p q : Diamond) : dist p q ≤ 1 := by
    change max |p.val.1-q.val.1| |p.val.2-q.val.2| ≤ 1
    obtain ⟨h1,h2,h3,h4⟩ := point_bounds p
    obtain ⟨h5,h6,h7,h8⟩ := point_bounds q
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (by norm_num) (fun x _ y _ => hd x y)
  · have h := Metric.dist_le_diam_of_mem (s := Set.univ)
          (Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => hd x y⟩)
          (Set.mem_univ east) (Set.mem_univ west)
    rw [east_dist] at h
    norm_num [west] at h ⊢
    exact h

end MO368201

namespace MO368201

private theorem convex_diamond : Convex ℝ {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1/2} := by
  intro x hx y hy a b ha hb hab
  change |a*x.1+b*y.1|+|a*x.2+b*y.2| ≤ 1/2
  change |x.1|+|x.2| ≤ 1/2 at hx
  change |y.1|+|y.2| ≤ 1/2 at hy
  calc
    _ ≤ (|a*x.1|+|b*y.1|)+(|a*x.2|+|b*y.2|) :=
      add_le_add (abs_add_le ..) (abs_add_le ..)
    _ = a*(|x.1|+|x.2|)+b*(|y.1|+|y.2|) := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      ring
    _ ≤ a*(1/2)+b*(1/2) := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1/2 := by linarith

theorem diamond_no_isolated (x : Diamond) : ¬ IsOpen ({x} : Set Diamond) := by
  letI : PreconnectedSpace Diamond := isPreconnected_iff_preconnectedSpace.mp convex_diamond.isPreconnected
  intro ho
  have heq : ({x} : Set Diamond) = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_singleton, ho⟩).resolve_left (Set.singleton_nonempty x).ne_empty
  have he : east ∈ ({x} : Set Diamond) := by rw [heq]; exact Set.mem_univ _
  have hw : west ∈ ({x} : Set Diamond) := by rw [heq]; exact Set.mem_univ _
  have bad : east = west := (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp hw).symm
  have := congrArg (fun p : Diamond => p.val.1) bad
  norm_num [east, west] at this

end MO368201

namespace MO368201

def FreeAfter (g : ℕ → Diamond) (n : ℕ) (l : List Diamond) : Prop :=
  ∀ k, n ≤ k → g k ∉ l ∧ swap (g k) ∉ l

private lemma not_equal_swap {a b : Diamond} (ha : a.val.1 < a.val.2)
    (hb : b.val.1 < b.val.2) : a ≠ swap b := by
  intro h
  have h1 := congrArg (fun p : Diamond => p.val.1) h
  have h2 := congrArg (fun p : Diamond => p.val.2) h
  change a.val.1 = b.val.2 at h1
  change a.val.2 = b.val.1 at h2
  linarith

private lemma swap_inj : Function.Injective swap := by
  intro a b h
  have : swap (swap a) = swap (swap b) := congrArg swap h
  exact this

theorem block_fresh (g : ℕ → Diamond) (gi : Function.Injective g)
    (go : ∀ k, (g k).val.1 < (g k).val.2)
    (n : ℕ) (l r : List Diamond) (fl : FreeAfter g n l) (nl : l.Nodup) (nr : r.Nodup)
    (dr : ∀ q ∈ r, q.val.1 = q.val.2)
    (fresh : ∀ q ∈ r, q ∉ l) :
    (l ++ g n :: swap (g n) :: r).Nodup ∧ FreeAfter g (n+1) (l ++ g n :: swap (g n) :: r) := by
  have off (k : ℕ) : g k ∉ r ∧ swap (g k) ∉ r := by
    constructor
    · exact fun hk => (go k).ne (dr _ hk)
    · exact fun hk => (go k).ne (dr _ hk).symm
  have dis (k j : ℕ) : g k ≠ swap (g j) := not_equal_swap (go k) (go j)
  have rn : (g n :: swap (g n) :: r).Nodup := by
    simp [List.nodup_cons, dis, (off n).1, (off n).2, nr]
  constructor
  · apply nl.append rn
    intro q hq hq'
    rcases List.mem_cons.mp hq' with he | hq'
    · exact (fl n le_rfl).1 (he ▸ hq)
    rcases List.mem_cons.mp hq' with he | hq'
    · exact (fl n le_rfl).2 (he ▸ hq)
    · exact fresh q hq' hq
  · intro k hk
    have hkn : k ≠ n := by omega
    have ne1 : g k ≠ g n := gi.ne hkn
    have ne2 : swap (g k) ≠ swap (g n) := swap_inj.ne ne1
    have hnot := fl k (by omega)
    simp [List.mem_append, List.mem_cons, hnot.1, hnot.2, dis, Ne.symm (dis n k), ne1, ne2, (off k).1, (off k).2]

end MO368201

namespace DiamondReset

private noncomputable def coord (t : ℝ) : ℝ := (1 - Real.exp t) / (2 * (1 + Real.exp t))

private theorem coord_inj : Function.Injective coord := by
  intro x y h
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  unfold coord at h
  field_simp at h
  apply Real.exp_injective
  nlinarith

private theorem coord_bounds {t : ℝ} (h : |t| < Real.log 3) : |coord t| < 1/4 := by
  have ht := abs_lt.mp h
  have hi : Real.exp t < 3 := by simpa only [Real.exp_log (by norm_num : (0:ℝ) < 3)] using (Real.exp_lt_exp.mpr ht.2)
  have lo : (1:ℝ)/3 < Real.exp t := by
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3), one_div] using (Real.exp_lt_exp.mpr ht.1)
  have hp := Real.exp_pos t
  unfold coord
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

private theorem coord_ratio (t : ℝ) :
    (1/2 - coord t) / (1/2 + coord t) = Real.exp t := by
  have hp := Real.exp_pos t
  have he : 2 * (1 + Real.exp t) ≠ 0 := by positivity
  unfold coord
  field_simp
  <;> ring_nf

private theorem logPairs (F : Set ℝ) (hF : F.Finite) (c : ℝ) (hc : |c| < Real.log 3)
    (n : ℕ) : ∃ ts : List ℝ, ts.Nodup ∧ (∀ t ∈ ts, |t| < Real.log 3 ∧ t ∉ F) ∧
      ts.sum = n * (2*c) := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨ts, hn, hall, hs⟩ := ih
    let S := F ∪ (↑ts.toFinset : Set ℝ)
    have hS : S.Finite := hF.union ts.toFinset.finite_toSet
    let B := ((fun x => x - c) '' S) ∪ ((fun x => c - x) '' S)
    have hB : B.Finite := (hS.image _).union (hS.image _)
    obtain ⟨e, he, heb⟩ := ((Set.Ioo_infinite (sub_pos.mpr hc)).sdiff hB).nonempty
    have hl := abs_lt.mp hc
    have ee : 0 < e ∧ e < Real.log 3 - |c| := he
    have hab := le_abs_self c
    have hba := neg_abs_le c
    have h₁ : c + e ∉ S := fun h => heb (Or.inl ⟨_, h, by ring⟩)
    have h₂ : c - e ∉ S := fun h => heb (Or.inr ⟨_, h, by ring⟩)
    have hm₁ : c + e ∉ ts := fun h => h₁ (Or.inr (List.mem_toFinset.mpr h))
    have hm₂ : c - e ∉ ts := fun h => h₂ (Or.inr (List.mem_toFinset.mpr h))
    refine ⟨(c+e) :: (c-e) :: ts, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, hn, hm₁, hm₂, show c+e ≠ c-e by linarith]
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, fun h => h₁ (Or.inl h)⟩
      · exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, fun h => h₂ (Or.inl h)⟩
      · exact hall t ht
    · simp [hs]
      ring

theorem freshReset (F : Finset ℝ) (R : ℝ) (hR : 0 < R) : ∃ ws : List ℝ, ws.Nodup ∧
    (∀ w ∈ ws, |w| < 1/4 ∧ w ∉ F) ∧ (ws.map (fun w => (1/2-w)/(1/2+w))).prod = R := by
  classical
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (|Real.log R| / Real.log 3 + 1)
  have hpos : (0:ℝ) < n := by
    have := div_nonneg (abs_nonneg (Real.log R)) hL.le
    linarith
  let c := Real.log R / (2*n)
  have hc : |c| < Real.log 3 := by
    have hbound := (div_lt_iff₀ hL).mp (show |Real.log R| / Real.log 3 < n by linarith)
    dsimp [c]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*n)]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos hpos hL]
  obtain ⟨ts, hts, hall, hsum⟩ := logPairs (coord ⁻¹' (↑F : Set ℝ))
    (F.finite_toSet.preimage coord_inj.injOn) c hc n
  refine ⟨ts.map coord, hts.map coord_inj, ?_, ?_⟩
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    exact ⟨coord_bounds (hall t ht).1, (hall t ht).2⟩
  · have he (l : List ℝ) : (l.map Real.exp).prod = Real.exp l.sum := by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, Real.exp_add]
    rw [List.map_map]
    change (ts.map (fun t => (1/2-coord t)/(1/2+coord t))).prod = R
    simp_rw [coord_ratio]
    rw [he, hsum, show (n:ℝ) * (2*c) = Real.log R by dsimp [c]; field_simp, Real.exp_log hR]

end DiamondReset

noncomputable section

namespace MO368201

def dprod (l : List Diamond) (x : Diamond) : ℝ := (l.map (dist x)).prod

def Balanced (l : List Diamond) : Prop :=
  dprod l east + dprod l west = dprod l north + dprod l south

def Uniform (l : List Diamond) : Prop :=
  dprod l east = dprod l west ∧ dprod l west = dprod l north ∧ dprod l north = dprod l south

def requiredRatio (p : Diamond) : ℝ :=
  ((1/2+p.val.1)*(1/2+p.val.2))/((1/2-p.val.1)*(1/2-p.val.2))

def resetPoints : (ws : List ℝ) → (∀ w ∈ ws, |w| < 1/4) → List Diamond
  | [], _ => []
  | w :: ws, h => diag w (h w (by simp)) :: resetPoints ws (fun z hz => h z (by simp [hz]))

lemma resetPoints_fst (ws : List ℝ) (h : ∀ w ∈ ws, |w| < 1/4) :
    (resetPoints ws h).map (fun p => p.val.1) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [resetPoints, diag, ih]

lemma resetPoints_diag (ws : List ℝ) (h : ∀ w ∈ ws, |w| < 1/4) :
    ∀ p ∈ resetPoints ws h, p.val.1 = p.val.2 := by
  induction ws with
  | nil => simp [resetPoints]
  | cons w ws ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact ih _ _ hp

lemma block_ratio_pos (p : Diamond) (hi : |p.val.1| + |p.val.2| < 1/2) :
    0 < requiredRatio p := by
  have hs := abs_lt.mp (show |p.val.1| < 1/2 by linarith [abs_nonneg p.val.2])
  have ht := abs_lt.mp (show |p.val.2| < 1/2 by linarith [abs_nonneg p.val.1])
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma uniform_balanced {l : List Diamond} (h : Uniform l) : Balanced l := by
  obtain ⟨a,b,c⟩ := h
  simp only [Balanced, a,b,c]

lemma dp_append (l q : List Diamond) (x : Diamond) :
    dprod (l ++ q) x = dprod l x * dprod q x := by simp [dprod]

lemma dp_cons (p : Diamond) (q : List Diamond) (x : Diamond) :
    dprod (p :: q) x = dist x p * dprod q x := by simp [dprod]

lemma diagonal_equal (q : List Diamond) (hd : ∀ p ∈ q, p.val.1 = p.val.2) :
    dprod q east = dprod q north ∧ dprod q west = dprod q south := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | cons p q ih =>
    obtain ⟨he,hw⟩ := ih (fun v hv => hd v (by simp [hv]))
    simp only [dp_cons, east_dist, west_dist, north_dist, south_dist, he, hw,
      hd p (by simp), and_self]

lemma reset_product (ws : List ℝ) (h : ∀ w ∈ ws, |w| < 1/4) :
    (ws.map (fun w => (1/2-w)/(1/2+w))).prod * dprod (resetPoints ws h) west =
      dprod (resetPoints ws h) east := by
  induction ws with
  | nil => simp [resetPoints,dprod]
  | cons w ws ih =>
    have hn : (1/2:ℝ) + w ≠ 0 := by
      have := (abs_lt.mp (h w (by simp))).1
      linarith
    simp only [resetPoints, List.map_cons, List.prod_cons, dp_cons, east_dist, west_dist, diag]
    rw [← ih]
    have hf := div_mul_cancel₀ (1/2-w) hn
    linear_combination (ws.map (fun w => (1/2-w)/(1/2+w))).prod *
      dprod (resetPoints ws _) west * hf

theorem block_prefix (l : List Diamond) (hl : Uniform l) (p : Diamond)
    (ws : List ℝ) (h : ∀ w ∈ ws, |w| < 1/4) (k : ℕ) :
    Balanced (l ++ (p :: swap p :: resetPoints ws h).take k) := by
  obtain ⟨le, lw, ln⟩ := hl
  cases k with
  | zero => simpa using uniform_balanced (l := l) ⟨le,lw,ln⟩
  | succ k =>
    cases k with
    | zero =>
      simp [Balanced, dprod, east_dist, west_dist, north_dist, south_dist] at le lw ln ⊢
      rw [le,lw,ln]
      ring
    | succ k =>
      let q := (resetPoints ws h).take k
      have hq : ∀ v ∈ q, v.val.1 = v.val.2 :=
        fun v hv => resetPoints_diag ws h v (List.mem_of_mem_take hv)
      obtain ⟨qe,qw⟩ := diagonal_equal q hq
      change dprod (l ++ p :: swap p :: q) east + dprod (l ++ p :: swap p :: q) west =
        dprod (l ++ p :: swap p :: q) north + dprod (l ++ p :: swap p :: q) south
      simp only [dp_append, dp_cons, east_dist, west_dist, north_dist, south_dist, swap,
        qe,qw,le,lw,ln]
      ring

theorem block_uniform (l : List Diamond) (hl : Uniform l) (p : Diamond)
    (hi : |p.val.1| + |p.val.2| < 1/2) (ws : List ℝ) (h : ∀ w ∈ ws, |w| < 1/4)
    (hr : (ws.map (fun w => (1/2-w)/(1/2+w))).prod = requiredRatio p) :
    Uniform (l ++ p :: swap p :: resetPoints ws h) := by
  obtain ⟨le,lw,ln⟩ := hl
  obtain ⟨qe,qw⟩ := diagonal_equal _ (resetPoints_diag ws h)
  have sc := reset_product ws h
  rw [hr] at sc
  have hs := abs_lt.mp (show |p.val.1| < 1/2 by linarith [abs_nonneg p.val.2])
  have ht := abs_lt.mp (show |p.val.2| < 1/2 by linarith [abs_nonneg p.val.1])
  have den : ((1/2:ℝ)-p.val.1)*((1/2:ℝ)-p.val.2) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
  unfold requiredRatio at sc
  have eq : (1/2-p.val.1)*(1/2-p.val.2)*dprod (resetPoints ws h) east =
      (1/2+p.val.1)*(1/2+p.val.2)*dprod (resetPoints ws h) west := by
    rw [← sc]
    generalize hx : (1/2-p.val.1)*(1/2-p.val.2) = x at den ⊢
    generalize hy : (1/2+p.val.1)*(1/2+p.val.2) = y
    rw [← mul_assoc, mul_comm x _, div_mul_cancel₀ _ den]
  simp only [Uniform, dp_append, dp_cons, east_dist, west_dist, north_dist, south_dist,
    swap, le,lw,ln, ← qe, ← qw]
  constructor
  · linear_combination (dprod l south) * eq
  constructor
  · linear_combination -(dprod l south) * eq
  · linear_combination (dprod l south) * eq

end MO368201

namespace MO368201

theorem extension (g : ℕ → Diamond) (gi : Function.Injective g)
    (good : ∀ n, |(g n).val.1| + |(g n).val.2| < 1/2 ∧ (g n).val.1 < (g n).val.2) :
    ∀ n l, Uniform l ∧ FreeAfter g n l → l.Nodup →
      ∃ b : List Diamond, b ≠ [] ∧ (l++b).Nodup ∧ (Uniform (l++b) ∧ FreeAfter g (n+1) (l++b)) ∧
        (∀ p ∈ [g n, swap (g n)], p ∈ l++b) ∧ ∀ k ≤ b.length, Balanced (l++b.take k) := by
  classical
  intro n l q nl
  let F := (l.map fun (p : Diamond) => p.val.1).toFinset
  obtain ⟨ws, nws, hws, ratio⟩ := DiamondReset.freshReset F (requiredRatio (g n))
    (block_ratio_pos (g n) (good n).1)
  let h := fun w hw => (hws w hw).1
  let r := resetPoints ws h
  have fst : r.map (fun p => p.val.1) = ws := resetPoints_fst ws h
  have nd : r.Nodup := (fst ▸ nws : (r.map (fun p => p.val.1)).Nodup).of_map (fun p => p.val.1)
  have fresh : ∀ p ∈ r, p ∉ l := by
    intro p hr hl
    have hw : p.val.1 ∈ ws := fst ▸ List.mem_map_of_mem hr
    exact (hws _ hw).2 (by simpa [F] using (List.mem_map_of_mem (f := fun q : Diamond => q.val.1) hl))
  obtain ⟨nall, fall⟩ := block_fresh g gi (fun k => (good k).2) n l r q.2 nl nd (resetPoints_diag ws h) fresh
  refine ⟨g n :: swap (g n) :: r, by simp, nall, ⟨block_uniform l q.1 (g n) (good n).1 ws h ratio, fall⟩, ?_, ?_⟩
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> simp
  · exact fun k _ => block_prefix l q.1 (g n) ws h k

end MO368201

namespace MO368201

/-- Concatenating fresh finite blocks while testing every partial block. -/
theorem schedule_blocks {α : Type*} (targets : ℕ → List α) (P : List α → Prop)
    (Q : ℕ → List α → Prop) (hzero : Q 0 [])
    (hstep : ∀ n l, Q n l → l.Nodup → ∃ b : List α,
      b ≠ [] ∧ (l ++ b).Nodup ∧ Q (n+1) (l++b) ∧
      (∀ a ∈ targets n, a ∈ l++b) ∧ (∀ k ≤ b.length, P (l ++ b.take k))) :
    ∃ x : ℕ → α, Function.Injective x ∧ (∀ n a, a ∈ targets n → a ∈ Set.range x) ∧
      ∀ n, P (List.ofFn fun i : Fin n => x i) := by
  classical
  let S (n : ℕ) := {l : List α // Q n l ∧ l.Nodup}
  let chooseBlock (n : ℕ) (s : S n) := (hstep n s.val s.property.1 s.property.2).choose
  have goodBlock (n : ℕ) (s : S n) := (hstep n s.val s.property.1 s.property.2).choose_spec
  let next (n : ℕ) (s : S n) : S (n+1) :=
    ⟨s.val ++ chooseBlock n s, (goodBlock n s).2.2.1, (goodBlock n s).2.1⟩
  let state : (n : ℕ) → S n := Nat.rec ⟨[], hzero, List.nodup_nil⟩ next
  let l (n : ℕ) := (state n).val
  let b (n : ℕ) := chooseBlock n (state n)
  have extend (n : ℕ) : l (n+1) = l n ++ b n := rfl
  have long (n : ℕ) : n ≤ (l n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [extend, List.length_append]
      have : 0 < (b n).length := List.length_pos_of_ne_nil (goodBlock n (state n)).1
      omega
  have pref {n m : ℕ} (h : n ≤ m) : l n <+: l m := by
    induction h with
    | refl => exact ⟨[], by simp⟩
    | step h ih => rw [extend]; exact ih.trans (List.prefix_append _ _)
  have all_good (m k : ℕ) (hk : k ≤ (l m).length) : P ((l m).take k) := by
    induction m with
    | zero =>
      simpa [l, state] using (goodBlock 0 (state 0)).2.2.2.2 0 (Nat.zero_le _)
    | succ m ih =>
      rw [extend] at hk ⊢
      by_cases hle : k ≤ (l m).length
      · rw [List.take_append_of_le_length hle]; exact ih hle
      · rw [List.take_append, List.take_of_length_le (by omega : (l m).length ≤ k)]
        apply (goodBlock m (state m)).2.2.2.2
        change k - (l m).length ≤ (b m).length
        rw [List.length_append] at hk
        omega
  let x (i : ℕ) := (l (i+1))[i]'(by have := long (i+1); omega)
  have read (i m : ℕ) (hi : i < (l m).length) : x i = (l m)[i] := by
    rcases le_total (i+1) m with h | h
    · exact (pref h).getElem (by have := long (i+1); omega)
    · exact ((pref h).getElem hi).symm
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i j hij
    let m := max i j + 1
    have hi : i < (l m).length := (Nat.lt_succ_of_le (le_max_left i j)).trans_le (long m)
    have hj : j < (l m).length := (Nat.lt_succ_of_le (le_max_right i j)).trans_le (long m)
    exact (state m).property.2.getElem_inj_iff.mp ((read i m hi).symm.trans (hij.trans (read j m hj)))
  · intro n a ha
    have hm : a ∈ l (n+1) := (goodBlock n (state n)).2.2.2.1 a ha
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i, (read i (n+1) hi).trans hia⟩
  · intro n
    have heq : (List.ofFn fun i : Fin n => x i) = (l n).take n := by
      apply List.ext_getElem (by simp [Nat.min_eq_left (long n)])
      intro i h₁ h₂
      rw [List.getElem_ofFn, List.getElem_take]
      exact read i n _
    rw [heq]
    exact all_good n n (long n)

end MO368201

namespace MO368201

theorem build_from_targets (g : ℕ → Diamond) (gi : Function.Injective g)
    (good : ∀ n, |(g n).val.1| + |(g n).val.2| < 1/2 ∧ (g n).val.1 < (g n).val.2)
    (gd : Dense (Set.range g ∪ Set.range (fun n => swap (g n)))) :
    ∃ y : ℕ → Diamond, Function.Injective y ∧ DenseRange y ∧
      ∀ n, Balanced (List.ofFn fun i : Fin n => y i) := by
  classical
  let targets := fun n => [g n, swap (g n)]
  let Q := fun n l => Uniform l ∧ FreeAfter g n l
  have hzero : Q 0 [] := ⟨by simp [Uniform, dprod], by intros k _; simp⟩
  obtain ⟨y,hy,covers,hb⟩ := schedule_blocks targets Balanced Q hzero (extension g gi good)
  refine ⟨y,hy,gd.mono ?_,hb⟩
  rintro _ (⟨n,rfl⟩ | ⟨n,rfl⟩)
  · exact covers n _ (by simp [targets])
  · exact covers n _ (by simp [targets])

end MO368201

namespace MO368201

private abbrev Half := {p : Diamond // |p.val.1| + |p.val.2| < 1/2 ∧ p.val.1 < p.val.2}

private theorem half_near (p : Diamond) (hp : p.val.1 ≤ p.val.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Half, dist p q.val < ε := by
  let u := min (ε/2) (1/2)
  have hu : 0 < u := lt_min (by linarith) (by norm_num)
  have hu' : u < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu1 : 0 ≤ 1-u := by have := min_le_right (ε/2) (1/2 : ℝ); dsimp [u]; linarith
  let s := (1-u)*p.val.1
  let t := (1-u)*p.val.2+u/4
  have hsum : |s|+|t| < 1/2 := by
    calc
      _ ≤ |(1-u)*p.val.1| + (|(1-u)*p.val.2|+|u/4|) := add_le_add le_rfl (abs_add_le ..)
      _ = (1-u)*(|p.val.1|+|p.val.2|)+u/4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu1, abs_of_nonneg (by positivity : 0 ≤ u/4)]
        ring
      _ < 1/2 := by nlinarith [mul_le_mul_of_nonneg_left p.property hu1]
  have hst : s < t := by dsimp [s,t]; linarith [mul_le_mul_of_nonneg_left hp hu1]
  refine ⟨⟨⟨(s,t), hsum.le⟩, hsum, hst⟩, ?_⟩
  change max |p.val.1-s| |p.val.2-t| < ε
  have hb := point_bounds p
  rcases hb with ⟨h1,h2,h3,h4⟩
  have he1 : p.val.1-s = u*p.val.1 := by dsimp [s]; ring
  have he2 : p.val.2-t = u*(p.val.2-1/4) := by dsimp [t]; ring
  rw [he1,he2,abs_mul,abs_mul,abs_of_pos hu]
  have h1' : |p.val.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2' : |p.val.2-1/4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact max_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h1' hu.le) hu')
    (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h2' hu.le) hu')

private theorem half_infinite : Infinite Half := by
  let I := Set.Ioo (0:ℝ) (1/4)
  let : Infinite I := (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1/4)).to_subtype
  let f (x : I) : Half := ⟨⟨(0, x.val), by
    change |(0:ℝ)|+|x.val| ≤ 1/2
    rw [abs_zero,zero_add,abs_of_pos x.property.1]
    linarith [x.property.2]⟩, by
      change |(0:ℝ)|+|x.val| < 1/2 ∧ 0 < x.val
      rw [abs_zero,zero_add,abs_of_pos x.property.1]
      exact ⟨by linarith [x.property.2], x.property.1⟩⟩
  exact Infinite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun p : Half => p.val.val.2) h)

private theorem half_dense_enumeration : ∃ u : ℕ → Half, Function.Injective u ∧ DenseRange u := by
  classical
  let : Infinite Half := half_infinite
  obtain ⟨s, hc, hd⟩ := TopologicalSpace.exists_countable_dense Half
  have hi : s.Infinite := by
    intro hf
    have he : s = Set.univ := hf.isClosed.closure_eq.symm.trans hd.closure_eq
    exact Set.infinite_univ (he ▸ hf)
  let : Infinite s := hi.to_subtype
  let : Countable s := Set.countable_coe_iff.mpr hc
  obtain ⟨e⟩ : Nonempty (ℕ ≃ s) := nonempty_equiv_of_countable
  refine ⟨fun n => (e n).val, Subtype.val_injective.comp e.injective, ?_⟩
  have hr : Set.range (fun n => (e n).val) = s := by
    ext p
    exact ⟨fun ⟨n, hn⟩ => hn ▸ (e n).property, fun hp => ⟨e.symm ⟨p,hp⟩, by simp⟩⟩
  change Dense (Set.range (fun n => (e n).val))
  rwa [hr]

theorem diamond_dense_enumeration : ∃ g : ℕ → Diamond, Function.Injective g ∧
    (∀ n, |(g n).val.1|+|(g n).val.2| < 1/2 ∧ (g n).val.1 < (g n).val.2) ∧
    Dense (Set.range g ∪ Set.range (fun n => swap (g n))) := by
  obtain ⟨u,hu,hd⟩ := half_dense_enumeration
  let g (n : ℕ) := (u n).val
  refine ⟨g, Subtype.val_injective.comp hu, fun n => (u n).property, ?_⟩
  have close (p : Diamond) (hp : p.val.1 ≤ p.val.2) (r : ℝ) (hr : 0 < r) :
      ∃ n, dist p (g n) < r := by
    obtain ⟨q,hq⟩ := half_near p hp (r/2) (by linarith)
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd q (r/2) (by linarith)
    change dist q.val (g n) < r/2 at hn
    exact ⟨n, (dist_triangle p q.val (g n)).trans_lt (by linarith)⟩
  apply Metric.dense_iff.mpr
  intro p r hr
  rcases le_total p.val.1 p.val.2 with hp | hp
  · obtain ⟨n,hn⟩ := close p hp r hr
    exact ⟨g n, by simpa [Metric.mem_ball,dist_comm] using hn, Or.inl ⟨n,rfl⟩⟩
  · obtain ⟨n,hn⟩ := close (swap p) hp r hr
    refine ⟨swap (g n), ?_, Or.inr ⟨n,rfl⟩⟩
    rw [Metric.mem_ball, dist_comm]
    change max |p.val.1-(g n).val.2| |p.val.2-(g n).val.1| < r
    change max |p.val.2-(g n).val.1| |p.val.1-(g n).val.2| < r at hn
    simpa only [max_comm] using hn

end MO368201

namespace MO368201

open OMA.S_mo_368201

private lemma prefix_eq (y : ℕ → Diamond) (n : ℕ) (x : Diamond) :
    dprod (List.ofFn fun i : Fin n => y i) x = distProd y n x := by
  simp only [dprod, List.map_ofFn, List.prod_ofFn, Function.comp_apply, distProd]
  exact Fin.prod_univ_eq_prod_range (fun i => dist x (y i)) n

end MO368201

open MO368201 OMA.S_mo_368201 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368201.main) := by
  obtain ⟨g, gi, good, gd⟩ := diamond_dense_enumeration
  obtain ⟨y, hy, hd, hb⟩ := build_from_targets g gi good gd
  intro H
  let x : Fin 4 → Diamond := ![east, west, north, south]
  let a : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; have h := congrArg Subtype.val hij; norm_num [x, east, west, north, south] at h)
  have z : ∀ m, ∑ i, a i * distProd y m (x i) = 0 := by
    intro m
    have h := hb m
    unfold MO368201.Balanced at h
    simp_rw [prefix_eq] at h
    simp [a, x, Fin.sum_univ_four]
    linarith
  have h := H Diamond diamond_no_isolated diamond_diam y hy hd 4 x a hx z 0
  norm_num [a] at h
