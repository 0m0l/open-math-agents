import FormalConjectures.ErdosProblems.«503»

namespace OMA.E503
open scoped EuclideanGeometry

def pentCoords (t : ℝ) : Fin 6 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1), (-1, t), (-t, -t), (t, -1)]
noncomputable def skewPoint (t u : ℝ) (p : ℝ × ℝ) : ℝ² := WithLp.toLp 2 ![p.1 + t * p.2 / 2, u * p.2]
def chordClass (i j : Fin 6) : Fin 4 :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else
    if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1) then 2 else 3
def chordSq (t : ℝ) (c : Fin 4) : ℝ := if c.val = 0 then 0 else if c.val = 1 then 1 else if c.val = 2 then 2 - t else 3 + t

lemma six_exists : ∃ A : Set ℝ², A.IsIsosceles ∧ A.ncard = 6 := by
  let t : ℝ := (Real.sqrt 5 - 1) / 2
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); have h5' := Real.sqrt_nonneg 5
  have ht : t ^ 2 + t = 1 := by dsimp [t]; nlinarith
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
  let u := Real.sqrt (1 - t ^ 2 / 4)
  have hu : u ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt (by linarith)
  let v (i : Fin 6) := skewPoint t u (pentCoords t i)
  have hdist (i j : Fin 6) : dist (v i) (v j) ^ 2 = chordSq t (chordClass i j) := by
    have hsk : ∀ p q : ℝ × ℝ, dist (skewPoint t u p) (skewPoint t u q) ^ 2 =
        (p.1 - q.1) ^ 2 + t * (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := fun p q => by
      simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, skewPoint, Real.dist_eq, sq_abs]; linear_combination (p.2 - q.2) ^ 2 * hu
    have ht3 : t ^ 3 = 2 * t - 1 := by linear_combination (t - 1) * ht
    rw [hsk]; fin_cases i <;> fin_cases j <;> norm_num [pentCoords, chordSq, chordClass, Fin.val_ofNat] <;>
      ring_nf <;> linarith only [ht, ht3]
  have hinj : Function.Injective v := fun i j he => by_contra fun h => by
    have hc : chordClass i j ≠ 0 := by unfold chordClass; simp only [if_neg h]; split <;> first | decide | split <;> decide
    have hp : 0 < chordSq t (chordClass i j) := by
      generalize chordClass i j = c at hc ⊢; fin_cases c
      · exact (hc rfl).elim
      · change (0 : ℝ) < 1; norm_num
      · change 0 < 2 - t; linarith
      · change 0 < 3 + t; linarith
    have hd := hdist i j; rw [he, dist_self, zero_pow (by decide)] at hd; linarith
  have hcls : ∀ i j k : Fin 6, chordClass i j = chordClass j k ∨ chordClass j k = chordClass k i ∨ chordClass k i = chordClass i j := by decide
  refine ⟨Set.range v, ⟨⟨⟨v 0, 0, rfl⟩⟩, ?_⟩, by rw [Set.ncard_range_of_injective hinj]; simp⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ _ _
  have eqd (a b c d : Fin 6) (h : chordClass a b = chordClass c d) : dist (v a) (v b) = dist (v c) (v d) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [hdist, hdist, h])
  rcases hcls i j k with h | h | h
  · exact Or.inl (eqd _ _ _ _ h)
  · exact Or.inr (Or.inl (eqd _ _ _ _ h))
  · exact Or.inr (Or.inr (eqd _ _ _ _ h))

noncomputable def coordD {ι : Type*} (x y : ι → ℝ) (i j : ι) : ℝ := (x i - x j) ^ 2 + (y i - y j) ^ 2
variable {ι : Type*} {x y : ι → ℝ}

lemma coord_symm (i j : ι) : coordD x y i j = coordD x y j i := by unfold coordD; ring

lemma coord_pos (sep : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j) {a b : ι} (hab : a ≠ b) : 0 < coordD x y a b := by
  unfold coordD; rcases sep a b hab with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

lemma project_level (sep : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j) (s : Finset ι) {a b : ι} (hab : a ≠ b)
    (level : ∀ i ∈ s, ∀ j ∈ s, coordD x y a i - coordD x y b i = coordD x y a j - coordD x y b j) :
    ∃ t : ι → ℝ, Set.InjOn t (↑s) ∧ (∀ i ∈ s, ∀ j ∈ s, (t i - t j) ^ 2 = coordD x y a b * coordD x y i j) ∧
      (∀ i ∈ s, ∀ j ∈ s, coordD x y a i = coordD x y a j → (t i - t a) ^ 2 = (t j - t a) ^ 2) := by
  let u := x a - x b; let v := y a - y b
  let l (i : ι) := u * x i + v * y i; let t (i : ι) := v * x i - u * y i
  have same (i) (hi : i ∈ s) (j) (hj : j ∈ s) : l i = l j := by
    dsimp [l, u, v]; have e := level i hi j hj; unfold coordD at e; linear_combination -e / 2
  have rot (i j : ι) : (l i - l j) ^ 2 + (t i - t j) ^ 2 = coordD x y a b * coordD x y i j := by dsimp [l, t, u, v, coordD]; ring
  have diff (i) (hi : i ∈ s) (j) (hj : j ∈ s) : (t i - t j) ^ 2 = coordD x y a b * coordD x y i j := by
    simpa only [same i hi j hj, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] using rot i j
  refine ⟨t, fun i hi j hj eqt => by_contra fun h => ?_, diff, fun i hi j hj he => ?_⟩
  · have hp := mul_pos (coord_pos sep hab) (coord_pos sep h); simp [← diff i hi j hj, eqt] at hp
  · rw [coord_symm (x := x) (y := y) a i, coord_symm (x := x) (y := y) a j] at he
    have e := rot i a; rw [same i hi j hj, he] at e; linarith only [e, rot j a]

lemma level_bound (sep : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j)
    (tri : ∀ i j k, coordD x y i j = coordD x y j k ∨ coordD x y j k = coordD x y k i ∨ coordD x y k i = coordD x y i j)
    (s : Finset ι) {a b : ι} (hab : a ≠ b)
    (level : ∀ i ∈ s, ∀ j ∈ s, coordD x y a i - coordD x y b i = coordD x y a j - coordD x y b j) : s.card ≤ 3 := by
  classical
  obtain ⟨t, hinj, he, _⟩ := project_level sep s hab level
  rw [← Finset.card_image_of_injOn hinj]; by_contra! h
  let e := (s.image t).orderEmbOfCardLe h
  have mem (i : Fin 4) : e i ∈ s.image t := (s.image t).orderEmbOfCardLe_mem h i
  have iso : ∀ p ∈ s.image t, ∀ q ∈ s.image t, ∀ r ∈ s.image t, (p - q) ^ 2 = (q - r) ^ 2 ∨ (q - r) ^ 2 = (r - p) ^ 2 ∨ (r - p) ^ 2 = (p - q) ^ 2 := by
    intro _ ha _ hb _ hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    rw [he i hi j hj, he j hj k hk, he k hk i hi]; rcases tri i j k with h | h | h <;> simp [h]
  have mid : ∀ {p q r : ℝ}, p < q → q < r → (p - q) ^ 2 = (q - r) ^ 2 ∨ (q - r) ^ 2 = (r - p) ^ 2 ∨ (r - p) ^ 2 = (p - q) ^ 2 → p + r = 2 * q :=
    fun hpq hqr h' => by
      simp only [sq_eq_sq_iff_abs_eq_abs, abs_of_neg (sub_neg.mpr hpq), abs_of_neg (sub_neg.mpr hqr), abs_of_pos (sub_pos.mpr (hpq.trans hqr))] at h'
      rcases h' with h' | h' | h' <;> linarith
  have h01 := e.strictMono (by decide : (0 : Fin 4) < 1); have h12 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 := e.strictMono (by decide : (2 : Fin 4) < 3)
  have := mid h01 h12 (iso _ (mem 0) _ (mem 1) _ (mem 2)); have := mid h01 (h12.trans h23) (iso _ (mem 0) _ (mem 1) _ (mem 3)); linarith

lemma circles_bound (sep : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j) (s : Finset ι) {a b : ι} (hab : a ≠ b)
    (ha : ∀ i ∈ s, ∀ j ∈ s, coordD x y a i = coordD x y a j)
    (hb : ∀ i ∈ s, ∀ j ∈ s, coordD x y b i = coordD x y b j) : s.card ≤ 2 := by
  classical
  obtain ⟨t, hinj, _, he⟩ := project_level sep s hab fun i hi j hj => by rw [ha i hi j hj, hb i hi j hj]
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := {t p, 2 * t a - t p}) fun v hv => ?_).trans Finset.card_le_two
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  have fac : (t i - t p) * (t i - (2 * t a - t p)) = 0 := by linear_combination he i hi p hp (ha i hi p hp)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact (mul_eq_zero.mp fac).imp sub_eq_zero.mp sub_eq_zero.mp

def gPath (d : ι → ι → ℝ) (s : Finset ι) (c : ℝ) (u v : ι) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ d a b = c) u v
def gSpan (d : ι → ι → ℝ) (s : Finset ι) (c : ℝ) : Prop := ∀ a ∈ s, ∀ b ∈ s, gPath d s c a b

lemma gReverse {d : ι → ι → ℝ} (hs : ∀ a b, d a b = d b a) {s : Finset ι} {c : ℝ} {u v : ι}
    (h : gPath d s c u v) : gPath d s c v u := by
  induction h with | refl => exact .refl | tail _ he ih => exact ih.head ⟨he.2.1, he.1, (hs _ _).trans he.2.2⟩

lemma gUniform {d : ι → ι → ℝ} (hs : ∀ a b, d a b = d b a) (ht : ∀ i j k, d i j = d j k ∨ d j k = d k i ∨ d k i = d i j)
    {s : Finset ι} {c : ℝ} {u v z : ι} (hz : z ∈ s) (hout : ¬ gPath d s c u z) (h : gPath d s c u v) : d u z = d v z := by
  induction h with
  | refl => rfl
  | @tail a b hpa he ih =>
    rcases ht a b z with h | h | h
    · exact (hout ((hpa.tail he).tail ⟨he.2.1, hz, h.symm.trans he.2.2⟩)).elim
    · exact ih.trans (h.trans (hs z a)).symm
    · exact (hout (hpa.tail ⟨he.1, hz, (hs a z).trans (h.trans he.2.2)⟩)).elim

lemma gallai {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ i j k, d i j = d j k ∨ d j k = d k i ∨ d k i = d i j) :
    (∃ a b : ℝ, ∀ i j, i ≠ j → d i j = a ∨ d i j = b) ∨
    ∃ M : Finset ι, 2 ≤ M.card ∧ M.card < Fintype.card ι ∧ ∀ z, z ∉ M → ∀ i ∈ M, ∀ j ∈ M, d z i = d z j := by
  classical
  have gCross : ∀ {s : Finset ι} {c : ℝ}, gSpan d s c → ∀ (p : ι → Prop) {u v : ι}, u ∈ s → v ∈ s → p u → ¬ p v →
      ∃ x ∈ s, ∃ y ∈ s, p x ∧ ¬ p y ∧ d x y = c := fun {_ _} hc p {_ _} hu hv hpu hpv => by_contra fun hn => hpv <| by
    have h := hc _ hu _ hv; clear hv hpv
    induction h with | refl => exact hpu | tail _ he ih => exact by_contra fun hpy => hn ⟨_, he.1, _, he.2.1, ih, hpy, he.2.2⟩
  have gNbr : ∀ {s : Finset ι} {v : ι} {c : ℝ}, s.Nonempty → v ∉ s → gSpan d (insert v s) c → ∃ w ∈ s, d v w = c :=
    fun {s v _} ⟨w, hw⟩ hv hc => let ⟨_, _, y, hy, h1, hny, hcol⟩ := gCross hc (· = v) (Finset.mem_insert_self v s) (Finset.mem_insert_of_mem hw) rfl (fun e => hv (e ▸ hw))
      ⟨y, (Finset.mem_insert.mp hy).resolve_left hny, h1 ▸ hcol⟩
  have gTouch : ∀ {s : Finset ι} {v u : ι} {c : ℝ}, u ∈ s → v ∉ s → gSpan d (insert v s) c → ∃ w ∈ s, gPath d s c u w ∧ d v w = c :=
    fun {s v u c} hu hv hc => by
      have gEnd : ∀ {w}, gPath d s c u w → w ∈ s := fun h => by cases h with | refl => exact hu | tail _ he => exact he.2.1
      obtain ⟨w, _, y, hy, hpath, hnot, hcol⟩ := gCross hc (gPath d s c u) (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self v s) .refl (fun h => hv (gEnd h))
      have hw := gEnd hpath
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨w, hw, hpath, (hs _ _).trans hcol⟩
      · exact (hnot (hpath.tail ⟨hw, hy, hcol⟩)).elim
  have gObs : ∀ {s : Finset ι} {v : ι} {c b g : ℝ}, v ∉ s → c ≠ b → b ≠ g → g ≠ c →
      gSpan d (insert v s) c → gSpan d (insert v s) b → gSpan d (insert v s) g → ¬ gSpan d s c → False :=
    fun {s v c b g} hv hcb hbg hgc hc hb hg hn => by
      unfold gSpan at hn; push Not at hn; obtain ⟨p, hp, q, hq, hpq⟩ := hn
      obtain ⟨u, hu, hvu⟩ := gNbr ⟨p, hp⟩ hv hb; obtain ⟨w, hw, hvw⟩ := gNbr ⟨p, hp⟩ hv hg
      have force {i j : ι} {k : ℝ} (hi : i ∈ s) (hj : j ∈ s) (hij : ¬ gPath d s c i j) (hvi : d v i = k) (hvj : d v j = c) (hk : c ≠ k) : d i j = k := by
        rcases ht v i j with h | h | h
        · exact h.symm.trans hvi
        · exact (hij (.single ⟨hi, hj, h.trans ((hs j v).trans hvj)⟩)).elim
        · exact (hk (hvj.symm.trans ((hs v j).trans (h.trans hvi)))).elim
      by_cases huw : gPath d s c u w
      · obtain ⟨z, hz, huz⟩ : ∃ z ∈ s, ¬ gPath d s c u z := by
          by_contra! hall; exact hpq ((gReverse hs (hall p hp)).trans (hall q hq))
        obtain ⟨t, htmem, hzt, hvt⟩ := gTouch hz hv hc
        have hut : ¬ gPath d s c u t := fun h => huz (h.trans (gReverse hs hzt))
        have hwt : ¬ gPath d s c w t := fun h => hut (huw.trans h)
        exact hbg ((force hu htmem hut hvu hvt hcb).symm.trans ((gUniform hs ht htmem hut huw).trans (force hw htmem hwt hvw hvt hgc.symm)))
      · obtain ⟨a, ha, hua, hva⟩ := gTouch hu hv hc; obtain ⟨t, htm, hwt, hvt⟩ := gTouch hw hv hc
        have hut : ¬ gPath d s c u t := fun h => huw (h.trans (gReverse hs hwt))
        have hwa : ¬ gPath d s c w a := fun h => huw (hua.trans (gReverse hs h))
        have hwu : ¬ gPath d s c w u := fun h => huw (gReverse hs h)
        exact hbg ((force hu htm hut hvu hvt hcb).symm.trans ((hs u t).trans ((gUniform hs ht hu hwu hwt).symm.trans
          ((hs w u).trans ((gUniform hs ht hw huw hua).trans ((hs a w).trans (force hw ha hwa hvw hva hgc.symm)))))))
  have gNo3 : ∀ {c b g : ℝ}, c ≠ b → b ≠ g → g ≠ c → ∀ s : Finset ι, 1 < s.card → gSpan d s c → gSpan d s b → gSpan d s g → False :=
    fun {c b g} hcb hbg hgc s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert v s hv ih =>
        intro hsize hc hb hg
        by_cases hbig : 1 < s.card
        · by_cases sc : gSpan d s c
          · by_cases sb : gSpan d s b
            · exact gObs hv hgc hcb hbg hg hc hb fun sg => ih hbig sc sb sg
            · exact gObs hv hbg hgc hcb hb hg hc sb
          · exact gObs hv hcb hbg hgc hc hb hg sc
        · rw [Finset.card_insert_of_notMem hv] at hsize
          obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
          obtain ⟨x, hx, hxcol⟩ := gNbr (Finset.singleton_nonempty w) hv hc
          obtain ⟨y, hy, hycol⟩ := gNbr (Finset.singleton_nonempty w) hv hb
          simp only [Finset.mem_singleton] at hx hy
          exact hcb (hxcol.symm.trans ((congrArg (d v) (hx.trans hy.symm)).trans hycol))
  by_contra! hn; obtain ⟨hcolors, hmodule⟩ := hn
  obtain ⟨i, j, hij, _, _⟩ := hcolors 0 0
  obtain ⟨k, l, hkl, h₁, _⟩ := hcolors (d i j) (d i j)
  obtain ⟨p, q, hpq, h₂, h₃⟩ := hcolors (d i j) (d k l)
  have hsize : 1 < (Finset.univ : Finset ι).card := Finset.one_lt_card.mpr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩
  obtain ⟨a, b, hab, hnot⟩ : ∃ a b, a ≠ b ∧ ¬ gSpan d Finset.univ (d a b) := by
    by_contra! hall; exact gNo3 h₁.symm h₃.symm h₂ Finset.univ hsize (hall i j hij) (hall k l hkl) (hall p q hpq)
  let m := Finset.univ.filter (gPath d Finset.univ (d a b) a)
  have hm (x : ι) : x ∈ m ↔ gPath d Finset.univ (d a b) a x := by simp [m]
  have hm₂ : 2 ≤ m.card := Finset.one_lt_card.mpr ⟨a, (hm a).mpr .refl, b, (hm b).mpr (.single ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩), hab⟩
  have hlt : m.card < Fintype.card ι := by
    rw [← Finset.card_univ]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e => hnot fun i _ j _ => ?_⟩)
    exact (gReverse hs ((hm i).mp (e ▸ Finset.mem_univ i))).trans ((hm j).mp (e ▸ Finset.mem_univ j))
  obtain ⟨z, hz, i, hi, j, hj, hne⟩ := hmodule m hm₂ hlt
  have hout : ¬ gPath d Finset.univ (d a b) a z := fun h => hz ((hm z).mpr h)
  exact hne ((hs z i).trans ((gUniform hs ht (Finset.mem_univ _) hout ((hm i).mp hi)).symm.trans
    ((gUniform hs ht (Finset.mem_univ _) hout ((hm j).mp hj)).trans (hs j z))))

lemma ncard_le_six {A : Set ℝ²} (hA : A.IsIsosceles) : A.ncard ≤ 6 := by
  classical
  by_contra! h
  let : Fintype A := (Set.finite_of_ncard_pos (s := A) (by omega)).fintype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; omega : Fintype.card (Fin 7) ≤ Fintype.card A)
  let x (i : Fin 7) := (e i : ℝ²) 0; let y (i : Fin 7) := (e i : ℝ²) 1
  have sep : ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j := fun i j hij => by
    by_contra! hxy; exact hij (e.injective (Subtype.ext (by ext k; fin_cases k <;> tauto)))
  have tri : ∀ i j k, coordD x y i j = coordD x y j k ∨ coordD x y j k = coordD x y k i ∨ coordD x y k i = coordD x y i j := by
    have hd (i j : Fin 7) : dist (e i : ℝ²) (e j : ℝ²) ^ 2 = coordD x y i j := by
      simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, coordD, x, y]
    intro i j k; simp only [← hd]
    have hiso : IsIsosceles (e i : ℝ²) (e j : ℝ²) (e k : ℝ²) := by
      rcases eq_or_ne (e i : ℝ²) (e j) with h1 | h1; · exact Or.inr (Or.inl (h1 ▸ dist_comm _ _))
      rcases eq_or_ne (e j : ℝ²) (e k) with h2 | h2; · exact Or.inr (Or.inr (h2 ▸ dist_comm _ _))
      rcases eq_or_ne (e i : ℝ²) (e k) with h3 | h3; · exact Or.inl (h3 ▸ dist_comm _ _)
      exact hA.2 (e i).property (e j).property (e k).property h1 h2 h3
    rcases hiso with h | h | h
    · exact Or.inl (congrArg (· ^ 2) h)
    · exact Or.inr (Or.inl (congrArg (· ^ 2) h))
    · exact Or.inr (Or.inr (congrArg (· ^ 2) h))
  rcases gallai (coordD x y) coord_symm tri with ⟨a0, b0, edges⟩ | ⟨m, hm, hproper, uniform⟩
  · let a := if 0 < a0 then a0 else 1; let b := if 0 < b0 then b0 else 1
    have ha : 0 < a := by dsimp [a]; split <;> positivity
    have hb : 0 < b := by dsimp [b]; split <;> positivity
    have ht : ∀ i j, i ≠ j → coordD x y i j = a ∨ coordD x y i j = b := fun i j hij => by
      have hd := coord_pos sep hij
      rcases edges i j hij with e' | e'
      · exact Or.inl (e'.trans (if_pos (e' ▸ hd)).symm)
      · exact Or.inr (e'.trans (if_pos (e' ▸ hd)).symm)
    let mv (i : Fin 7) : Fin 6 → ℝ := ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]
    let u (i : Fin 7) := x i ^ 2 + y i ^ 2
    let g (i : Fin 7) : Fin 6 → ℝ :=
      ![u i ^ 2 - (a + b) * u i + a * b / 2, (a + b) * x i - 4 * x i * u i, (a + b) * y i - 4 * y i * u i,
        3 * x i ^ 2 + y i ^ 2, 4 * x i * y i, x i ^ 2 + 3 * y i ^ 2]
    obtain ⟨w, hw, l, hl⟩ := Fintype.not_linearIndependent_iff.mp (show ¬ LinearIndependent ℝ mv from fun h => by
      have hn := h.fintype_card_le_finrank; norm_num [Module.finrank_pi] at hn)
    have hmw (k : Fin 6) : ∑ i, w i * mv i k = 0 := by simpa [Finset.sum_apply] using congrFun hw k
    let K i j := (coordD x y i j - a) * (coordD x y i j - b)
    have expand (i j : Fin 7) : K i j = (∑ k, g i k * mv j k) + (∑ k, g j k * mv i k) := by
      simp [K, mv, g, u, coordD, Fin.sum_univ_succ]; ring
    have hz : ∑ i, ∑ j, (w i * w j) * (∑ k, g i k * mv j k) = 0 := Finset.sum_eq_zero fun i _ => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ => ?_
      simp_rw [show ∀ j, (w i * w j) * (g i k * mv j k) = (w i * g i k) * (w j * mv j k) by intro j; ring]
      rw [← Finset.mul_sum, hmw, mul_zero]
    have htwin : ∑ i, ∑ j, (w i * w j) * (∑ k, g j k * mv i k) = 0 := by rw [Finset.sum_comm]; simpa only [mul_comm (w _) (w _)] using hz
    have hzK : ∑ i, ∑ j, (w i * w j) * K i j = 0 := by simp_rw [expand, mul_add, Finset.sum_add_distrib]; rw [hz, htwin, add_zero]
    have diag (i : Fin 7) : ∑ j, (w i * w j) * K i j = w i ^ 2 * (a * b) := by
      rw [Finset.sum_eq_single i]
      · simp [K, coordD, pow_two]
      · intro j _ hj; rcases ht i j hj.symm with h | h <;> simp [K, h]
      · simp
    simp_rw [diag] at hzK
    have hpos : 0 < ∑ i, w i ^ 2 * (a * b) := Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (mul_pos ha hb).le)
      ⟨l, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hl) (mul_pos ha hb)⟩
    linarith
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hm
    have line (z) (hz : z ∈ mᶜ) : coordD x y a z = coordD x y b z :=
      (coord_symm a z).trans ((uniform z (Finset.mem_compl.mp hz) a ha b hb).trans (coord_symm z b))
    have hsmall : mᶜ.card ≤ 3 := level_bound sep tri _ hab fun i hi j hj => by rw [line i hi, line j hj, sub_self, sub_self]
    have hsum : mᶜ.card + m.card = 7 := m.card_compl_add_card
    have hone : mᶜ.card ≤ 1 := by
      by_contra! hn
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
      have := circles_bound sep m hpq (uniform p (Finset.mem_compl.mp hp)) (uniform q (Finset.mem_compl.mp hq)); omega
    have hlt : m.card < 7 := hproper
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < mᶜ.card)
    have circ := uniform o (Finset.mem_compl.mp ho)
    have hcb : m.card ≤ 5 := by
      rcases gallai (fun i j : m => coordD x y i j) (fun i j => coord_symm i.val j.val) (fun i j k => tri i j k) with
        ⟨a', b', hc⟩ | ⟨M0, h₂, hlt, hu⟩
      · obtain ⟨z, hz⟩ : m.Nonempty := Finset.card_pos.mp (by omega)
        let T (r : ℝ) := m.filter fun i => coordD x y z i = r
        have small (r : ℝ) : (T r).card ≤ 2 := circles_bound sep _ (a := o) (b := z) (fun e' => Finset.mem_compl.mp ho (e' ▸ hz))
          (fun i hi j hj => circ i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
          (fun i hi j hj => (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
        have cover : m.erase z ⊆ T a' ∪ T b' := fun i hi => by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
          rcases hc ⟨z, hz⟩ ⟨i, hmem⟩ (fun h => hne.symm (congrArg Subtype.val h)) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, h⟩)
        have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        rw [Finset.card_erase_of_mem hz] at bound; have := small a'; have := small b'; omega
      · let M := M0.map (Function.Embedding.subtype (· ∈ m))
        have hMsub : M ⊆ m := fun i hi => by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2
        have hMcard : M.card = M0.card := Finset.card_map _
        have hMmem (i : m) : i.val ∈ M ↔ i ∈ M0 := Finset.mem_map' _
        have hMu : ∀ z ∈ m, z ∉ M → ∀ i ∈ M, ∀ j ∈ M, coordD x y z i = coordD x y z j := fun z hz hn i hi j hj =>
          hu ⟨z, hz⟩ (fun h => hn ((hMmem ⟨z, hz⟩).mpr h)) ⟨i, hMsub hi⟩ ((hMmem ⟨i, hMsub hi⟩).mp hi) ⟨j, hMsub hj⟩ ((hMmem ⟨j, hMsub hj⟩).mp hj)
        obtain ⟨p, hp, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa [hMcard] using hlt : M.card < m.card)
        have hM := circles_bound sep M (a := o) (b := p) (fun e' => Finset.mem_compl.mp ho (e' ▸ hp))
          (fun i hi j hj => circ i (hMsub hi) j (hMsub hj)) (hMu p hp hnot)
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
        have lev (k) (hk : k ∈ m \ M) : coordD x y i k = coordD x y j k :=
          (coord_symm i k).trans ((hMu k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2 i hi j hj).trans (coord_symm k j))
        have rest := level_bound sep tri (m \ M) hij fun k hk l hl => by rw [lev k hk, lev l hl]; simp
        rw [Finset.card_sdiff_of_subset hMsub] at rest; omega
    omega

end OMA.E503

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.R2 :=
  let ⟨A₀, h₀, hc₀⟩ := OMA.E503.six_exists
  ⟨⟨A₀, h₀, hc₀⟩, fun _ ⟨_, hA, h⟩ => h ▸ OMA.E503.ncard_le_six hA⟩
