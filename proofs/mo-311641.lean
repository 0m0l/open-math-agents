import OMAStatements.S_mo_311641

namespace OMA.Mo311641Proof

open OMA.S_mo_311641

private def det (l m : Line) : ℝ := l.1 * m.2.1 - m.1 * l.2.1

private noncomputable def onePoint (l : Line) (z : ℝ) : Pt :=
  if l.1 = 0 then (0, (z - l.2.2) / l.2.1)
  else ((z - l.2.2) / l.1, 0)

private lemma onePoint_val (l : Line) (z : ℝ)
    (h : l.1 ≠ 0 ∨ l.2.1 ≠ 0) : val l (onePoint l z) = z := by
  by_cases ha : l.1 = 0
  · have hb := h.resolve_left (by simp [ha])
    simp [onePoint, val, ha, mul_div_cancel₀ _ hb]
  · simp [onePoint, val, ha, mul_div_cancel₀ _ ha]

private lemma pair_val (l m : Line) (u v : ℝ) (h : det l m ≠ 0) :
    ∃ p, val l p = u ∧ val m p = v := by
  rcases l with ⟨a, b, c⟩
  rcases m with ⟨d, e, f⟩
  change a * e - d * b ≠ 0 at h
  let D := a*e-d*b
  let X := (u-c)*e-(v-f)*b
  let Y := a*(v-f)-d*(u-c)
  have hx : (X/D)*D = X := div_mul_cancel₀ _ h
  have hy : (Y/D)*D = Y := div_mul_cancel₀ _ h
  refine ⟨(X/D, Y/D), ?_, ?_⟩
  · apply mul_right_cancel₀ (show D ≠ 0 from h)
    change (a*(X/D) + b*(Y/D) + c)*D = u*D
    linear_combination a*hx+b*hy
  · apply mul_right_cancel₀ (show D ≠ 0 from h)
    change (d*(X/D) + e*(Y/D) + f)*D = v*D
    linear_combination d*hx+e*hy

private lemma pair_unique (l m : Line) (h : det l m ≠ 0) {p q : Pt}
    (hl : val l p = val l q) (hm : val m p = val m q) : p = q := by
  have hx : det l m * (p.1 - q.1) = 0 := by
    unfold det
    unfold val at hl hm
    linear_combination m.2.1 * hl - l.2.1 * hm
  have hy : det l m * (p.2 - q.2) = 0 := by
    unfold det
    unfold val at hl hm
    linear_combination l.1 * hm - m.1 * hl
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h))

private def score (s : Bool) (z : ℝ) : ℝ := if s then z else -z

private lemma score_pos (s : Bool) (z : ℝ) : 0 < score s z ↔ signOK s z := by
  cases s <;> simp [score, signOK]

private lemma score_zero (s : Bool) (z : ℝ) : score s z = 0 ↔ z = 0 := by
  cases s <;> simp [score]

private lemma signs_eq {s t : Bool} {z : ℝ} (hs : signOK s z) (ht : signOK t z) :
    s = t := by
  cases s <;> cases t <;> simp [signOK] at *
  all_goals linarith

private def blend (p q : Pt) (t : ℝ) : Pt :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

private lemma val_blend (l : Line) (p q : Pt) (t : ℝ) :
    val l (blend p q t) = (1-t)*val l p + t*val l q := by
  simp only [blend, val]
  ring

private lemma score_blend (s : Bool) (l : Line) (p q : Pt) (t : ℝ) :
    score s (val l (blend p q t)) = (1-t)*score s (val l p) + t*score s (val l q) := by
  rw [val_blend]
  cases s
  · simp only [score, Bool.false_eq_true, if_false]
    ring
  · rfl

private lemma blend_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < (1-t)*a+t*b := by
  rcases ht.eq_or_lt with rfl | h
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') ha.le) (mul_pos h hb)

private lemma interpolate (l : Line) (p q : Pt) (hp : 0 < val l p) (hq : val l q < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ val l (blend p q t) = 0 := by
  let a := val l p
  let b := val l q
  have hd : 0 < a - b := sub_pos.mpr (hq.trans hp)
  refine ⟨a/(a-b), div_nonneg hp.le hd.le, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · linarith
  · rw [val_blend]
    change (1-a/(a-b))*a + (a/(a-b))*b = 0
    field_simp [hd.ne']
    ring

private lemma first_hit {n : ℕ} (L : Lines n) (v : Column n) (A : Set (Fin n))
    (p q : Pt) (hp : ∀ i ∈ A, 0 ≤ score (v i) (val (L i) p))
    (hq : ∃ i ∈ A, score (v i) (val (L i) q) < 0) :
    ∃ i ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ val (L i) (blend p q t) = 0 ∧
      ∀ j ∈ A, 0 ≤ score (v j) (val (L j) (blend p q t)) := by
  let a i := score (v i) (val (L i) p)
  let b i := score (v i) (val (L i) q)
  let B : Set (Fin n) := {i ∈ A | b i < 0}
  let f i := a i / (a i - b i)
  have hB : B.Nonempty := hq
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image B f (Set.toFinite B) hB
  have hd (j) (hj : j ∈ B) : 0 < a j - b j :=
    sub_pos.mpr (lt_of_lt_of_le hj.2 (hp j hj.1))
  have ht : 0 ≤ f i := div_nonneg (hp i hi.1) (hd i hi).le
  have ht' : f i ≤ 1 := (div_le_iff₀ (hd i hi)).mpr (by
    simp only [one_mul]
    have hib : b i < 0 := hi.2
    linarith)
  refine ⟨i, hi.1, f i, ht, ht', (score_zero (v i) _).mp ?_, ?_⟩
  · rw [score_blend]
    change (1-f i)*a i+f i*b i = 0
    dsimp only [f]
    field_simp [(hd i hi).ne']
    ring
  · intro j hj
    rw [score_blend]
    change 0 ≤ (1-f i)*a j+f i*b j
    by_cases hbj : b j < 0
    · have h := (le_div_iff₀ (hd j ⟨hj, hbj⟩)).mp (hmin j ⟨hj, hbj⟩)
      change f i * (a j - b j) ≤ a j at h
      linarith only [h]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp j hj))
        (mul_nonneg ht (le_of_not_gt hbj))

private lemma perturb {n : ℕ} (L : Lines n) (v : Column n) (p q : Pt)
    (hp : ∀ k, 0 ≤ score (v k) (val (L k) p))
    (hq : ∀ k, score (v k) (val (L k) p) = 0 → 0 < score (v k) (val (L k) q)) :
    v ∈ regions L := by
  classical
  let a k := score (v k) (val (L k) p)
  let b k := score (v k) (val (L k) q)
  let f k := if 0 < a k then a k / (a k + |b k| + 1) else 1
  have hd k : 0 < a k + |b k| + 1 := by linarith [hp k, abs_nonneg (b k)]
  have hf k : 0 < f k := by
    dsimp only [f]
    split_ifs with h
    · exact div_pos h (hd k)
    · exact zero_lt_one
  obtain ⟨t, ht, ht', hmin⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ k, t ≤ f k := by
    by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨k, _, hk⟩ := Finset.exists_min_image _ f h
      exact ⟨min 1 (f k), lt_min zero_lt_one (hf k), min_le_left _ _,
        fun j => (min_le_right _ _).trans (hk j (Finset.mem_univ _))⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun k => (h ⟨k, Finset.mem_univ _⟩).elim⟩
  refine ⟨blend p q t, fun k => (score_pos _ _).mp ?_⟩
  rw [score_blend]
  change 0 < (1-t)*a k+t*b k
  rcases (hp k).eq_or_lt with h | h
  · have hz : a k = 0 := h.symm
    simpa [hz] using mul_pos ht (hq k hz)
  · change 0 < a k at h
    have hh : t ≤ a k / (a k + |b k| + 1) := by
      simpa only [f, if_pos h] using hmin k
    have hh' := (le_div_iff₀ (hd k)).mp hh
    have hh'' := mul_le_mul_of_nonneg_left (neg_abs_le (b k)) ht.le
    linarith only [hh', hh'', ht]

private def unitSign (s : Bool) : ℝ := if s then 1 else -1

private lemma unitSign_ok (s : Bool) : signOK s (unitSign s) := by
  cases s <;> norm_num [unitSign, signOK]

private lemma badPoint (l : Line) (s : Bool) (h : l.1 ≠ 0 ∨ l.2.1 ≠ 0) :
    ∃ p, score s (val l p) < 0 := by
  refine ⟨onePoint l (unitSign (!s)), ?_⟩
  rw [onePoint_val _ _ h]
  cases s <;> norm_num [score, unitSign]

private lemma test_generic {n : ℕ} {L : Lines n} {T : Table n} (h : test L T) :
    generic L := by
  refine ⟨h.1, ?_⟩
  intro i j k hij hki hkj p hp hq
  obtain ⟨q, hqi, hqj, hqk⟩ := h.2.2 i j hij
  have he := pair_unique (L i) (L j) (h.1.2 i j hij) (hp.trans hqi.symm) (hq.trans hqj.symm)
  subst p
  exact fun hz => (ne_of_gt ((score_pos _ _).mpr (hqk k hki hkj))) ((score_zero _ _).mpr hz)

private lemma generic_test {n : ℕ} {L : Lines n} (h : generic L) :
    ∃ T, test L T := by
  classical
  have ex (i j : Fin n) (hij : i ≠ j) := pair_val (L i) (L j) 0 0 (h.1.2 i j hij)
  let p i j := if hij : i = j then (0, 0) else Classical.choose (ex i j hij)
  have hp i j (hij : i ≠ j) : val (L i) (p i j) = 0 ∧ val (L j) (p i j) = 0 := by
    simpa only [p, dif_neg hij] using Classical.choose_spec (ex i j hij)
  let T i j k := if i = j ∨ k = i ∨ k = j then false else decide (0 < val (L k) (p i j))
  refine ⟨T, h.1, fun i j k hk => if_pos hk, ?_⟩
  intro i j hij
  refine ⟨p i j, (hp i j hij).1, (hp i j hij).2, ?_⟩
  intro k hki hkj
  have hn := h.2 i j k hij hki hkj (p i j) (hp i j hij).1 (hp i j hij).2
  change signOK (T i j k) (val (L k) (p i j))
  by_cases hz : 0 < val (L k) (p i j)
  · simp [T, hij, hki, hkj, hz, signOK]
  · have hz' := lt_of_le_of_ne (le_of_not_gt hz) hn
    simpa [T, hij, hki, hkj, hz, signOK] using hz'

private lemma regions_corners {n : ℕ} {L : Lines n} {T : Table n} (h : test L T) :
    regions L = corners T := by
  classical
  ext v
  constructor
  · rintro ⟨p, hp⟩
    change n < 2 ∨ _
    by_cases hn : n < 2
    · exact Or.inl hn
    apply Or.inr
    let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨q, hq⟩ := badPoint (L i₀) (v i₀) (h.1.1 i₀)
    obtain ⟨i, _, t, _, _, hi, hweak⟩ :=
      first_hit L v Set.univ p q (fun k _ => ((score_pos _ _).mpr (hp k)).le)
        ⟨i₀, Set.mem_univ _, hq⟩
    let r := blend p q t
    let j₀ : Fin n := if i.val = 0 then ⟨1, by omega⟩ else i₀
    have hj₀ : j₀ ≠ i := by
      intro he
      have hv := congrArg Fin.val he
      by_cases hz : i.val = 0 <;> simp [j₀, hz, i₀] at hv
      exact hz hv.symm
    obtain ⟨s, hs₁, hs₂⟩ := pair_val (L i) (L j₀) 0 (unitSign (!(v j₀)))
      (h.1.2 i j₀ hj₀.symm)
    have hsbad : score (v j₀) (val (L j₀) s) < 0 := by
      rw [hs₂]
      cases v j₀ <;> norm_num [score, unitSign]
    obtain ⟨j, hji, u, _, _, hj, hweak'⟩ :=
      first_hit L v {k | k ≠ i} r s (fun k _ => hweak k (Set.mem_univ _))
        ⟨j₀, hj₀, hsbad⟩
    let w := blend r s u
    have hi' : val (L i) w = 0 := by simp [w, val_blend, show val (L i) r = 0 from hi, hs₁]
    obtain ⟨z, hzi, hzj, hz⟩ := h.2.2 i j (Ne.symm (show j ≠ i from hji))
    have he := pair_unique (L i) (L j) (h.1.2 i j (Ne.symm (show j ≠ i from hji)))
      (hi'.trans hzi.symm) (hj.trans hzj.symm)
    refine ⟨i, j, Ne.symm (show j ≠ i from hji), fun k hki hkj => ?_⟩
    have hpos : 0 < score (v k) (val (L k) w) :=
      lt_of_le_of_ne (hweak' k hki) (fun hz₀ =>
        (test_generic h).2 i j k (Ne.symm (show j ≠ i from hji)) hki hkj w hi' hj
          ((score_zero _ _).mp hz₀.symm))
    exact signs_eq ((score_pos _ _).mp hpos) (he.symm ▸ hz k hki hkj)
  · intro hv
    rcases (show n < 2 ∨ _ from hv) with hn | ⟨i, j, hij, hv⟩
    · by_cases h0 : n = 0
      · exact ⟨(0, 0), fun k => by have := k.isLt; omega⟩
      · let i : Fin n := ⟨0, by omega⟩
        refine ⟨onePoint (L i) (unitSign (v i)), fun k => ?_⟩
        have hk : k = i := Fin.ext (by change k.val = 0; omega)
        rw [hk, onePoint_val _ _ (h.1.1 i)]
        exact unitSign_ok _
    · obtain ⟨p, hpi, hpj, hp⟩ := h.2.2 i j hij
      obtain ⟨q, hqi, hqj⟩ := pair_val (L i) (L j) (unitSign (v i)) (unitSign (v j))
        (h.1.2 i j hij)
      have hs k (hki : k ≠ i) (hkj : k ≠ j) : 0 < score (v k) (val (L k) p) :=
        (score_pos _ _).mpr (hv k hki hkj ▸ hp k hki hkj)
      apply perturb L v p q
      · intro k
        by_cases hki : k = i
        · subst k
          exact le_of_eq ((score_zero _ _).mpr hpi).symm
        by_cases hkj : k = j
        · subst k
          exact le_of_eq ((score_zero _ _).mpr hpj).symm
        exact (hs k hki hkj).le
      · intro k hk
        by_cases hki : k = i
        · subst k
          rw [hqi]
          exact (score_pos _ _).mpr (unitSign_ok _)
        by_cases hkj : k = j
        · subst k
          rw [hqj]
          exact (score_pos _ _).mpr (unitSign_ok _)
        exact (ne_of_gt (hs k hki hkj) hk).elim

private lemma crossing_from_regions {n : ℕ} (L : Lines n) (T : Table n)
    (i j : Fin n) (hij : i ≠ j)
    (h : ∀ v : Column n, (∀ k, k ≠ i → k ≠ j → v k = T i j k) → v ∈ regions L) :
    ∃ p, val (L i) p = 0 ∧ val (L j) p = 0 ∧
      ∀ k, k ≠ i → k ≠ j → signOK (T i j k) (val (L k) p) := by
  classical
  let v (a b : Bool) : Column n := fun k => if k = i then a else if k = j then b else T i j k
  have hv a b : v a b ∈ regions L := h _ (fun k hki hkj => by simp [v, hki, hkj])
  have on_i (b : Bool) : ∃ p, val (L i) p = 0 ∧ signOK b (val (L j) p) ∧
      ∀ k, k ≠ i → k ≠ j → signOK (T i j k) (val (L k) p) := by
    obtain ⟨p, hp⟩ := hv true b
    obtain ⟨q, hq⟩ := hv false b
    have hpi : 0 < val (L i) p := by simpa [v, signOK] using hp i
    have hqi : val (L i) q < 0 := by simpa [v, signOK] using hq i
    obtain ⟨t, ht, ht', hi⟩ := interpolate (L i) p q hpi hqi
    have both (k : Fin n) (s : Bool) (h₁ : v true b k = s) (h₂ : v false b k = s) :
        signOK s (val (L k) (blend p q t)) := by
      apply (score_pos _ _).mp
      rw [score_blend]
      exact blend_pos ((score_pos _ _).mpr (h₁ ▸ hp k))
        ((score_pos _ _).mpr (h₂ ▸ hq k)) ht ht'
    exact ⟨blend p q t, hi, both j b (by simp [v, hij.symm]) (by simp [v, hij.symm]),
      fun k hki hkj => both k _ (by simp [v, hki, hkj]) (by simp [v, hki, hkj])⟩
  obtain ⟨p, hpi, hpj, hp⟩ := on_i true
  obtain ⟨q, hqi, hqj, hq⟩ := on_i false
  obtain ⟨t, ht, ht', hj⟩ := interpolate (L j) p q hpj hqj
  refine ⟨blend p q t, by simp [val_blend, hpi, hqi], hj, fun k hki hkj => ?_⟩
  apply (score_pos _ _).mp
  rw [score_blend]
  exact blend_pos ((score_pos _ _).mpr (hp k hki hkj))
    ((score_pos _ _).mpr (hq k hki hkj)) ht ht'

private lemma table_unique {n : ℕ} {L L' : Lines n} {T T' : Table n}
    (h : test L T) (h' : test L' T') (he : corners T = corners T') : T = T' := by
  funext i j k
  by_cases hx : i = j ∨ k = i ∨ k = j
  · rw [h.2.1 i j k hx, h'.2.1 i j k hx]
  push Not at hx
  obtain ⟨p, hpi, hpj, hp⟩ := crossing_from_regions L' T i j hx.1 (fun v hv => by
    rw [regions_corners h', ← he]
    exact Or.inr ⟨i, j, hx.1, hv⟩)
  obtain ⟨q, hqi, hqj, hq⟩ := h'.2.2 i j hx.1
  have hpq := pair_unique (L' i) (L' j) (h'.1.2 i j hx.1)
    (hpi.trans hqi.symm) (hpj.trans hqj.symm)
  subst q
  exact signs_eq (hp k hx.2.1 hx.2.2) (hq k hx.2.1 hx.2.2)

private noncomputable def along (l : Line) (t : ℝ) : Pt :=
  ((onePoint l 0).1 - t*l.2.1, (onePoint l 0).2 + t*l.1)

private lemma along_val (l m : Line) (t : ℝ) :
    val m (along l t) = val m (onePoint l 0) + t*det l m := by
  simp only [along, val, det]
  ring

private lemma finite_rank {n : ℕ} (a : Fin n → ℝ) :
    ∃ r : Fin n → Fin n, ∀ j k, r j < r k ↔ a j < a k := by
  classical
  let s := Finset.univ.image a
  have hs : s.card ≤ n := Finset.card_image_le.trans (by simp)
  let e := (s.orderIsoOfFin rfl).symm
  let g (j : Fin n) : s := ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  refine ⟨fun j => Fin.castLE hs (e (g j)), fun j k => ?_⟩
  change e (g j) < e (g k) ↔ a j < a k
  exact e.lt_iff_lt

private lemma test_decode {n : ℕ} {L : Lines n} {T : Table n} (h : test L T) :
    T ∈ Set.range decode := by
  classical
  let a i j := -val (L j) (onePoint (L i) 0) / det (L i) (L j)
  choose r hr using fun i => finite_rank (a i)
  let code : Code n := fun i j => (r i j, decide (0 < det (L i) (L j)))
  refine ⟨code, ?_⟩
  funext i j k
  by_cases hx : i = j ∨ k = i ∨ k = j
  · rw [h.2.1 i j k hx]
    exact if_pos hx
  have hij := fun hh : i = j => hx (.inl hh)
  have hki : k ≠ i := fun hh => hx (.inr (.inl hh))
  have hkj := fun hh : k = j => hx (.inr (.inr hh))
  have hd j (hij : i ≠ j) : a i j * det (L i) (L j) = -val (L j) (onePoint (L i) 0) :=
    div_mul_cancel₀ _ (h.1.2 i j hij)
  let p := along (L i) (a i j)
  have hpi : val (L i) p = 0 := by
    rw [along_val, onePoint_val _ _ (h.1.1 i)]
    simp [det]
  have hpj : val (L j) p = 0 := by rw [along_val, hd j hij]; ring
  obtain ⟨q, hqi, hqj, hq⟩ := h.2.2 i j hij
  have he := pair_unique (L i) (L j) (h.1.2 i j hij) (hpi.trans hqi.symm) (hpj.trans hqj.symm)
  have hk : signOK (T i j k) (val (L k) p) := he.symm ▸ hq k hki hkj
  have hv : val (L k) p = (a i j - a i k) * det (L i) (L k) := by
    rw [along_val]
    linear_combination hd k hki.symm
  have hb (s : Bool) (z : ℝ) (hz : signOK s z) : decide (0 < z) = s := by
    cases s
    · exact decide_eq_false (not_lt.mpr hz.le)
    · exact decide_eq_true hz
  change (if i = j ∨ k = i ∨ k = j then false else
    if decide (0 < det (L i) (L k)) then decide (r i k < r i j)
    else decide (r i j < r i k)) = T i j k
  rw [if_neg hx, ← hb _ _ hk, hv]
  by_cases hd' : 0 < det (L i) (L k)
  · simp [hd', hr, sub_pos]
  · have hn := lt_of_le_of_ne (le_of_not_gt hd') (h.1.2 i k hki.symm)
    simp [hd', hr, mul_pos_iff, sub_neg, hn]

private lemma test_permute {n : ℕ} {L : Lines n} {T : Table n} (h : test L T)
    (σ : Equiv.Perm (Fin n)) : test (L ∘ σ) (permute T σ) := by
  refine ⟨⟨fun i => h.1.1 (σ i), fun i j hij => h.1.2 _ _ (σ.injective.ne hij)⟩, ?_, ?_⟩
  · intro i j k hh
    apply h.2.1
    rcases hh with hh | hh | hh
    · exact Or.inl (congrArg σ hh)
    · exact Or.inr (Or.inl (congrArg σ hh))
    · exact Or.inr (Or.inr (congrArg σ hh))
  · intro i j hij
    obtain ⟨p, hp, hq, hr⟩ := h.2.2 _ _ (σ.injective.ne hij)
    exact ⟨p, hp, hq, fun k hki hkj => hr _ (σ.injective.ne hki) (σ.injective.ne hkj)⟩

private lemma corners_permute {n : ℕ} (T : Table n) (σ : Equiv.Perm (Fin n)) (v : Column n) :
    v ∈ corners T ↔ v ∘ σ ∈ corners (permute T σ) := by
  change (n < 2 ∨ _) ↔ (n < 2 ∨ _)
  constructor
  · rintro (hn | ⟨i, j, hij, h⟩)
    · exact Or.inl hn
    · apply Or.inr
      refine ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, fun k hki hkj => ?_⟩
      change v (σ k) = T (σ (σ.symm i)) (σ (σ.symm j)) (σ k)
      rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact h (σ k) (fun hh => hki (by simpa using congrArg σ.symm hh))
        (fun hh => hkj (by simpa using congrArg σ.symm hh))
  · rintro (hn | ⟨i, j, hij, h⟩)
    · exact Or.inl hn
    · apply Or.inr
      refine ⟨σ i, σ j, σ.injective.ne hij, fun k hki hkj => ?_⟩
      have hh := h (σ.symm k) (fun e => hki (by simpa using congrArg σ e))
        (fun e => hkj (by simpa using congrArg σ e))
      simpa [Function.comp_def, permute] using hh

private lemma iso_transfer {n : ℕ} {S R : Set (Column n)} (σ : Equiv.Perm (Fin n))
    (h : ∀ v, v ∈ S ↔ v ∘ σ ∈ R) : isoClass S = isoClass R := by
  ext U
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.trans σ.symm, fun v => ?_⟩
    have hh := (h (v ∘ σ.symm)).symm.trans (hτ (v ∘ σ.symm))
    simpa [Function.comp_def] using hh
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.trans σ, fun v => (h v).trans (hτ (v ∘ σ))⟩

private lemma self_iso {n : ℕ} (S : Set (Column n)) : S ∈ isoClass S :=
  ⟨Equiv.refl _, fun _ => Iff.rfl⟩

private lemma iso_tables {n : ℕ} {T U : Table n} {L M : Lines n}
    (hT : test L T) (hU : test M U)
    (h : isoClass (corners T) = isoClass (corners U)) : ∃ σ, U = permute T σ := by
  have hh : corners U ∈ isoClass (corners T) := h.symm ▸ self_iso (corners U)
  obtain ⟨σ, hσ⟩ := hh
  refine ⟨σ, table_unique hU (test_permute hT σ) ?_⟩
  ext w
  have he : (w ∘ σ.symm) ∘ σ = w := by ext k; simp
  simpa only [he] using
    (hσ (w ∘ σ.symm)).symm.trans (corners_permute T σ (w ∘ σ.symm))

private def classes (n : ℕ) : Set (Set (Set (Column n))) :=
  {C | ∃ L : Lines n, generic L ∧ isoClass (regions L) = C}

private def representatives (n : ℕ) (index : Table n → ℕ) : Set (Table n) :=
  {T | T ∈ Set.range decode ∧ (∃ L, test L T) ∧ ∀ σ, index T ≤ index (permute T σ)}

private lemma count_eq (n : ℕ) (index : Table n → ℕ) (hi : Function.Injective index) :
    I n = countTables n index := by
  classical
  let f : representatives n index → classes n := fun T =>
    ⟨isoClass (corners T.1), by
      obtain ⟨L, hL⟩ := T.2.2.1
      exact ⟨L, test_generic hL, congrArg isoClass (regions_corners hL)⟩⟩
  have hf : Function.Injective f := by
    intro T U he
    obtain ⟨L, hL⟩ := T.2.2.1
    obtain ⟨M, hM⟩ := U.2.2.1
    obtain ⟨σ, hσ⟩ := iso_tables hL hM (congrArg Subtype.val he)
    have hσ' : permute U.1 σ.symm = T.1 := by
      rw [hσ]
      funext i j k
      simp [permute]
    apply Subtype.ext
    apply hi
    exact le_antisymm (hσ.symm ▸ T.2.2.2 σ) (hσ' ▸ U.2.2.2 σ.symm)
  have hs : Function.Surjective f := by
    intro C
    obtain ⟨L, hL, he⟩ := C.2
    obtain ⟨T, hT⟩ := generic_test hL
    obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ
      (fun σ : Equiv.Perm (Fin n) => index (permute T σ)) ⟨Equiv.refl _, Finset.mem_univ _⟩
    have hP := test_permute hT σ
    have hrep : permute T σ ∈ representatives n index := by
      refine ⟨test_decode hP, ⟨L ∘ σ, hP⟩, fun τ => ?_⟩
      exact hσ (τ.trans σ) (Finset.mem_univ _)
    refine ⟨⟨permute T σ, hrep⟩, Subtype.ext ?_⟩
    change isoClass (corners (permute T σ)) = C.1
    rw [← iso_transfer σ (corners_permute T σ), ← regions_corners hT]
    exact he
  change Nat.card (classes n) = Nat.card (representatives n index)
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩).symm

private lemma count_bound (n : ℕ) : I n ≤ (2*n)^(n^2) := by
  classical
  let index (T : Table n) := (Fintype.equivFin (Table n) T).val
  have hi : Function.Injective index := fun _ _ he =>
    (Fintype.equivFin (Table n)).injective (Fin.ext he)
  rw [count_eq n index hi]
  calc
    countTables n index ≤ (Set.range (@decode n)).ncard :=
      Set.ncard_le_ncard (fun _ h => h.1)
    _ ≤ Nat.card (Code n) := by
      change Nat.card (Set.range (@decode n)) ≤ Nat.card (Code n)
      exact Nat.card_le_card_of_surjective (fun r : Code n => ⟨decode r, ⟨r, rfl⟩⟩)
        (fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩)
    _ = (2*n)^(n^2) := by
      rw [Nat.card_eq_fintype_card]
      simp [Code, Fintype.card_prod, ← pow_mul, Nat.mul_comm, pow_two]

end OMA.Mo311641Proof

open OMA.Mo311641Proof in
theorem OMA.solution : type_of% @OMA.S_mo_311641.main := by
  refine ⟨count_bound, count_eq, ?_, ?_⟩
  · intro n m G L
    constructor
    · rintro ⟨hL, hG, hr⟩
      obtain ⟨T, hT⟩ := generic_test hL
      exact ⟨hG, T, hT, hr.trans (regions_corners hT)⟩
    · rintro ⟨hG, T, hT, hr⟩
      exact ⟨test_generic hT, hG, hr.trans (regions_corners hT).symm⟩
  · intro n L L' T T' hT hT' he
    exact table_unique hT hT' he
