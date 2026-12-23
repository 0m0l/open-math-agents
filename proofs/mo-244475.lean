import OMAStatements.S_mo_244475

open OMA.S_mo_244475 Apollonius

namespace OMA.P_mo_244475

lemma section_iff (l : Cut) (u v : ℝ) :
    sectionAt l u v ↔ u^2 + v^2 = 1 ∧ valueAt l u v = 0 := by
  rcases l with ⟨x, y, z⟩
  let n := x^2 + y^2
  change (if n = 0 then z = 0 ∧ u^2 + v^2 = 1 else
    0 ≤ n - z^2 ∧ ∃ w : ℝ, (w = √(n-z^2) ∨ w = -√(n-z^2)) ∧
      u = (-x*z-y*w)/n ∧ v = (-y*z+x*w)/n) ↔
    u^2 + v^2 = 1 ∧ x*u+y*v+z = 0
  by_cases hn : n = 0
  · have hx : x = 0 := by dsimp [n] at hn; nlinarith [sq_nonneg y]
    have hy : y = 0 := by dsimp [n] at hn; nlinarith [sq_nonneg x]
    simp [if_pos hn, hx, hy, and_comm]
  rw [if_neg hn]
  constructor
  · rintro ⟨hd, w, hw, hu, hv⟩
    have hw2 : w^2 = n-z^2 := by
      rcases hw with rfl | rfl <;> simpa using Real.sq_sqrt hd
    have hu' := (eq_div_iff hn).mp hu
    have hv' := (eq_div_iff hn).mp hv
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      calc
        n^2 * (u^2+v^2) = (u*n)^2+(v*n)^2 := by ring
        _ = n^2 * 1 := by rw [hu', hv']; dsimp [n] at hw2 ⊢; linear_combination (x^2+y^2)*hw2
    · apply mul_left_cancel₀ hn
      change n * (x*u+y*v+z) = n*0
      dsimp [n] at hu' hv' ⊢
      linear_combination x*hu' + y*hv'
  · rintro ⟨hu, hz⟩
    let w := x*v-y*u
    have hw : w^2 = n-z^2 := by
      dsimp [w, n]
      linear_combination (x^2+y^2)*hu - (x*u+y*v-z)*hz
    have hd : 0 ≤ n-z^2 := hw ▸ sq_nonneg w
    have habs : |w| = √(n-z^2) := by rw [← hw, Real.sqrt_sq_eq_abs]
    refine ⟨hd, w, ?_, (eq_div_iff hn).mpr ?_, (eq_div_iff hn).mpr ?_⟩
    · rcases le_or_gt 0 w with h | h
      · exact Or.inl (by simpa [abs_of_nonneg h] using habs)
      · exact Or.inr (by rw [abs_of_neg h] at habs; linarith)
    · dsimp [n, w]; linear_combination x*hz
    · dsimp [n, w]; linear_combination y*hz

lemma scale_iff (d k t : ℝ) : scales d k t ↔ t*d = k := by
  by_cases hd : d = 0
  · simp [scales, hd, eq_comm]
  · simp [scales, hd, eq_div_iff hd]

def cone (p a : Disc) : Prop :=
  (p.x-a.x)^2+(p.y-a.y)^2 = (p.r-a.r)^2 ∧ p.r ≠ a.r

lemma through_cone (a b : Disc) (u v t : ℝ) (hu : u^2+v^2 = 1) :
    cone (through a u v t) b ↔ t * valueAt (polar a b) u v = powerDiff a b ∧
      a.r+t ≠ b.r := by
  simp only [cone, through]
  apply and_congr_left
  intro _
  unfold valueAt polar powerDiff
  constructor <;> intro h
  · linear_combination t^2*hu - h
  · linear_combination t^2*hu - h

lemma construct_iff (a b c p : Disc) :
    construct a b c p ↔ cone p a ∧ cone p b ∧ cone p c := by
  constructor
  · rintro ⟨u, v, t, hd, hb, hc, ht, hrb, hrc, rfl⟩
    have hu : u^2+v^2 = 1 := by
      unfold directions at hd
      split at hd
      · exact ((section_iff _ _ _).mp hd.1).1
      · exact ((section_iff _ _ _).mp hd).1
    refine ⟨?_, (through_cone _ _ _ _ _ hu).mpr ⟨(scale_iff _ _ _).mp hb, hrb⟩,
      (through_cone _ _ _ _ _ hu).mpr ⟨(scale_iff _ _ _).mp hc, hrc⟩⟩
    unfold cone through
    constructor
    · linear_combination t^2*hu
    · intro h; apply ht; linarith
  · rintro ⟨⟨ha, hra⟩, hb, hc⟩
    let t := p.r-a.r
    have ht : t ≠ 0 := sub_ne_zero.mpr hra
    let u := (p.x-a.x)/t
    let v := (p.y-a.y)/t
    have hp : p = through a u v t := by
      rcases p with ⟨px, py, pr⟩
      simp only [through, Disc.mk.injEq]
      dsimp [u, v, t]
      constructor
      · rw [mul_div_cancel₀ _ ht]; ring
      · constructor
        · rw [mul_div_cancel₀ _ ht]; ring
        · ring
    have hu : u^2+v^2 = 1 := by
      dsimp [u, v]
      field_simp [ht]
      simpa [t] using ha
    have hb' := (through_cone a b u v t hu).mp (hp ▸ hb)
    have hc' := (through_cone a c u v t hu).mp (hp ▸ hc)
    refine ⟨u, v, t, ?_, (scale_iff _ _ _).mpr hb'.1,
      (scale_iff _ _ _).mpr hc'.1, ht, hb'.2, hc'.2, hp⟩
    unfold directions
    split
    · rename_i hz
      exact ⟨(section_iff _ _ _).mpr ⟨hu, (mul_eq_zero.mp (hb'.1.trans hz.1)).resolve_left ht⟩,
        (section_iff _ _ _).mpr ⟨hu, (mul_eq_zero.mp (hc'.1.trans hz.2)).resolve_left ht⟩⟩
    · refine (section_iff _ _ _).mpr ⟨hu, mul_left_cancel₀ ht (c := 0) ?_⟩
      rw [mul_zero]
      simp only [valueAt, eliminate] at *
      linear_combination powerDiff a c * hb'.1 - powerDiff a b * hc'.1

lemma touch_iff (p a : Disc) (hp : 0 < p.r) (ha : 0 < a.r) :
    touches p a ↔ ∃ s : Bool, cone p (orient a s) := by
  let d := (p.x-a.x)^2+(p.y-a.y)^2
  have hd : 0 ≤ d := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have aux (r : ℝ) : (0 < √d ∧ √d = |p.r-r|) ↔ d = (p.r-r)^2 ∧ p.r ≠ r := by
    constructor
    · rintro ⟨h, he⟩
      exact ⟨by rw [← Real.sq_sqrt hd, he, sq_abs],
        fun hr => by simp [hr] at he; linarith⟩
    · rintro ⟨he, hn⟩
      have h : √d = |p.r-r| := by rw [he, Real.sqrt_sq_eq_abs]
      exact ⟨h ▸ abs_pos.mpr (sub_ne_zero.mpr hn), h⟩
  simp only [Bool.exists_bool, cone, orient, Bool.false_eq_true, Bool.true_eq,
    if_false, if_true]
  change (0 < √d ∧ (√d = p.r+a.r ∨ √d = |p.r-a.r|)) ↔
    (d = (p.r - -a.r)^2 ∧ p.r ≠ -a.r) ∨ (d = (p.r-a.r)^2 ∧ p.r ≠ a.r)
  rw [← aux (-a.r), ← aux a.r, sub_neg_eq_add, abs_of_pos (add_pos hp ha), and_or_left]

lemma triple (a b c : Disc) (ha : 0 < a.r) (hb : 0 < b.r) (hc : 0 < c.r) :
    {p : Disc | 0 < p.r ∧ touches p a ∧ touches p b ∧ touches p c} = answers a b c := by
  ext p
  change (0 < p.r ∧ touches p a ∧ touches p b ∧ touches p c) ↔
    0 < p.r ∧ ∃ i j k : Bool, construct (orient a i) (orient b j) (orient c k) p
  constructor
  · rintro ⟨hp, hpa, hpb, hpc⟩
    obtain ⟨i, hi⟩ := (touch_iff p a hp ha).mp hpa
    obtain ⟨j, hj⟩ := (touch_iff p b hp hb).mp hpb
    obtain ⟨k, hk⟩ := (touch_iff p c hp hc).mp hpc
    exact ⟨hp, i, j, k, (construct_iff _ _ _ _).mpr ⟨hi, hj, hk⟩⟩
  · rintro ⟨hp, i, j, k, h⟩
    obtain ⟨hi, hj, hk⟩ := (construct_iff _ _ _ _).mp h
    exact ⟨hp, (touch_iff p a hp ha).mpr ⟨i, hi⟩,
      (touch_iff p b hp hb).mpr ⟨j, hj⟩, (touch_iff p c hp hc).mpr ⟨k, hk⟩⟩

end OMA.P_mo_244475

theorem OMA.solution : type_of% @OMA.S_mo_244475.main := by
  constructor
  · intro a b ha hb
    simpa only [and_self] using OMA.P_mo_244475.triple a b b ha hb hb
  · exact OMA.P_mo_244475.triple
