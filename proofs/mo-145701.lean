import OMAStatements.S_mo_145701

open OMA.S_mo_145701

namespace OMA.P_mo_145701

def good (d x y : ℤ) : Prop :=
  x*x - d*(y*y) = 1 ∨ x*x - d*(y*y) = -1

lemma unit_good {d : ℤ} (z : Zsqrtd d) : IsUnit z ↔ good d z.re z.im := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  simp only [good, Zsqrtd.norm_def, mul_assoc]

lemma abs_good {d x y : ℤ} (h : good d x y) : good d |x| |y| := by
  simpa [good] using h

lemma re_pos {d x y : ℤ} (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 2 ≤ y)
    (h : good d x y) : 2 ≤ x := by
  have hyy : 4 ≤ y*y := by nlinarith
  have hdy : 8 ≤ d*(y*y) := by
    calc
      8 = 2 * 4 := by norm_num
      _ ≤ d * (y*y) := mul_le_mul hd hyy (by norm_num) (by omega)
  by_contra hn
  have : x ≤ 1 := by omega
  have hxx : x*x ≤ 1 := by nlinarith
  rcases h with h | h <;> linarith

lemma descend {d a m x y : ℤ} (ha : good d a m) (hb : good d x y)
    (ha2 : 2 ≤ a) (hx : 0 < x) (hm : 0 < m) (hy : m ≤ y) :
    |a*y-m*x| < y := by
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have hm2 : m*m ≤ y*y := mul_le_mul hy hy hm.le hy0.le
  have he : (a*y-m*x)*(a*y+m*x) =
      (a*a-d*(m*m))*(y*y) - (x*x-d*(y*y))*(m*m) := by ring
  have hbound : |(a*y-m*x)*(a*y+m*x)| ≤ 2*(y*y) := by
    rw [he]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rw [ha, hb, abs_le] <;> constructor <;> nlinarith
  have hsum : 2*y < a*y+m*x := by
    have h1 := mul_le_mul_of_nonneg_right ha2 hy0.le
    have h2 := mul_pos hm hx
    linarith
  rw [abs_mul, abs_of_pos (show 0 < a*y+m*x by linarith)] at hbound
  by_contra hn
  have h1 := mul_le_mul_of_nonneg_right (le_of_not_gt hn)
    (show 0 ≤ a*y+m*x by linarith)
  have h2 := mul_lt_mul_of_pos_left hsum hy0
  nlinarith

lemma common_divisor {d : ℤ} (hd : 2 ≤ d)
    (hno : ¬ ∃ x : ℤ, d = x ^ 2 + 1 ∨ d = x ^ 2 - 1) :
    ∃ m : ℤ, ¬ m ∣ 1 ∧ ∀ z : Zsqrtd d, IsUnit z → m ∣ z.im := by
  classical
  let P : ℤ → Prop := fun y => 0 < y ∧ ∃ x : ℤ, 0 ≤ x ∧ good d x y
  by_cases hex : ∃ y, P y
  · obtain ⟨m, ⟨hm, a, ha0, ha⟩, hmin⟩ :=
      Int.exists_least_of_bdd (P := P) ⟨0, fun y h => h.1.le⟩ hex
    have hm2 : 2 ≤ m := by
      by_contra hh
      have h : m = 1 := by omega
      subst m
      apply hno
      exact ⟨a, by rcases ha with ha | ha <;> [right; left] <;> nlinarith⟩
    have ha2 := re_pos hd ha0 hm2 ha
    refine ⟨m, fun h => by have := Int.le_abs_of_dvd (by norm_num : (1 : ℤ) ≠ 0) h; norm_num at this; omega, ?_⟩
    let Q : ℤ → Prop := fun y => P y ∧ ¬ m ∣ y
    have hq : ¬ ∃ y, Q y := by
      intro h
      obtain ⟨y, ⟨⟨hy, x, hx0, hb⟩, hnd⟩, hleast⟩ :=
        Int.exists_least_of_bdd (P := Q) ⟨0, fun y h => h.1.1.le⟩ h
      have hmy := hmin y ⟨hy, x, hx0, hb⟩
      have hx2 := re_pos hd hx0 (hm2.trans hmy) hb
      let t := a*y-m*x
      have ht : |t| < y := descend ha hb ha2 (by omega) hm hmy
      have hc : good d (a*x-d*m*y) t := by
        have he : (a*x-d*m*y)*(a*x-d*m*y)-d*(t*t) =
            (a*a-d*(m*m))*(x*x-d*(y*y)) := by dsimp [t]; ring
        unfold good
        rw [he]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] <;> norm_num
      have hdiv : m ∣ t := by
        by_contra hn
        have hne : t ≠ 0 := fun h => hn (h ▸ dvd_zero m)
        have hp : P |t| := ⟨abs_pos.mpr hne, _, abs_nonneg _, abs_good hc⟩
        have hh := hleast |t| ⟨hp, fun h => hn ((dvd_abs _ _).mp h)⟩
        omega
      have h1 : m ∣ a*y := by
        have hh := dvd_add hdiv (dvd_mul_right m x)
        simpa [t] using hh
      have h2 : m ∣ (a*a-d*(m*m))*y := by
        have hh : m ∣ a*(a*y) := dvd_mul_of_dvd_right h1 a
        have hh' : m ∣ d*(m*(m*y)) := dvd_mul_of_dvd_right (dvd_mul_right m (m*y)) d
        rw [show (a*a-d*(m*m))*y = a*(a*y)-d*(m*(m*y)) by ring]
        exact dvd_sub hh hh'
      apply hnd
      rcases ha with ha | ha <;> rw [ha] at h2 <;> simpa using h2
    intro z hz
    by_contra hn
    have hne : z.im ≠ 0 := fun h => hn (h ▸ dvd_zero m)
    exact hq ⟨|z.im|, ⟨abs_pos.mpr hne, _, abs_nonneg _, abs_good ((unit_good z).mp hz)⟩,
      fun h => hn ((dvd_abs _ _).mp h)⟩
  · refine ⟨0, by norm_num, fun z hz => ?_⟩
    rw [zero_dvd_iff]
    by_contra hn
    exact hex ⟨|z.im|, abs_pos.mpr hn, _, abs_nonneg _, abs_good ((unit_good z).mp hz)⟩

def divRing (d m : ℤ) : Subring (Zsqrtd d) where
  carrier := { z | m ∣ z.im }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change m ∣ (a+b).im
    rw [Zsqrtd.im_add]
    exact dvd_add ha hb
  neg_mem' := by
    intro a ha
    change m ∣ (-a).im
    rw [Zsqrtd.im_neg]
    exact dvd_neg.mpr ha
  mul_mem' := by
    intro a b ha hb
    change m ∣ (a*b).im
    rw [Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)

end OMA.P_mo_145701

open OMA.P_mo_145701

theorem OMA.solution : type_of% @OMA.S_mo_145701.main := by
  intro d hd hs
  have hd2 : 2 ≤ d := by
    by_contra hn
    have : d = 1 := by omega
    exact hs ⟨1, by simp [this]⟩
  have reject : (¬ ∃ x : ℤ, d = x ^ 2 + 1 ∨ d = x ^ 2 - 1) →
      Subring.closure {u : Zsqrtd d | IsUnit u} ≠ ⊤ ∧
      Submodule.span ℤ {u : Zsqrtd d | IsUnit u} ≠ ⊤ := by
    intro hn
    obtain ⟨m, hm, hu⟩ := common_divisor hd2 hn
    let R := divRing d m
    have hR : (Zsqrtd.sqrtd : Zsqrtd d) ∉ R := by
      change ¬ m ∣ (Zsqrtd.sqrtd : Zsqrtd d).im
      simpa using hm
    have hc : Subring.closure {u : Zsqrtd d | IsUnit u} ≤ R :=
      Subring.closure_le.mpr hu
    have hspan : Submodule.span ℤ {u : Zsqrtd d | IsUnit u} ≤ R.toAddSubgroup.toIntSubmodule :=
      Submodule.span_le.mpr hu
    exact ⟨fun h => hR (hc (h ▸ Subring.mem_top _)),
      fun h => hR (hspan (h ▸ Submodule.mem_top))⟩
  have accept : (∃ x : ℤ, d = x ^ 2 + 1 ∨ d = x ^ 2 - 1) →
      Submodule.span ℤ {u : Zsqrtd d | IsUnit u} = ⊤ := by
    rintro ⟨x,hx⟩
    let S := Submodule.span ℤ {u : Zsqrtd d | IsUnit u}
    have h1 : (1 : Zsqrtd d) ∈ S := Submodule.subset_span isUnit_one
    have hu : (⟨x,1⟩ : Zsqrtd d) ∈ S := by
      apply Submodule.subset_span
      apply (unit_good _).mpr
      change good d x 1
      rcases hx with hx | hx
      · right; nlinarith
      · left; nlinarith
    have hs : (Zsqrtd.sqrtd : Zsqrtd d) ∈ S := by
      have h := S.sub_mem hu (S.smul_mem x h1)
      convert h using 1 <;> ext <;> simp [zsmul_eq_mul]
    apply top_unique
    rintro ⟨a,b⟩ _
    have h := S.add_mem (S.smul_mem a h1) (S.smul_mem b hs)
    convert h using 1 <;> ext <;> simp [zsmul_eq_mul]
  have liftSpan : Submodule.span ℤ {u : Zsqrtd d | IsUnit u} = ⊤ →
      Subring.closure {u : Zsqrtd d | IsUnit u} = ⊤ := by
    intro h
    let R := Subring.closure {u : Zsqrtd d | IsUnit u}
    have hle : Submodule.span ℤ {u : Zsqrtd d | IsUnit u} ≤ R.toAddSubgroup.toIntSubmodule :=
      Submodule.span_le.mpr Subring.subset_closure
    rw [h] at hle
    exact top_unique fun z hz => hle Submodule.mem_top
  constructor
  · exact ⟨fun h => by_contra fun hn => (reject hn).1 h, fun h => liftSpan (accept h)⟩
  · exact ⟨fun h => by_contra fun hn => (reject hn).2 h, accept⟩
