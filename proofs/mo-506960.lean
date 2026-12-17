import OMAStatements.S_mo_506960

open OMA.S_mo_506960
open Filter

namespace OMA.MartinWalk

abbrev Z2 := Multiplicative (ℤ × ℤ)

def p (x y : ℤ) : Z2 := Multiplicative.ofAdd (x, y)
def e : Z2 := p 1 0
def w : Z2 := p (-1) 0
def n : Z2 := p 0 1
def s : Z2 := p 0 (-1)
def S : Finset Z2 := {e, w, n, s}

@[simp] lemma p_mul (a b c d : ℤ) : p a b * p c d = p (a + c) (b + d) := rfl
@[simp] lemma p_inv (a b : ℤ) : (p a b)⁻¹ = p (-a) (-b) := rfl
@[simp] lemma p_zero : p 0 0 = 1 := rfl
@[simp] lemma p_eq (a b c d : ℤ) : p a b = p c d ↔ a = c ∧ b = d := Iff.of_eq (Prod.mk.injEq _ _ _ _)

lemma sumS (f : Z2 → ℝ) : ∑ g ∈ S, f g = f e + f w + f n + f s := by
  simp [S, e, w, n, s, Finset.sum_insert, add_assoc]

noncomputable def mu (g : Z2) : ℝ :=
  if g = e ∨ g = n then 99/200 else if g = w ∨ g = s then 1/200 else 0

@[simp] lemma mu_e : mu e = 99/200 := by simp [mu]
@[simp] lemma mu_n : mu n = 99/200 := by simp [mu]
@[simp] lemma mu_w : mu w = 1/200 := by norm_num [mu, e, w, n, s]
@[simp] lemma mu_s : mu s = 1/200 := by norm_num [mu, e, w, n, s]

lemma mu_nonneg (g : Z2) : 0 ≤ mu g := by unfold mu; split_ifs <;> norm_num
lemma memS (g : Z2) : g ∈ S ↔ g = e ∨ g = w ∨ g = n ∨ g = s := by simp [S]
lemma mu_pos {g : Z2} (hg : g ∈ S) : 0 < mu g := by
  rcases (memS g).1 hg with rfl | rfl | rfl | rfl <;> norm_num
lemma mu_supp {g : Z2} (hg : g ∉ S) : mu g = 0 := by
  simp only [memS, not_or] at hg
  simp [mu, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
lemma mu_sum : ∑ g ∈ S, mu g = 1 := by rw [sumS]; norm_num
lemma one_not_mem : (1 : Z2) ∉ S := by
  simp only [memS, e, w, n, s, ← p_zero, p_eq]
  norm_num
lemma inv_mem {g : Z2} (hg : g ∈ S) : g⁻¹ ∈ S := by
  rcases (memS g).1 hg with rfl | rfl | rfl | rfl <;> norm_num [memS, e, w, n, s]

lemma power_e (a : ℤ) : e ^ a = p a 0 := by
  change Multiplicative.ofAdd (a • ((1, 0) : ℤ × ℤ)) = _
  simp [p, Prod.smul_mk]
lemma power_n (b : ℤ) : n ^ b = p 0 b := by
  change Multiplicative.ofAdd (b • ((0, 1) : ℤ × ℤ)) = _
  simp [p, Prod.smul_mk]

lemma generates : Subgroup.closure (S : Set Z2) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  change p (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2 ∈ Subgroup.closure (S : Set Z2)
  generalize (Multiplicative.toAdd g).1 = a
  generalize (Multiplicative.toAdd g).2 = b
  have he : e ∈ Subgroup.closure (S : Set Z2) := Subgroup.subset_closure ((memS e).2 (by simp))
  have hn : n ∈ Subgroup.closure (S : Set Z2) := Subgroup.subset_closure ((memS n).2 (by simp))
  have h := (Subgroup.closure (S : Set Z2)).mul_mem
    ((Subgroup.closure (S : Set Z2)).zpow_mem he a)
    ((Subgroup.closure (S : Set Z2)).zpow_mem hn b)
  simpa [power_e, power_n] using h

noncomputable abbrev P := walkProb S mu
noncomputable abbrev H (g : Z2) := ∑' k, P k g

lemma P_zero (g : Z2) : P 0 g = if g = 1 then 1 else 0 := by
  by_cases h : g = 1 <;> simp [P, walkProb, h]

lemma P_succ (k : ℕ) (g : Z2) : P (k+1) g = ∑ i ∈ S, P k (g * i⁻¹) * mu i := by
  rfl

lemma P_nonneg (k : ℕ) (g : Z2) : 0 ≤ P k g := by
  induction k generalizing g with
  | zero => simp [walkProb]; split_ifs <;> norm_num
  | succ k ih =>
    rw [P_succ]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ih _) (mu_nonneg i))

noncomputable def wt (u v : ℝ) (g : Z2) : ℝ :=
  u ^ (Multiplicative.toAdd g).1 * v ^ (Multiplicative.toAdd g).2

lemma wt_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (g : Z2) : 0 < wt u v g :=
  mul_pos (zpow_pos hu _) (zpow_pos hv _)

lemma wt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (g h : Z2) :
    wt u v (g * h) = wt u v g * wt u v h := by
  change u ^ ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1) *
    v ^ ((Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2) = _
  rw [zpow_add₀ hu.ne', zpow_add₀ hv.ne']
  unfold wt
  ring

lemma P_bound {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : 0 ≤ r)
    (hm : ∑ i ∈ S, wt u v i * mu i ≤ r) (k : ℕ) (g : Z2) :
    wt u v g * P k g ≤ r ^ k := by
  induction k generalizing g with
  | zero =>
    rw [P_zero, pow_zero]
    split_ifs with h
    · subst g; simp [wt]
    · simp
  | succ k ih =>
    rw [P_succ, Finset.mul_sum, pow_succ]
    calc
      _ ≤ ∑ i ∈ S, r ^ k * (wt u v i * mu i) := by
        apply Finset.sum_le_sum
        intro i _
        have hfact : wt u v (g * i⁻¹) * wt u v i = wt u v g := by
          rw [← wt_mul hu hv, inv_mul_cancel_right]
        rw [← hfact]
        calc
          _ = (wt u v (g * i⁻¹) * P k (g * i⁻¹)) * (wt u v i * mu i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (ih _) (mul_nonneg (wt_pos hu hv i).le (mu_nonneg i))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (pow_nonneg hr _)

lemma bounded_green {u v r : ℝ} (hu : 0 < u) (hv : 0 < v) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : ∑ i ∈ S, wt u v i * mu i ≤ r) (g : Z2) :
    Summable (fun k => P k g) ∧ wt u v g * H g ≤ (1 - r)⁻¹ := by
  have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr hr'
  have hle (k : ℕ) : P k g ≤ (wt u v g)⁻¹ * r ^ k := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (wt_pos hu hv g)).2 (by rw [mul_comm]; exact P_bound hu hv hr hm k g)
  have hsum : Summable (fun k => P k g) :=
    Summable.of_nonneg_of_le (fun k => P_nonneg k g) hle (hgeom.mul_left _)
  refine ⟨hsum, ?_⟩
  rw [← tsum_mul_left, ← tsum_geometric_of_lt_one hr hr']
  exact (hsum.mul_left _).tsum_le_tsum (fun k => P_bound hu hv hr hm k g) hgeom

lemma east_bound (g : Z2) : wt (5/3) (1/4) g * H g ≤ 40 := by
  have h := (bounded_green (u := 5/3) (v := 1/4) (r := 39/40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rw [sumS, mu_e, mu_w, mu_n, mu_s]
      norm_num [wt, e, w, n, s, p, zpow_neg]) g).2
  norm_num at h
  exact h

lemma P_summable (g : Z2) : Summable (fun k => P k g) :=
  (bounded_green (u := 5/3) (v := 1/4) (r := 39/40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rw [sumS, mu_e, mu_w, mu_n, mu_s]
      norm_num [wt, e, w, n, s, p, zpow_neg]) g).1

lemma P_rec (k : ℕ) (a b : ℤ) :
    P (k + 1) (p a b) = P k (p (a-1) b) * (99/200) +
      P k (p (a+1) b) * (1/200) + P k (p a (b-1)) * (99/200) +
      P k (p a (b+1)) * (1/200) := by
  rw [P_succ, sumS, mu_e, mu_w, mu_n, mu_s]
  simp [e, w, n, s, sub_eq_add_neg]

lemma P_east (k : ℕ) (a b : ℤ) : P k (p a b) * (99/200) ≤ P (k+1) (p (a+1) b) := by
  rw [P_rec, add_sub_cancel_right]
  have h₁ := P_nonneg k (p (a+1+1) b)
  have h₂ := P_nonneg k (p (a+1) (b-1))
  have h₃ := P_nonneg k (p (a+1) (b+1))
  linarith

lemma P_north (k : ℕ) (a b : ℤ) : P k (p a b) * (99/200) ≤ P (k+1) (p a (b+1)) := by
  rw [P_rec, add_sub_cancel_right]
  have h₁ := P_nonneg k (p (a-1) (b+1))
  have h₂ := P_nonneg k (p (a+1) (b+1))
  have h₃ := P_nonneg k (p a (b+1+1))
  linarith

lemma diagonal_lower (b : ℕ) : (7/10 : ℝ) ^ (2*b) ≤ H (p b b) := by
  have aux (j : ℕ) : (7/10 : ℝ) ^ (2*j) ≤ P (2*j) (p j j) := by
    induction j with
    | zero => simp [walkProb]
    | succ j ih =>
      push_cast
      have he := P_east (2*j) j j
      have hn := P_north (2*j) j j
      have h₁ := P_nonneg (2*j+1) (p (↑j+1+1) (↑j+1))
      have h₂ := P_nonneg (2*j+1) (p (↑j+1) (↑j+1+1))
      rw [show 2*(j+1) = (2*j+1)+1 by omega, P_rec, add_sub_cancel_right]
      have h₃ : 0 ≤ (7/10 : ℝ) ^ (2*j) := by positivity
      rw [show (2*j+1)+1 = 2*j+2 by omega, pow_add]
      have h₄ : (7/10:ℝ)^(2*j) * (49/100) ≤ (7/10:ℝ)^(2*j) * (9801/20000) :=
        mul_le_mul_of_nonneg_left (by norm_num) h₃
      norm_num
      linarith only [ih, he, hn, h₁, h₂, h₄]
  exact (aux b).trans ((P_summable _).le_tsum _ (fun j _ => P_nonneg j _))

lemma swap_P (k : ℕ) (a b : ℤ) : P k (p a b) = P k (p b a) := by
  induction k generalizing a b with
  | zero => simp only [walkProb, ← p_zero, p_eq, and_comm]
  | succ k ih =>
    rw [P_rec, P_rec, ih (a-1) b, ih (a+1) b, ih a (b-1), ih a (b+1)]
    ring

lemma swap_H (a b : ℤ) : H (p a b) = H (p b a) := by
  exact tsum_congr (fun k => swap_P k a b)

-- The ray moves east from (b,b) to (32b,b), then north to (32b,32b).
def segment (t j : ℕ) : ℕ := min (32^(j+1)) (t-32^j)

lemma segment_bounded (t : ℕ) : ∃ x, ∀ j, segment t j ≤ x :=
  ⟨t, fun _ => (min_le_right _ _).trans (Nat.sub_le ..)⟩

noncomputable def xcoord (t : ℕ) : ℕ := by
  classical
  exact Nat.find (segment_bounded t)

lemma segment_le (t j : ℕ) : segment t j ≤ xcoord t := by
  classical
  exact (Nat.find_spec (segment_bounded t)) j

lemma xcoord_le {t x : ℕ} (h : ∀ j, segment t j ≤ x) : xcoord t ≤ x := by
  classical
  exact Nat.find_min' (segment_bounded t) h
lemma coord_le (t : ℕ) : xcoord t ≤ t := xcoord_le (fun _ => (min_le_right _ _).trans (Nat.sub_le ..))

lemma coord_step (t : ℕ) : xcoord (t+1) = xcoord t ∨ xcoord (t+1) = xcoord t + 1 := by
  have h₁ : xcoord t ≤ xcoord (t+1) := xcoord_le fun j => by
    have h := segment_le (t+1) j
    unfold segment at *
    omega
  have h₂ : xcoord (t+1) ≤ xcoord t+1 := xcoord_le fun j => by
    have h := segment_le t j
    unfold segment at *
    omega
  omega

lemma coord_diag (k : ℕ) : xcoord (2*32^k) = 32^k := by
  have hp : (32:ℕ)^(k+1) = 32 * 32^k := by rw [pow_succ']
  apply le_antisymm
  · apply xcoord_le
    intro j
    unfold segment
    by_cases hj : j < k
    · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have h := Nat.pow_le_pow_right (n := 32) (by decide) (show k ≤ j by omega)
      omega
  · have h := segment_le (2*32^k) k
    unfold segment at h
    rw [hp] at h
    omega

lemma coord_east (k : ℕ) : xcoord (33*32^k) = 32*32^k := by
  have hp : (32:ℕ)^(k+1) = 32 * 32^k := by rw [pow_succ']
  apply le_antisymm
  · apply xcoord_le
    intro j
    unfold segment
    by_cases hj : j ≤ k
    · rw [← hp]
      exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have h := Nat.pow_le_pow_right (n := 32) (by decide) (show k+1 ≤ j by omega)
      rw [hp] at h
      omega
  · have h := segment_le (33*32^k) k
    unfold segment at h
    rw [hp] at h
    omega

noncomputable def ray (t : ℕ) : Z2 := p (xcoord t) ↑(t-xcoord t)

lemma ray_zero : ray 0 = 1 := by
  have h : xcoord 0 = 0 := Nat.eq_zero_of_le_zero (coord_le 0)
  simp [ray, h]

lemma ray_step (t : ℕ) : ray (t+1) = ray t * e ∨ ray (t+1) = ray t * n := by
  rcases coord_step t with h | h <;> have ht := coord_le t
  · right
    simp only [ray, h, n, p_mul, add_zero, p_eq, true_and]
    omega
  · left
    simp only [ray, h, e, p_mul, add_zero, p_eq, Nat.cast_add, Nat.cast_one, true_and]
    omega

lemma ray_diag (k : ℕ) : ray (2*32^k) = p ↑(32^k : ℕ) ↑(32^k : ℕ) := by
  simp only [ray, coord_diag, p_eq, true_and]
  omega

lemma ray_east (k : ℕ) : ray (33*32^k) = p ↑(32*32^k : ℕ) ↑(32^k : ℕ) := by
  simp only [ray, coord_east, p_eq, true_and]
  omega

def height (g : Z2) : ℤ := (Multiplicative.toAdd g).1 + (Multiplicative.toAdd g).2

lemma height_mul (g h : Z2) : height (g*h) = height g + height h := by
  change _ + _ + (_ + _) = _
  unfold height
  ring

lemma height_ray (t : ℕ) : height (ray t) = t := by
  change (xcoord t : ℤ) + ((t-xcoord t : ℕ) : ℤ) = t
  have := coord_le t
  omega

lemma height_step {g : Z2} (h : g ∈ S) : -(1:ℤ) ≤ height g ∧ height g ≤ 1 := by
  rcases (memS g).1 h with rfl | rfl | rfl | rfl <;> norm_num [height, e, w, n, s, p]

lemma height_word (xs : List Z2) (h : ∀ g ∈ xs, g ∈ S) :
    -(xs.length : ℤ) ≤ height xs.prod ∧ height xs.prod ≤ xs.length := by
  induction xs with
  | nil => norm_num [height, List.prod_nil]
  | cons g xs ih =>
    have h₁ := height_step (h g (by simp))
    have h₂ := ih (fun a ha => h a (by simp [ha]))
    simp only [List.prod_cons, height_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma ray_words (a k : ℕ) :
    (∃ xs : List Z2, xs.length = k ∧ (∀ g ∈ xs, g ∈ S) ∧ ray a * xs.prod = ray (a+k)) ∧
    (∃ xs : List Z2, xs.length = k ∧ (∀ g ∈ xs, g ∈ S) ∧ ray (a+k) * xs.prod = ray a) := by
  induction k with
  | zero => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | succ k ih =>
    obtain ⟨⟨xs, hxs, hsx, hprod⟩, ⟨ys, hys, hsy, hprod'⟩⟩ := ih
    have ht : ∃ g ∈ S, ray (a+k+1) = ray (a+k) * g := by
      rcases ray_step (a+k) with h | h
      · exact ⟨e, (memS e).2 (by simp), h⟩
      · exact ⟨n, (memS n).2 (by simp), h⟩
    obtain ⟨g, hg, hstep⟩ := ht
    constructor
    · refine ⟨xs ++ [g], by simp [hxs], ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hsx z hz
        · exact hg
      · simpa only [← Nat.add_assoc, List.prod_append, List.prod_cons, List.prod_nil,
          mul_one, ← mul_assoc, hprod] using hstep.symm
    · refine ⟨g⁻¹ :: ys, by simp [hys], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact inv_mem hg
        · exact hsy z hz
      · rw [show a+(k+1) = a+k+1 by omega, List.prod_cons, hstep, ← mul_assoc, mul_inv_cancel_right, hprod']

lemma ray_geodesic : IsGeodesicRay S ray := by
  refine ⟨ray_zero, ?_⟩
  intro a b
  have hw : ∃ xs : List Z2, xs.length = Nat.dist a b ∧ (∀ g ∈ xs, g ∈ S) ∧
      ray a * xs.prod = ray b := by
    rcases le_total a b with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show Nat.dist a (a+k) = k by unfold Nat.dist; omega]
      exact (ray_words a k).1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show Nat.dist (b+k) b = k by unfold Nat.dist; omega]
      exact (ray_words b k).2
  let W : Set ℕ := {j | ∃ xs : List Z2, xs.length = j ∧ (∀ g ∈ xs, g ∈ S) ∧
    ray a * xs.prod = ray b}
  change sInf W = Nat.dist a b
  have hd : Nat.dist a b ∈ W := hw
  apply le_antisymm (Nat.sInf_le hd)
  refine le_csInf (s := W) ⟨_, hd⟩ ?_
  intro j hj
  change ∃ xs : List Z2, xs.length = j ∧ (∀ g ∈ xs, g ∈ S) ∧ ray a * xs.prod = ray b at hj
  obtain ⟨xs, hxs, hmem, hprod⟩ := hj
  have h := congrArg height hprod
  rw [height_mul, height_ray, height_ray] at h
  have h' := height_word xs hmem
  rw [hxs] at h'
  unfold Nat.dist
  omega

lemma H_ray_pos (t : ℕ) : 0 < H (ray t) := by
  have hP (j : ℕ) : 0 < P j (ray j) := by
    induction j with
    | zero => simp [ray_zero, walkProb]
    | succ j ih =>
      rcases ray_step j with h | h
      · rw [h]
        apply lt_of_lt_of_le (mul_pos ih (show (0:ℝ) < 99/200 by norm_num))
        simpa [ray, e] using P_east j (xcoord j) ↑(j-xcoord j)
      · rw [h]
        apply lt_of_lt_of_le (mul_pos ih (show (0:ℝ) < 99/200 by norm_num))
        simpa [ray, n] using P_north j (xcoord j) ↑(j-xcoord j)
  exact (hP t).trans_le ((P_summable _).le_tsum _ (fun j _ => P_nonneg j _))

lemma ray_east_upper (k : ℕ) : H (ray (33*32^k)) ≤ 40 * (2/3 : ℝ)^(33*32^k) := by
  rw [ray_east]
  have h := east_bound (p ↑(32*32^k : ℕ) ↑(32^k : ℕ))
  change (5/3:ℝ) ^ (↑(32*32^k : ℕ) : ℤ) * (1/4:ℝ) ^ (↑(32^k : ℕ) : ℤ) * _ ≤ 40 at h
  simp only [zpow_natCast, pow_mul, ← mul_pow] at h ⊢
  have hc : ((3/2:ℝ)^33) ^ (32^k : ℕ) ≤ (((5/3:ℝ)^32) * (1/4)) ^ (32^k : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hpos : 0 < H (p ↑(32*32^k : ℕ) ↑(32^k : ℕ)) := ray_east k ▸ H_ray_pos _
  have h1 := (mul_le_mul_of_nonneg_right hc hpos.le).trans h
  rw [← pow_mul] at h1
  rw [← pow_mul]
  have hr : (3/2:ℝ)⁻¹ = 2/3 := by norm_num
  rw [← hr, inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h1)

noncomputable abbrev K (g : Z2) (t : ℕ) := martinKernel S mu g (ray t)

lemma step_kernel {g : Z2} {t : ℕ} (h : ray (t+1) = ray t * g) :
    K g (t+1) = H (ray t) / H (ray (t+1)) := by
  have hh : g⁻¹ * ray (t+1) = ray t := by
    rw [h, mul_left_comm, inv_mul_cancel, mul_one]
  simp [martinKernel, greenFun, hh]

lemma diag_kernel (k : ℕ) : K e (2*32^k) = K n (2*32^k) := by
  change H (e⁻¹ * ray _) / H ((1 : Z2)⁻¹ * ray _) =
    H (n⁻¹ * ray _) / H ((1 : Z2)⁻¹ * ray _)
  rw [ray_diag]
  apply congrArg (fun z : ℝ => z / _)
  simp only [e, n, p_inv, p_mul, neg_zero, zero_add]
  exact swap_H _ _

lemma index_tendsto {c : ℕ} (hc : 0 < c) : Tendsto (fun k : ℕ => c*32^k) atTop atTop := by
  have h (k : ℕ) : k ≤ 32^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : (0:ℕ) < 32^k := by positivity
      rw [pow_succ]
      omega
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  exact hk.trans ((h k).trans (by
    have hc' : 1 ≤ c := hc
    simpa using Nat.mul_le_mul_right (32^k) hc'))

noncomputable def A (q : ℝ) (t : ℕ) : ℝ := H (ray t) * q^t

lemma A_step (q : ℝ) (t : ℕ) : A q (t+1) = (q * H (ray (t+1))) * q^t := by
  simp only [A, pow_succ]
  ring

lemma small_step {q : ℝ} (hq : 0 < q) {g : Z2} {t : ℕ}
    (h : ray (t+1) = ray t * g) (hk : K g (t+1) < q) : A q t ≤ A q (t+1) := by
  rw [step_kernel h] at hk
  rw [A_step]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (H_ray_pos _)).1 hk).le (pow_nonneg hq.le _)

lemma big_step {q : ℝ} (hq : 0 < q) {g : Z2} {t : ℕ}
    (h : ray (t+1) = ray t * g) (hk : q < K g (t+1)) : A q (t+1) ≤ A q t := by
  rw [step_kernel h] at hk
  rw [A_step]
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ (H_ray_pos _)).1 hk).le (pow_nonneg hq.le _)

lemma east_scaled (k : ℕ) : A (29/20) (33*32^k) ≤ 40 * (29/30:ℝ)^(33*32^k) := by
  unfold A
  calc
    _ ≤ (40 * (2/3:ℝ)^(33*32^k)) * (29/20)^(33*32^k) :=
      mul_le_mul_of_nonneg_right (ray_east_upper k) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

lemma diagonal_scaled (k : ℕ) : (126/125:ℝ)^(2*32^k) ≤ A (36/25) (2*32^k) := by
  unfold A
  calc
    _ = (7/10:ℝ)^(2*32^k) * (36/25:ℝ)^(2*32^k) := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [ray_diag]; exact diagonal_lower _) (by positivity)

lemma impossible (r : ℝ) (he : Tendsto (K e) atTop (nhds r))
    (hn : Tendsto (K n) atTop (nhds r)) : False := by
  by_cases hr : r < 29/20
  · obtain ⟨N,hN⟩ := eventually_atTop.1
      ((he.eventually (Iio_mem_nhds hr)).and (hn.eventually (Iio_mem_nhds hr)))
    have hmono (i : ℕ) (hi : N ≤ i) : A (29/20) N ≤ A (29/20) i := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have hh := hN (i+1) (by omega)
        rcases ray_step i with h | h
        · exact ih.trans (small_step (by norm_num) h hh.1)
        · exact ih.trans (small_step (by norm_num) h hh.2)
    have hpos : 0 < A (29/20) N := mul_pos (H_ray_pos _) (by positivity)
    have hlim : Tendsto (fun k : ℕ => 40 * (29/30:ℝ)^(33*32^k)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds (x := (40:ℝ)) |>.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 29/30) (by norm_num)).comp
          (index_tendsto (c := 33) (by decide)))
    have hev := (hlim.eventually (Iio_mem_nhds hpos)).and
      ((index_tendsto (c := 33) (by decide)).eventually (eventually_ge_atTop N))
    obtain ⟨k, hk, hkN⟩ := hev.exists
    exact (not_lt_of_ge ((hmono _ hkN).trans (east_scaled k))) hk
  · have hr' : (36/25:ℝ) < r := lt_of_lt_of_le (by norm_num) (le_of_not_gt hr)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((he.eventually (Ioi_mem_nhds hr')).and (hn.eventually (Ioi_mem_nhds hr')))
    have hmono (i : ℕ) (hi : N ≤ i) : A (36/25) i ≤ A (36/25) N := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have hh := hN (i+1) (by omega)
        rcases ray_step i with h | h
        · exact (big_step (by norm_num) h hh.1).trans ih
        · exact (big_step (by norm_num) h hh.2).trans ih
    have hlim : Tendsto (fun k : ℕ => (126/125:ℝ)^(2*32^k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 126/125)).comp
        (index_tendsto (c := 2) (by decide))
    have hev := (hlim.eventually (eventually_gt_atTop (A (36/25) N))).and
      ((index_tendsto (c := 2) (by decide)).eventually (eventually_ge_atTop N))
    obtain ⟨k, hk, hkN⟩ := hev.exists
    exact (not_lt_of_ge ((diagonal_scaled k).trans (hmono _ hkN))) hk

end OMA.MartinWalk

open OMA.MartinWalk in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506960.main) := by
  intro hall
  have h := hall Z2 S one_not_mem (fun _ => inv_mem) generates mu
    (fun _ => mu_pos) (fun _ => mu_supp) mu_sum P_summable ray ray_geodesic
  obtain ⟨r, he⟩ := h e
  obtain ⟨r', hn⟩ := h n
  have hindex := index_tendsto (c := 2) (by decide)
  have he' := he.comp hindex
  have hn' := hn.comp hindex
  have hfun : (K e ∘ (fun k : ℕ => 2*32^k)) = K n ∘ (fun k : ℕ => 2*32^k) := funext diag_kernel
  change Tendsto (K e ∘ (fun k : ℕ => 2*32^k)) atTop (nhds r) at he'
  rw [hfun] at he'
  have hr : r = r' := tendsto_nhds_unique he' hn'
  subst r'
  exact impossible r he hn
