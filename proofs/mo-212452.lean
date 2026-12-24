import OMAStatements.S_mo_212452
import Mathlib

-- Problem: Gromov's compactness theorem for manifolds with boundary
-- Upstream: formal-conjectures statements/mo-212452.lean:0 (declaration OMA.S_mo_212452.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Disproof: thin slabs T^2 x [0, eps] with metric ds^2 + P(s) (dy^2 + Q(y) dx^2), Ric >= 0, II = -1.

section
open Filter GromovHausdorff Topology

namespace M212
noncomputable section

/-- points of a space close to `Y` for the Gromov-Hausdorff distance transfer to `Y` with distortion `< 2δ` -/
lemma transfer {A Y : GHSpace} {δ : ℝ} (h : dist A Y < δ) {n : ℕ} {q : Fin n → A.Rep}
    (hq : ∀ i j, i ≠ j → 2 ≤ dist (q i) (q j)) :
    ∃ y : Fin n → Y.Rep, ∀ i j, i ≠ j → 2 - 2 * δ < dist (y i) (y j) := by
  have hd : dist A Y = ghDist A.Rep Y.Rep := dist_ghDist A Y
  obtain ⟨Φ, Ψ, hΦ, hΨ, hH⟩ := ghDist_eq_hausdorffDist A.Rep Y.Rep
  rw [hd, hH] at h
  have fin : Metric.hausdorffEDist (Set.range Φ) (Set.range Ψ) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty _) (Set.range_nonempty _)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have key : ∀ i, ∃ y : Y.Rep, dist (Φ (q i)) (Ψ y) < δ := by
    intro i
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_range_self (q i)) h fin
    exact ⟨y, hy⟩
  choose y hy using key
  refine ⟨y, fun i j hij => ?_⟩
  have h1 := hy i
  have h2 := hy j
  have h3 := hq i j hij
  rw [← hΦ.dist_eq] at h3
  rw [← hΨ.dist_eq]
  have := dist_triangle4 (Φ (q i)) (Ψ (y i)) (Ψ (y j)) (Φ (q j))
  rw [dist_comm (Ψ (y j))] at this
  linarith

/-- a sequence of spaces with `n` points `2`-separated in the `n`-th one has no convergent subsequence -/
theorem no_limit (A : ℕ → GHSpace) (q : ∀ n, Fin n → (A n).Rep)
    (hq : ∀ n i j, i ≠ j → 2 ≤ dist (q n i) (q n j)) :
    ¬ ∃ (f : ℕ → ℕ) (Y : GHSpace), StrictMono f ∧ Tendsto (A ∘ f) atTop (𝓝 Y) := by
  rintro ⟨f, Y, hf, hY⟩
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_univ (X := Y.Rep)).finite_cover_balls (e := 1/2) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hY) (1/4) (by norm_num)
  set k := max N (ht.toFinset.card + 1) with hk
  have hk1 : ht.toFinset.card < f k :=
    lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_right N _)) (hf.id_le k)
  obtain ⟨y, hy⟩ := transfer (hN k (le_max_left _ _)) (hq (f k))
  have hc : ∀ i, ∃ c ∈ ht.toFinset, dist (y i) c < 1/2 := by
    intro i
    have := hcov (Set.mem_univ (y i))
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨c, hc, hd⟩ := this
    exact ⟨c, by simpa using hc, hd⟩
  choose c hc hd using hc
  obtain ⟨i, -, j, -, hij, hcc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (f k)))) (t := ht.toFinset) (by simpa using hk1) (f := c)
    (fun i _ => hc i)
  have h1 := hy i j hij
  have h2 := hd i
  have h3 := hd j
  rw [hcc] at h2
  have := dist_triangle_right (y i) (y j) (c j)
  linarith

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section

lemma D_congr {s : Set (E 3)} {u w : E 3 → ℝ} (h : ∀ y ∈ s, u y = w y) {z : E 3} (hz : z ∈ s)
    (i : Fin 3) : D s i u z = D s i w z := by
  unfold D
  rw [fderivWithin_congr (fun y hy => h y hy) (h z hz)]

lemma D_mul01 {s : Set (E 3)} {z : E 3} (hs : UniqueDiffWithinAt ℝ s z) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' (z 0)) (hg : HasDerivAt g g' (z 1)) (i : Fin 3) :
    D s i (fun w => f (w 0) * g (w 1)) z =
      if i = 0 then f' * g (z 1) else if i = 1 then f (z 0) * g' else 0 := by
  have h0 : HasFDerivAt (fun w : E 3 => w 0) (EuclideanSpace.proj (0 : Fin 3) : E 3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (0 : Fin 3) : E 3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun w : E 3 => w 1) (EuclideanSpace.proj (1 : Fin 3) : E 3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (1 : Fin 3) : E 3 →L[ℝ] ℝ).hasFDerivAt
  have hf' := hf.comp_hasFDerivAt z h0
  have hg' := hg.comp_hasFDerivAt z h1
  have H := hf'.mul hg'
  unfold D
  have H2 := H.hasFDerivWithinAt.fderivWithin hs
  simp only [Function.comp_def] at H2
  have : (fun w : E 3 => f (w 0) * g (w 1)) = ((fun x : E 3 => f (x.ofLp 0)) * fun x => g (x.ofLp 1)) := rfl
  rw [this, H2]
  fin_cases i <;> simp [axis, mul_comm]

lemma D_const {s : Set (E 3)} {z : E 3} (c : ℝ) (i : Fin 3) :
    D s i (fun _ => c) z = 0 := by
  unfold D; simp

lemma D_0 {s : Set (E 3)} {z : E 3} (hs : UniqueDiffWithinAt ℝ s z) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' (z 0)) (i : Fin 3) :
    D s i (fun w => f (w 0)) z = if i = 0 then f' else 0 := by
  have := D_mul01 hs hf (hasDerivAt_const (z 1) (1:ℝ)) i
  simpa using this

lemma D_1 {s : Set (E 3)} {z : E 3} (hs : UniqueDiffWithinAt ℝ s z) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (z 1)) (i : Fin 3) :
    D s i (fun w => g (w 1)) z = if i = 1 then g' else 0 := by
  have := D_mul01 hs (hasDerivAt_const (z 0) (1:ℝ)) hg i
  fin_cases i <;> simpa using this

/-- the model metric in coordinates -/
def mod (P Q : ℝ → ℝ) (z : E 3) : Mat 3 :=
  !![1, 0, 0; 0, P (z 0), 0; 0, 0, P (z 0) * Q (z 1)]

/-- its Christoffel symbols -/
def Gam (P P1 Q Q1 : ℝ → ℝ) (k : Fin 3) (z : E 3) : Mat 3 :=
  ![!![0, 0, 0; 0, -1/2 * P1 (z 0), 0; 0, 0, -1/2 * P1 (z 0) * Q (z 1)],
     !![0, P1 (z 0) / (2 * P (z 0)), 0; P1 (z 0) / (2 * P (z 0)), 0, 0; 0, 0, -1/2 * Q1 (z 1)],
     !![0, 0, P1 (z 0) / (2 * P (z 0)); 0, 0, Q1 (z 1) / (2 * Q (z 1));
        P1 (z 0) / (2 * P (z 0)), Q1 (z 1) / (2 * Q (z 1)), 0]] k

lemma mod_inv {P Q : ℝ → ℝ} {z : E 3} (hP : P (z 0) ≠ 0) (hQ : Q (z 1) ≠ 0) :
    (mod P Q z)⁻¹ = !![1, 0, 0; 0, (P (z 0))⁻¹, 0; 0, 0, (P (z 0) * Q (z 1))⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mod, Matrix.mul_apply, Fin.sum_univ_three, hP] <;> field_simp

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section
variable {s : Set (E 3)} {a : E 3 → Mat 3} {P P1 P2 Q Q1 Q2 : ℝ → ℝ}

/-- entries of `mod` are products `F (z 0) * G (z 1)` -/
def FF (P : ℝ → ℝ) (j l : Fin 3) (t : ℝ) : ℝ := if j = l then (if j = 0 then 1 else P t) else 0
def GG (Q : ℝ → ℝ) (j l : Fin 3) (t : ℝ) : ℝ := if j = l ∧ j = 2 then Q t else 1

lemma mod_FG (z : E 3) (j l : Fin 3) : mod P Q z j l = FF P j l (z 0) * GG Q j l (z 1) := by
  fin_cases j <;> fin_cases l <;> simp [mod, FF, GG]

lemma FF_der (hP : ∀ t, HasDerivAt P (P1 t) t) (j l : Fin 3) (t : ℝ) :
    HasDerivAt (FF P j l) (if j = l ∧ j ≠ 0 then P1 t else 0) t := by
  rcases eq_or_ne j l with rfl | h
  · rcases eq_or_ne j 0 with rfl | h0
    · have : FF P 0 0 = fun _ => 1 := by funext u; simp [FF]
      rw [this]; simpa using hasDerivAt_const t (1:ℝ)
    · have : FF P j j = P := by funext u; simp [FF, h0]
      rw [this]; simpa [h0] using hP t
  · have : FF P j l = fun _ => 0 := by funext u; simp [FF, h]
    rw [this]; simpa [h] using hasDerivAt_const t (0:ℝ)

lemma GG_der (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (j l : Fin 3) (t : ℝ) :
    HasDerivAt (GG Q j l) (if j = l ∧ j = 2 then Q1 t else 0) t := by
  by_cases h : j = l ∧ j = 2
  · have : GG Q j l = Q := by funext u; simp only [GG, if_pos h]
    rw [this, if_pos h]; exact hQ t
  · have : GG Q j l = fun _ => 1 := by funext u; simp only [GG, if_neg h]
    rw [this, if_neg h]; exact hasDerivAt_const t (1:ℝ)

lemma Dmod (hs : UniqueDiffOn ℝ s) (hP : ∀ t, HasDerivAt P (P1 t) t)
    (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (ha : ∀ z ∈ s, a z = mod P Q z) {z : E 3} (hz : z ∈ s)
    (i j l : Fin 3) : D s i (fun y => a y j l) z =
      if i = 0 then (if j = l ∧ j ≠ 0 then P1 (z 0) else 0) * GG Q j l (z 1)
      else if i = 1 then FF P j l (z 0) * (if j = l ∧ j = 2 then Q1 (z 1) else 0) else 0 := by
  rw [D_congr (w := fun y => FF P j l (y 0) * GG Q j l (y 1))
    (fun y hy => by rw [ha y hy, mod_FG]) hz]
  exact D_mul01 (hs z hz) (FF_der hP j l (z 0)) (GG_der hQ j l (z 1)) i

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section
variable {s : Set (E 3)} {a : E 3 → Mat 3} {P P1 P2 Q Q1 Q2 : ℝ → ℝ}

lemma Gam_eq (hs : UniqueDiffOn ℝ s) (hP : ∀ t, HasDerivAt P (P1 t) t)
    (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (Ppos : ∀ z ∈ s, 0 < P (z 0)) (Qpos : ∀ t, 0 < Q t)
    (ha : ∀ z ∈ s, a z = mod P Q z) {z : E 3} (hz : z ∈ s) (k i j : Fin 3) :
    Γ s a k i j z = Gam P P1 Q Q1 k z i j := by
  have hp := (Ppos z hz).ne'
  have hq := (Qpos (z 1)).ne'
  unfold Γ
  simp only [Dmod hs hP hQ ha hz, Fin.sum_univ_three]
  rw [ha z hz, mod_inv hp hq]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Gam, FF, GG] <;> field_simp

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section
variable {s : Set (E 3)} {a : E 3 → Mat 3} {P P1 P2 Q Q1 Q2 : ℝ → ℝ}

/-- values of the derivatives of the Christoffel symbols -/
def DG (p p1 p2 q q1 q2 : ℝ) (m k : Fin 3) : Mat 3 :=
  ![![!![0, 0, 0; 0, -1/2 * p2, 0; 0, 0, -1/2 * p2 * q],
      !![0, (p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2, 0; (p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2, 0, 0; 0, 0, 0],
      !![0, 0, (p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2; 0, 0, 0; (p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2, 0, 0]],
    ![!![0, 0, 0; 0, 0, 0; 0, 0, -1/2 * p1 * q1],
      !![0, 0, 0; 0, 0, 0; 0, 0, -1/2 * q2],
      !![0, 0, 0; 0, 0, (q2 * (2 * q) - q1 * (2 * q1)) / (2 * q) ^ 2; 0, (q2 * (2 * q) - q1 * (2 * q1)) / (2 * q) ^ 2, 0]],
    ![0, 0, 0]] m k

lemma DGam (hs : UniqueDiffOn ℝ s) (hP : ∀ t, HasDerivAt P (P1 t) t)
    (hP1 : ∀ t, HasDerivAt P1 (P2 t) t)
    (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (hQ1 : ∀ t, HasDerivAt Q1 (Q2 t) t)
    {z : E 3} (hz : z ∈ s) (hp : P (z 0) ≠ 0) (hq : Q (z 1) ≠ 0) (m k i j : Fin 3) :
    D s m (fun y => Gam P P1 Q Q1 k y i j) z =
      DG (P (z 0)) (P1 (z 0)) (P2 (z 0)) (Q (z 1)) (Q1 (z 1)) (Q2 (z 1)) m k i j := by
  have h2p : (2 * P (z 0)) ≠ 0 := by simpa using hp
  have h2q : (2 * Q (z 1)) ≠ 0 := by simpa using hq
  have e0 : D s m (fun _ => (0:ℝ)) z = 0 := D_const _ _
  have e1 : D s m (fun y => -1/2 * P1 (y 0)) z = if m = 0 then -1/2 * P2 (z 0) else 0 :=
    D_0 (f := fun t => -1/2 * P1 t) (hs z hz) ((hP1 (z 0)).const_mul (-1/2)) m
  have e2 : D s m (fun y => -1/2 * P1 (y 0) * Q (y 1)) z = if m = 0 then -1/2 * P2 (z 0) * Q (z 1)
      else if m = 1 then -1/2 * P1 (z 0) * Q1 (z 1) else 0 :=
    D_mul01 (f := fun t => -1/2 * P1 t) (hs z hz) ((hP1 (z 0)).const_mul (-1/2)) (hQ (z 1)) m
  have e3 : D s m (fun y => P1 (y 0) / (2 * P (y 0))) z =
      if m = 0 then (P2 (z 0) * (2 * P (z 0)) - P1 (z 0) * (2 * P1 (z 0))) / (2 * P (z 0)) ^ 2 else 0 :=
    D_0 (f := fun t => P1 t / (2 * P t)) (hs z hz) ((hP1 (z 0)).fun_div ((hP (z 0)).const_mul 2) h2p) m
  have e4 : D s m (fun y => -1/2 * Q1 (y 1)) z = if m = 1 then -1/2 * Q2 (z 1) else 0 :=
    D_1 (g := fun t => -1/2 * Q1 t) (hs z hz) ((hQ1 (z 1)).const_mul (-1/2)) m
  have e5 : D s m (fun y => Q1 (y 1) / (2 * Q (y 1))) z =
      if m = 1 then (Q2 (z 1) * (2 * Q (z 1)) - Q1 (z 1) * (2 * Q1 (z 1))) / (2 * Q (z 1)) ^ 2 else 0 :=
    D_1 (g := fun t => Q1 t / (2 * Q t)) (hs z hz) ((hQ1 (z 1)).fun_div ((hQ (z 1)).const_mul 2) h2q) m
  have case (u v : ℝ) (F : E 3 → ℝ) (h1 : (fun y => Gam P P1 Q Q1 k y i j) = F) (h2 : D s m F z = u)
      (h3 : u = v) : D s m (fun y => Gam P P1 Q Q1 k y i j) z = v := by rw [h1, h2, h3]
  fin_cases k <;> fin_cases i <;> fin_cases j
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e1 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e2 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e3 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e3 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e4 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e3 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e5 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e3 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e5 (by fin_cases m <;> rfl)
  · exact case _ _ _ rfl e0 (by fin_cases m <;> rfl)

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section

/-- values of the Christoffel symbols -/
def GV (p p1 q q1 : ℝ) (k : Fin 3) : Mat 3 :=
  ![!![0, 0, 0; 0, -1/2 * p1, 0; 0, 0, -1/2 * p1 * q],
     !![0, p1 / (2 * p), 0; p1 / (2 * p), 0, 0; 0, 0, -1/2 * q1],
     !![0, 0, p1 / (2 * p); 0, 0, q1 / (2 * q); p1 / (2 * p), q1 / (2 * q), 0]] k

/-- the contraction defining the Ricci tensor -/
def RV (p p1 p2 q q1 q2 : ℝ) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, (DG p p1 p2 q q1 q2 k k i j - DG p p1 p2 q q1 q2 j k i k +
    ∑ l : Fin 3, (GV p p1 q q1 k k l * GV p p1 q q1 l i j - GV p p1 q q1 k j l * GV p p1 q q1 l i k))

variable {p p1 p2 q q1 q2 : ℝ}

lemma RV00 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 0 0 = -(p2 / p) + p1 ^ 2 / (2 * p ^ 2) := by
  have : RV p p1 p2 q q1 q2 0 0 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0))) + (0 - ((p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2) + (((p1 / (2 * p)) * 0 - 0 * 0) + (0 * 0 - (p1 / (2 * p)) * (p1 / (2 * p))) + (0 * 0 - 0 * 0))) + (0 - ((p2 * (2 * p) - p1 * (2 * p1)) / (2 * p) ^ 2) + (((p1 / (2 * p)) * 0 - 0 * 0) + ((q1 / (2 * q)) * 0 - 0 * 0) + (0 * 0 - (p1 / (2 * p)) * (p1 / (2 * p))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV01 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 0 1 = 0 := by
  have : RV p p1 p2 q q1 q2 0 1 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * (p1 / (2 * p)) - (-1/2 * p1) * 0) + (0 * 0 - 0 * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - (p1 / (2 * p)) * 0) + (0 * (p1 / (2 * p)) - 0 * (p1 / (2 * p))) + (0 * 0 - 0 * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * 0) + ((q1 / (2 * q)) * (p1 / (2 * p)) - 0 * 0) + (0 * 0 - (q1 / (2 * q)) * (p1 / (2 * p))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV02 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 0 2 = 0 := by
  have : RV p p1 p2 q q1 q2 0 2 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (p1 / (2 * p)) - (-1/2 * p1 * q) * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * 0) + (0 * 0 - 0 * (p1 / (2 * p))) + (0 * (p1 / (2 * p)) - (-1/2 * q1) * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - (p1 / (2 * p)) * 0) + ((q1 / (2 * q)) * 0 - (q1 / (2 * q)) * 0) + (0 * (p1 / (2 * p)) - 0 * (p1 / (2 * p))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV10 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 1 0 = 0 := by
  have : RV p p1 p2 q q1 q2 1 0 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * (p1 / (2 * p)) - 0 * (p1 / (2 * p))) + (0 * 0 - 0 * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * (-1/2 * p1)) + (0 * (p1 / (2 * p)) - (p1 / (2 * p)) * 0) + (0 * 0 - 0 * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * 0) + ((q1 / (2 * q)) * (p1 / (2 * p)) - 0 * 0) + (0 * 0 - (p1 / (2 * p)) * (q1 / (2 * q))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV11 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 1 1 = -(p2 / 2) - q2 / (2 * q) + q1 ^ 2 / (4 * q ^ 2) := by
  have : RV p p1 p2 q q1 q2 1 1 = ((-1/2 * p2) - 0 + ((0 * (-1/2 * p1) - 0 * 0) + (0 * 0 - (-1/2 * p1) * (p1 / (2 * p))) + (0 * 0 - 0 * 0))) + (0 - 0 + (((p1 / (2 * p)) * (-1/2 * p1) - (p1 / (2 * p)) * (-1/2 * p1)) + (0 * 0 - 0 * 0) + (0 * 0 - 0 * 0))) + (0 - ((q2 * (2 * q) - q1 * (2 * q1)) / (2 * q) ^ 2) + (((p1 / (2 * p)) * (-1/2 * p1) - 0 * 0) + ((q1 / (2 * q)) * 0 - 0 * 0) + (0 * 0 - (q1 / (2 * q)) * (q1 / (2 * q))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV12 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 1 2 = 0 := by
  have : RV p p1 p2 q q1 q2 1 2 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * (p1 / (2 * p))) + (0 * (q1 / (2 * q)) - (-1/2 * p1 * q) * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * (-1/2 * p1)) + (0 * 0 - 0 * 0) + (0 * (q1 / (2 * q)) - (-1/2 * q1) * 0))) + (0 - 0 + (((p1 / (2 * p)) * 0 - (p1 / (2 * p)) * 0) + ((q1 / (2 * q)) * 0 - (q1 / (2 * q)) * 0) + (0 * (q1 / (2 * q)) - 0 * (q1 / (2 * q))))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV20 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 2 0 = 0 := by
  have : RV p p1 p2 q q1 q2 2 0 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - 0 * 0) + (0 * (p1 / (2 * p)) - 0 * (p1 / (2 * p))))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * 0) + (0 * 0 - (p1 / (2 * p)) * 0) + (0 * (p1 / (2 * p)) - 0 * (q1 / (2 * q))))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * (-1/2 * p1 * q)) + ((q1 / (2 * q)) * 0 - 0 * (-1/2 * q1)) + (0 * (p1 / (2 * p)) - (p1 / (2 * p)) * 0))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV21 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 2 1 = 0 := by
  have : RV p p1 p2 q q1 q2 2 1 = (0 - 0 + ((0 * 0 - 0 * 0) + (0 * 0 - (-1/2 * p1) * 0) + (0 * (q1 / (2 * q)) - 0 * (p1 / (2 * p))))) + (0 - 0 + (((p1 / (2 * p)) * 0 - (p1 / (2 * p)) * 0) + (0 * 0 - 0 * 0) + (0 * (q1 / (2 * q)) - 0 * (q1 / (2 * q))))) + (0 - 0 + (((p1 / (2 * p)) * 0 - 0 * (-1/2 * p1 * q)) + ((q1 / (2 * q)) * 0 - 0 * (-1/2 * q1)) + (0 * (q1 / (2 * q)) - (q1 / (2 * q)) * 0))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

lemma RV22 (hp : p ≠ 0) (hq : q ≠ 0) : RV p p1 p2 q q1 q2 2 2 = q * (-(p2 / 2) - q2 / (2 * q) + q1 ^ 2 / (4 * q ^ 2)) := by
  have : RV p p1 p2 q q1 q2 2 2 = ((-1/2 * p2 * q) - 0 + ((0 * (-1/2 * p1 * q) - 0 * 0) + (0 * (-1/2 * q1) - 0 * 0) + (0 * 0 - (-1/2 * p1 * q) * (p1 / (2 * p))))) + ((-1/2 * q2) - 0 + (((p1 / (2 * p)) * (-1/2 * p1 * q) - 0 * 0) + (0 * (-1/2 * q1) - 0 * 0) + (0 * 0 - (-1/2 * q1) * (q1 / (2 * q))))) + (0 - 0 + (((p1 / (2 * p)) * (-1/2 * p1 * q) - (p1 / (2 * p)) * (-1/2 * p1 * q)) + ((q1 / (2 * q)) * (-1/2 * q1) - (q1 / (2 * q)) * (-1/2 * q1)) + (0 * 0 - 0 * 0))) := by
    simp only [RV, Fin.sum_univ_three]; rfl
  rw [this]; field_simp; ring

end
end M212
end

section
namespace M212
open OMA.S_mo_212452
noncomputable section
variable {s : Set (E 3)} {a : E 3 → Mat 3} {P P1 P2 Q Q1 Q2 : ℝ → ℝ}

lemma ricci_eq (hs : UniqueDiffOn ℝ s) (hP : ∀ t, HasDerivAt P (P1 t) t)
    (hP1 : ∀ t, HasDerivAt P1 (P2 t) t)
    (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (hQ1 : ∀ t, HasDerivAt Q1 (Q2 t) t)
    (Ppos : ∀ z ∈ s, 0 < P (z 0)) (Qpos : ∀ t, 0 < Q t)
    (ha : ∀ z ∈ s, a z = mod P Q z) {z : E 3} (hz : z ∈ s) :
    ricci s a z = !![-(P2 (z 0) / P (z 0)) + P1 (z 0) ^ 2 / (2 * P (z 0) ^ 2), 0, 0;
      0, -(P2 (z 0) / 2) - Q2 (z 1) / (2 * Q (z 1)) + Q1 (z 1) ^ 2 / (4 * Q (z 1) ^ 2), 0;
      0, 0, Q (z 1) * (-(P2 (z 0) / 2) - Q2 (z 1) / (2 * Q (z 1)) + Q1 (z 1) ^ 2 / (4 * Q (z 1) ^ 2))] := by
  have hp := (Ppos z hz).ne'
  have hq := (Qpos (z 1)).ne'
  have hD : ∀ m k i j : Fin 3, D s m (Γ s a k i j) z =
      DG (P (z 0)) (P1 (z 0)) (P2 (z 0)) (Q (z 1)) (Q1 (z 1)) (Q2 (z 1)) m k i j := by
    intro m k i j
    rw [D_congr (fun y hy => Gam_eq hs hP hQ Ppos Qpos ha hy k i j) hz]
    exact DGam hs hP hP1 hQ hQ1 hz hp hq m k i j
  ext i j
  have hR : ricci s a z i j =
      RV (P (z 0)) (P1 (z 0)) (P2 (z 0)) (Q (z 1)) (Q1 (z 1)) (Q2 (z 1)) i j := by
    simp only [ricci, hD, Gam_eq hs hP hQ Ppos Qpos ha hz]; rfl
  rw [hR]
  fin_cases i <;> fin_cases j
  exacts [RV00 hp hq, RV01 hp hq, RV02 hp hq, RV10 hp hq, RV11 hp hq, RV12 hp hq,
    RV20 hp hq, RV21 hp hq, RV22 hp hq]

/-- the two lower bounds of the statement for the model metric, with `r = 0`, `b = -1` -/
theorem model_lower (hs : UniqueDiffOn ℝ s) (hP : ∀ t, HasDerivAt P (P1 t) t)
    (hP1 : ∀ t, HasDerivAt P1 (P2 t) t)
    (hQ : ∀ t, HasDerivAt Q (Q1 t) t) (hQ1 : ∀ t, HasDerivAt Q1 (Q2 t) t)
    (Ppos : ∀ z ∈ s, 0 < P (z 0)) (Qpos : ∀ t, 1 ≤ Q t) (P2neg : ∀ t, P2 t ≤ 0)
    (hR : ∀ t u, Q2 u ≤ -(P2 t)) (h0 : P 0 = 1) (h1 : P1 0 = 2)
    (ha : ∀ z ∈ s, a z = mod P Q z) {z : E 3} (hz : z ∈ s) :
    (∀ v : E 3, 0 * quad (a z) v ≤ quad (ricci s a z) v) ∧
    (z 0 = 0 → ∀ v : E 3, v 0 = 0 →
      -1 * quad (a z) v ≤ quad (fun i j => Γ s a 0 i j z) v / Real.sqrt ((a z)⁻¹ 0 0)) := by
  have Qpos' : ∀ t, 0 < Q t := fun t => lt_of_lt_of_le one_pos (Qpos t)
  have hp := Ppos z hz
  have hq := Qpos (z 1)
  have hq' := Qpos' (z 1)
  constructor
  · intro v
    rw [ricci_eq hs hP hP1 hQ hQ1 Ppos Qpos' ha hz]
    have R0 : 0 ≤ -(P2 (z 0) / P (z 0)) + P1 (z 0) ^ 2 / (2 * P (z 0) ^ 2) := by
      have := div_nonpos_of_nonpos_of_nonneg (P2neg (z 0)) hp.le
      have : 0 ≤ P1 (z 0) ^ 2 / (2 * P (z 0) ^ 2) := by positivity
      linarith
    have R1 : 0 ≤ -(P2 (z 0) / 2) - Q2 (z 1) / (2 * Q (z 1)) + Q1 (z 1) ^ 2 / (4 * Q (z 1) ^ 2) := by
      have h3 : Q2 (z 1) / (2 * Q (z 1)) ≤ -(P2 (z 0)) / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [hR (z 0) (z 1), P2neg (z 0)]
      have : 0 ≤ Q1 (z 1) ^ 2 / (4 * Q (z 1) ^ 2) := by positivity
      linarith
    simp only [quad, Fin.sum_univ_three, zero_mul]
    simp
    nlinarith [mul_nonneg R0 (mul_self_nonneg (v 0)), mul_nonneg R1 (mul_self_nonneg (v 1)),
      mul_nonneg (mul_nonneg hq'.le R1) (mul_self_nonneg (v 2))]
  · intro hz0 v hv
    have hinv : (a z)⁻¹ 0 0 = 1 := by rw [ha z hz, mod_inv hp.ne' hq'.ne']; simp
    rw [hinv, Real.sqrt_one, div_one, ha z hz]
    simp only [quad, Fin.sum_univ_three, Gam_eq hs hP hQ Ppos Qpos' ha hz]
    simp [mod, Gam, hz0, h0, h1, hv]

end
end M212
end

section
namespace M212
noncomputable section

/-- squared warping factor in the thin direction -/
def Pf (N t : ℝ) : ℝ := 1 + 2 * t - 2 * N ^ 2 * t ^ 2
def Pf1 (N t : ℝ) : ℝ := 2 - 4 * N ^ 2 * t
def Pf2 (N _t : ℝ) : ℝ := -(4 * N ^ 2)
/-- squared length of the `x`-circle -/
def Qf (N t : ℝ) : ℝ := 1 + N ^ 2 * (1 - Real.cos t) ^ 2
def Qf1 (N t : ℝ) : ℝ := 2 * N ^ 2 * ((1 - Real.cos t) * Real.sin t)
def Qf2 (N t : ℝ) : ℝ := 2 * N ^ 2 * (Real.sin t * Real.sin t + (1 - Real.cos t) * Real.cos t)

lemma Pf_der (N t : ℝ) : HasDerivAt (Pf N) (Pf1 N t) t := by
  have h1 := (hasDerivAt_id t).const_mul 2
  have h2 := ((hasDerivAt_id t).pow 2).const_mul (2 * N ^ 2)
  have h : HasDerivAt (Pf N) _ t := (h1.const_add 1).sub h2
  exact h.congr_deriv (by simp [Pf1]; ring)

lemma Pf1_der (N t : ℝ) : HasDerivAt (Pf1 N) (Pf2 N t) t := by
  have h : HasDerivAt (Pf1 N) _ t := ((hasDerivAt_id t).const_mul (4 * N ^ 2)).const_sub 2
  exact h.congr_deriv (by simp [Pf2])

lemma cos_der (t : ℝ) : HasDerivAt (fun u => 1 - Real.cos u) (Real.sin t) t := by
  simpa using (Real.hasDerivAt_cos t).const_sub 1

lemma Qf_der (N t : ℝ) : HasDerivAt (Qf N) (Qf1 N t) t := by
  have h : HasDerivAt (Qf N) _ t := (((cos_der t).pow 2).const_mul (N ^ 2)).const_add 1
  exact h.congr_deriv (by simp [Qf1]; ring)

lemma Qf1_der (N t : ℝ) : HasDerivAt (Qf1 N) (Qf2 N t) t :=
  ((cos_der t).fun_mul (Real.hasDerivAt_sin t)).const_mul (2 * N ^ 2)

lemma Qf_ge (N t : ℝ) : 1 ≤ Qf N t := by unfold Qf; nlinarith [sq_nonneg (N * (1 - Real.cos t))]

lemma Pf_ge {N t : ℝ} (h0 : 0 ≤ t) (h1 : N ^ 2 * t ≤ 1) : 1 ≤ Pf N t := by
  unfold Pf; nlinarith

lemma curv (N t u : ℝ) : Qf2 N u ≤ -(Pf2 N t) := by
  unfold Qf2 Pf2
  have h : Real.sin u * Real.sin u + (1 - Real.cos u) * Real.cos u ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq u, Real.cos_le_one u, Real.neg_one_le_cos u]
  nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 h)]

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter

namespace M212
noncomputable section

instance fact2pi : Fact ((0:ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev T := AddCircle (2 * Real.pi)
/-- the slab, coordinates `(s, y, x)` -/
abbrev X0 (ε : ℝ) := Icc (0:ℝ) ε × T × T

/-- lift to `[a, a + 2π)` -/
def L (a : ℝ) (u : T) : ℝ := AddCircle.equivIco (2 * Real.pi) a u

lemma L_coe (a : ℝ) (u : T) : ((L a u : ℝ) : T) = u := AddCircle.coe_equivIco

lemma L_mem (a : ℝ) (u : T) (h : u ≠ (a : T)) : L a u ∈ Ioo a (a + 2 * Real.pi) := by
  have h1 := (AddCircle.equivIco (2 * Real.pi) a u).2
  refine ⟨lt_of_le_of_ne h1.1 fun h2 => h ?_, h1.2⟩
  have h3 := L_coe a u
  have h4 : L a u = a := h2.symm
  rw [h4] at h3
  exact h3.symm

lemma L_of_mem {a t : ℝ} (h : t ∈ Ioo a (a + 2 * Real.pi)) : L a (t : T) = t := by
  unfold L; rw [AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self h)]

lemma coe_ne {a t : ℝ} (h : t ∈ Ioo a (a + 2 * Real.pi)) : (t : T) ≠ (a : T) :=
  (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a).map_source h

lemma L_cont (a : ℝ) {u : T} (h : u ≠ (a:T)) : ContinuousAt (L a) u :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco _ a h)

/-- two lifts differ by a locally constant function -/
lemma L_local {a t : ℝ} (h : (t : T) ≠ (a : T)) : ∃ c : ℝ, ∀ᶠ u : ℝ in 𝓝 t, L a (u : T) = u + c := by
  have h1 := L_mem a (t : T) h
  have h2 : ((L a (t:T) - t : ℝ) : T) = 0 := by
    rw [AddCircle.coe_sub, L_coe, sub_self]
  refine ⟨L a (t:T) - t, ?_⟩
  have h3 : ∀ᶠ u in 𝓝 t, u + (L a (t:T) - t) ∈ Ioo a (a + 2 * Real.pi) := by
    have : ContinuousAt (fun u => u + (L a (t:T) - t)) t := by fun_prop
    apply this.eventually_mem
    apply isOpen_Ioo.mem_nhds
    simpa using h1
  filter_upwards [h3] with u hu
  rw [← L_of_mem hu, AddCircle.coe_add, h2, add_zero]

/-- the two coordinates on `[0, ε]`, each vanishing at one end -/
def sg (ε : ℝ) (b : Bool) (t : ℝ) : ℝ := if b then ε - t else t

lemma sg_sg (ε : ℝ) (b : Bool) (t : ℝ) : sg ε b (sg ε b t) = t := by
  cases b <;> simp [sg]

lemma sg_mem {ε : ℝ} (b : Bool) {t : ℝ} (h : t ∈ Icc 0 ε) : sg ε b t ∈ Icc 0 ε := by
  obtain ⟨h1, h2⟩ := h
  cases b <;> simp [sg] <;> constructor <;> linarith

lemma sg_cont (ε : ℝ) (b : Bool) : Continuous (sg ε b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

variable {ε : ℝ} [hε : Fact (0 < ε)]

/-- the covering map -/
def Φ (ε : ℝ) [hε : Fact (0 < ε)] (b : Bool) (z : E 3) : X0 ε :=
  (projIcc 0 ε hε.out.le (sg ε b (z 0)), (z 1 : T), (z 2 : T))

/-- local inverses of the covering map -/
def ψ (b : Bool) (a1 a2 : ℝ) (q : X0 ε) : E 3 := !₂[sg ε b q.1, L a1 q.2.1, L a2 q.2.2]

lemma Φ_cont (b : Bool) : Continuous (Φ ε b) := by
  have h0 : ∀ i : Fin 3, Continuous (fun z : E 3 => z i) := fun i => by fun_prop
  refine (continuous_projIcc.comp ((sg_cont ε b).comp (h0 0))).prodMk
    (((AddCircle.continuous_mk' _).comp (h0 1)).prodMk ((AddCircle.continuous_mk' _).comp (h0 2)))

lemma Φ_ψ (b : Bool) (a1 a2 : ℝ) (q : X0 ε) : Φ ε b (ψ b a1 a2 q) = q := by
  obtain ⟨s, y, x⟩ := q
  simp [Φ, ψ, sg_sg, L_coe]

lemma Φ_fst (b : Bool) {z : E 3} (h : z 0 ∈ Icc 0 ε) : ((Φ ε b z).1 : ℝ) = sg ε b (z 0) := by
  simp only [Φ]
  rw [projIcc_of_mem _ (sg_mem b h)]

/-- the chart -/
def ch (b : Bool) (a1 a2 : ℝ) : OpenPartialHomeomorph (X0 ε) (EuclideanHalfSpace 3) where
  toFun q := ⟨ψ b a1 a2 q, by simpa [ψ] using (sg_mem b q.1.2).1⟩
  invFun z := Φ ε b z.1
  source := {q | sg ε b q.1 < ε ∧ q.2.1 ≠ (a1 : T) ∧ q.2.2 ≠ (a2 : T)}
  target := {z | z.1 0 < ε ∧ z.1 1 ∈ Ioo a1 (a1 + 2 * Real.pi) ∧ z.1 2 ∈ Ioo a2 (a2 + 2 * Real.pi)}
  map_source' := by
    rintro q ⟨h0, h1, h2⟩
    exact ⟨h0, L_mem _ _ h1, L_mem _ _ h2⟩
  map_target' := by
    rintro ⟨z, hz⟩ ⟨h0, h1, h2⟩
    refine ⟨?_, coe_ne h1, coe_ne h2⟩
    rw [Φ_fst b ⟨hz, le_of_lt h0⟩, sg_sg]; exact h0
  left_inv' := fun q _ => Φ_ψ b a1 a2 q
  right_inv' := by
    rintro ⟨z, hz⟩ ⟨h0, h1, h2⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change sg ε b (Φ ε b z).1 = z 0
      rw [Φ_fst b ⟨hz, le_of_lt h0⟩, sg_sg]
    · exact L_of_mem h1
    · exact L_of_mem h2
  open_source := by
    have c0 : Continuous fun q : X0 ε => sg ε b q.1 := (sg_cont ε b).comp (by fun_prop)
    exact (isOpen_lt c0 continuous_const).inter
      ((isOpen_ne.preimage (by fun_prop : Continuous fun q : X0 ε => q.2.1)).inter
        (isOpen_ne.preimage (by fun_prop : Continuous fun q : X0 ε => q.2.2)))
  open_target := by
    have c : ∀ i : Fin 3, Continuous fun z : EuclideanHalfSpace 3 => z.1 i := fun i => by fun_prop
    exact (isOpen_lt (c 0) continuous_const).inter
      ((isOpen_Ioo.preimage (c 1)).inter (isOpen_Ioo.preimage (c 2)))
  continuousOn_toFun := by
    rintro q ⟨h0, h1, h2⟩
    apply ContinuousAt.continuousWithinAt
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have c0 : ContinuousAt (fun q : X0 ε => sg ε b q.1) q :=
      ((sg_cont ε b).comp (by fun_prop)).continuousAt
    have c1 : ContinuousAt (fun q : X0 ε => L a1 q.2.1) q :=
      ContinuousAt.comp (f := fun q : X0 ε => q.2.1) (L_cont a1 h1) (by fun_prop)
    have c2 : ContinuousAt (fun q : X0 ε => L a2 q.2.2) q :=
      ContinuousAt.comp (f := fun q : X0 ε => q.2.2) (L_cont a2 h2) (by fun_prop)
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    rw [continuousAt_pi]
    intro i
    fin_cases i
    exacts [c0, c1, c2]
  continuousOn_invFun := ((Φ_cont b).comp continuous_subtype_val).continuousOn

/-- the chart used at a point -/
def bb (q : X0 ε) : Bool := decide ((q.1 : ℝ) = ε)
def aa (u : T) : ℝ := L 0 u + Real.pi

lemma aa_ne (u : T) : u ≠ (aa u : T) := by
  intro h
  unfold aa at h
  rw [AddCircle.coe_add, L_coe] at h
  have h1 : ((Real.pi : ℝ) : T) = 0 := by simpa using h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  have h2 : ((n:ℝ) * 2 - 1) * Real.pi = 0 := by
    rw [zsmul_eq_mul] at hn; linarith
  have h3 : (n:ℝ) * 2 - 1 = 0 := (mul_eq_zero.1 h2).resolve_right Real.pi_ne_zero
  have h4 : n * 2 - 1 = 0 := by exact_mod_cast h3
  omega

lemma bb_lt (q : X0 ε) : sg ε (bb q) q.1 < ε := by
  by_cases h : (q.1 : ℝ) = ε
  · have := hε.out
    simp [bb, sg, h, this]
  · simp [bb, sg, h]
    exact lt_of_le_of_ne q.1.2.2 h

/-- the chart at `q` -/
def cq (q : X0 ε) : OpenPartialHomeomorph (X0 ε) (EuclideanHalfSpace 3) :=
  ch (bb q) (aa q.2.1) (aa q.2.2)

lemma mem_cq (q : X0 ε) : q ∈ (cq q).source := ⟨bb_lt q, aa_ne _, aa_ne _⟩

variable {Z : Type} [TopologicalSpace Z]

/-- the charted space structure transported by a homeomorphism to the slab -/
abbrev cs (h : Z ≃ₜ X0 ε) : ChartedSpace (EuclideanHalfSpace 3) Z where
  atlas := {e | ∃ b a1 a2, e = h.transOpenPartialHomeomorph (ch b a1 a2)}
  chartAt p := h.transOpenPartialHomeomorph (cq (h p))
  mem_chart_source p := mem_cq (h p)
  chart_mem_atlas p := ⟨_, _, _, rfl⟩

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)]

/-- `diag(r, 1, 1)` -/
def J (r : ℝ) : E 3 →L[ℝ] E 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[r * z 0, z 1, z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma J_apply (r : ℝ) (z : E 3) : J r z = !₂[r * z 0, z 1, z 2] := rfl

/-- sign of a transition -/
def sn (b b' : Bool) : ℝ := if b = b' then 1 else -1

lemma sn_sq (b b' : Bool) : sn b b' * sn b b' = 1 := by unfold sn; split_ifs <;> norm_num

/-- half space -/
def HS : Set (E 3) := {w | 0 ≤ w 0}

lemma range_I : range (𝓡∂ 3) = HS := range_modelWithCornersEuclideanHalfSpace 3

/-- transitions are locally `w ↦ J w + c` -/
lemma trans_loc (b b' : Bool) (a1 a2 : ℝ) {z : E 3} (hz1 : z 0 < ε)
    (h : Φ ε b z ∈ (ch (ε := ε) b' a1 a2).source) :
    ∃ c : E 3, ∀ᶠ w in 𝓝[HS] z, ψ b' a1 a2 (Φ ε b w) = J (sn b b') w + c := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨c1, hc1⟩ := L_local h1
  obtain ⟨c2, hc2⟩ := L_local h2
  have p : ∀ i : Fin 3, Tendsto (fun w : E 3 => w i) (𝓝[HS] z) (𝓝 (z i)) := fun i =>
    ((by fun_prop : Continuous fun w : E 3 => w i).tendsto z).mono_left nhdsWithin_le_nhds
  refine ⟨!₂[if b = b' then 0 else ε, c1, c2], ?_⟩
  filter_upwards [(p 1).eventually hc1, (p 2).eventually hc2, (p 0).eventually_lt_const hz1,
    self_mem_nhdsWithin] with w w1 w2 w0 wS
  have e0 := Φ_fst b (z := w) ⟨wS, w0.le⟩
  ext i
  fin_cases i
  · change sg ε b' (Φ ε b w).1 = sn b b' * w 0 + (if b = b' then 0 else ε)
    rw [e0]
    cases b <;> cases b' <;> simp [sg, sn] <;> ring
  · exact w1
  · exact w2

lemma trans_deriv (b b' : Bool) (a1 a2 : ℝ) {z : E 3} (hz0 : 0 ≤ z 0) (hz1 : z 0 < ε)
    (h : Φ ε b z ∈ (ch (ε := ε) b' a1 a2).source) :
    HasFDerivWithinAt (fun w => ψ b' a1 a2 (Φ ε b w)) (J (sn b b')) HS z := by
  obtain ⟨c, hc⟩ := trans_loc b b' a1 a2 hz1 h
  exact ((J (sn b b')).hasFDerivWithinAt.add_const c).congr_of_eventuallyEq hc
    (hc.self_of_nhdsWithin hz0)

lemma trans_smooth (b b' : Bool) (a1 a2 : ℝ) {z : E 3} (hz0 : 0 ≤ z 0) (hz1 : z 0 < ε)
    (h : Φ ε b z ∈ (ch (ε := ε) b' a1 a2).source) :
    ContDiffWithinAt ℝ ∞ (fun w => ψ b' a1 a2 (Φ ε b w)) HS z := by
  obtain ⟨c, hc⟩ := trans_loc b b' a1 a2 hz1 h
  exact ((J (sn b b')).contDiff.add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq hc
    (hc.self_of_nhdsWithin hz0)

lemma I_symm {w : E 3} (hw : 0 ≤ w 0) : ((𝓡∂ 3).symm w).1 = w :=
  (𝓡∂ 3).right_inv (by rw [range_I]; exact hw)

variable {Z : Type} [TopologicalSpace Z]

theorem mf (h : Z ≃ₜ X0 ε) : @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 3) ∞ Z _ (cs h) := by
  letI := cs h
  apply isManifold_of_contDiffOn
  rintro e e' ⟨b, a1, a2, rfl⟩ ⟨b', a1', a2', rfl⟩ z ⟨hz1, hz2⟩
  rw [range_I] at hz2
  have hz0 : 0 ≤ z 0 := hz2
  have key : ∀ w ∈ HS, ((𝓡∂ 3) ∘ ((h.transOpenPartialHomeomorph (ch b a1 a2)).symm.trans
      (h.transOpenPartialHomeomorph (ch b' a1' a2'))) ∘ (𝓡∂ 3).symm) w = ψ b' a1' a2' (Φ ε b w) := by
    intro w hw
    change ψ b' a1' a2' (h (h.symm (Φ ε b ((𝓡∂ 3).symm w).1))) = _
    rw [h.apply_symm_apply, I_symm hw]
  have h1 : ((𝓡∂ 3).symm z).1 0 < ε := hz1.1.1
  have h2 : h (h.symm (Φ ε b ((𝓡∂ 3).symm z).1)) ∈ (ch (ε := ε) b' a1' a2').source := hz1.2
  rw [h.apply_symm_apply] at h2
  rw [I_symm hz0] at h1 h2
  have H := trans_smooth b b' a1' a2' hz0 h1 h2
  refine (H.congr (fun w hw => key w hw) (key z hz0)).mono ?_
  rw [range_I]
  exact inter_subset_right

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)]

/-- cosine on the circle -/
def cosT (u : T) : ℝ := Real.cos_periodic.lift u
lemma cosT_coe (t : ℝ) : cosT (t : T) = Real.cos t := Real.cos_periodic.lift_coe t
lemma cosT_cont : Continuous cosT := continuous_quot_lift _ Real.continuous_cos

def Qt (N : ℝ) (u : T) : ℝ := 1 + N ^ 2 * (1 - cosT u) ^ 2
lemma Qt_coe (N t : ℝ) : Qt N (t : T) = Qf N t := by rw [Qt, Qf, cosT_coe]
lemma Qt_ge (N : ℝ) (u : T) : 1 ≤ Qt N u := by
  unfold Qt; nlinarith [sq_nonneg (N * (1 - cosT u))]

/-- the form `v i * w i` -/
def B (i : Fin 3) : E 3 →L[ℝ] E 3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)
lemma B_apply (i : Fin 3) (v w : E 3) : B i v w = v i * w i := by simp [B]

/-- the metric at a point of the slab -/
def Gf (N : ℝ) (q : X0 ε) : E 3 →L[ℝ] E 3 →L[ℝ] ℝ :=
  B 0 + Pf N q.1 • B 1 + (Pf N q.1 * Qt N q.2.1) • B 2

lemma Gf_apply (N : ℝ) (q : X0 ε) (v w : E 3) : Gf N q v w =
    v 0 * w 0 + Pf N q.1 * (v 1 * w 1) + Pf N q.1 * Qt N q.2.1 * (v 2 * w 2) := by
  simp [Gf, B_apply]

lemma Gf_J (N : ℝ) (q : X0 ε) {r : ℝ} (hr : r * r = 1) (v w : E 3) :
    Gf N q (J r v) (J r w) = Gf N q v w := by
  simp only [Gf_apply, J_apply]
  simp
  linear_combination (v 0 * w 0) * hr

lemma Pf_ge' {N : ℝ} (hN : N ^ 2 * ε = 1) (q : X0 ε) : 1 ≤ Pf N q.1 :=
  Pf_ge q.1.2.1 (by nlinarith [q.1.2.2, sq_nonneg N])

lemma Gf_ge {N : ℝ} (hN : N ^ 2 * ε = 1) (q : X0 ε) (v : E 3) : ‖v‖ ^ 2 ≤ Gf N q v v := by
  rw [Gf_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 := Pf_ge' hN q
  have h2 := Qt_ge N q.2.1
  have h3 : 1 ≤ Pf N q.1 * Qt N q.2.1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v 1)), mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (v 2))]

lemma Pf_sg {N : ℝ} (hN : N ^ 2 * ε = 1) (b : Bool) (t : ℝ) : Pf N (sg ε b t) = Pf N t := by
  cases b
  · rfl
  · simp only [sg, Pf]; simp
    linear_combination (4 * t - 2 * ε) * hN

lemma Gf_Φ {N : ℝ} (hN : N ^ 2 * ε = 1) (b : Bool) {w : E 3} (h0 : 0 ≤ w 0) (h1 : w 0 < ε) :
    Gf N (Φ ε b w) = B 0 + Pf N (w 0) • B 1 + (Pf N (w 0) * Qf N (w 1)) • B 2 := by
  unfold Gf
  rw [Φ_fst b ⟨h0, h1.le⟩, Pf_sg hN]
  simp only [Φ, Qt_coe]

variable {Z : Type} [TopologicalSpace Z]

/-- coordinates centred at `q0` -/
def ψq (q0 q : X0 ε) : E 3 := ψ (bb q0) (aa q0.2.1) (aa q0.2.2) q

lemma ext_apply (h : Z ≃ₜ X0 ε) (p q : Z) :
    letI := cs h; extChartAt (𝓡∂ 3) p q = ψq (h p) (h q) := rfl

lemma ext_symm (h : Z ≃ₜ X0 ε) (p : Z) {w : E 3} (hw : 0 ≤ w 0) :
    letI := cs h; (extChartAt (𝓡∂ 3) p).symm w = h.symm (Φ ε (bb (h p)) w) := by
  change h.symm (Φ ε (bb (h p)) ((𝓡∂ 3).symm w).1) = _
  rw [I_symm hw]

lemma ext_target (h : Z ≃ₜ X0 ε) (p : Z) {w : E 3}
    (hw : letI := cs h; w ∈ (extChartAt (𝓡∂ 3) p).target) :
    0 ≤ w 0 ∧ w 0 < ε := by
  letI := cs h
  have h1 := extChartAt_target_subset_range (I := 𝓡∂ 3) p hw
  rw [range_I] at h1
  refine ⟨h1, ?_⟩
  rw [extChartAt_target] at hw
  have := hw.1.1
  change ((𝓡∂ 3).symm w).1 0 < ε at this
  rwa [I_symm h1] at this

lemma core_deriv (h : Z ≃ₜ X0 ε) (p q : Z) {z : E 3} (h0 : 0 ≤ z 0) (h1 : z 0 < ε)
    (hq : Φ ε (bb (h p)) z ∈ (cq (h q)).source) :
    letI := cs h
    HasFDerivWithinAt (extChartAt (𝓡∂ 3) q ∘ (extChartAt (𝓡∂ 3) p).symm)
      (J (sn (bb (h p)) (bb (h q)))) HS z := by
  letI := cs h
  have H := trans_deriv (bb (h p)) (bb (h q)) (aa (h q).2.1) (aa (h q).2.2) h0 h1 hq
  have key : ∀ w ∈ HS, (extChartAt (𝓡∂ 3) q ∘ (extChartAt (𝓡∂ 3) p).symm) w =
      ψ (bb (h q)) (aa (h q).2.1) (aa (h q).2.2) (Φ ε (bb (h p)) w) := by
    intro w hw
    rw [Function.comp_apply, ext_symm h p hw, ext_apply, h.apply_symm_apply]; rfl
  exact H.congr key (key z h0)

lemma smooth_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : Z ≃ₜ X0 ε)
    (f : X0 ε → F) (hf : Continuous f) (f' : Bool → E 3 → F) (hf' : ∀ b, ContDiff ℝ ∞ (f' b))
    (hff : ∀ b w, 0 ≤ w 0 → w 0 < ε → f (Φ ε b w) = f' b w) :
    letI := cs h; ContMDiff (𝓡∂ 3) (modelWithCornersSelf ℝ F) ∞ (fun q : Z => f (h q)) := by
  letI := cs h
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(hf.comp h.continuous).continuousAt, ?_⟩
  refine (hf' (bb (h p))).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) p] with w hw
    obtain ⟨w0, w1⟩ := ext_target h p hw
    change f (h ((extChartAt (𝓡∂ 3) p).symm w)) = _
    rw [ext_symm h p w0, h.apply_symm_apply, hff _ _ w0 w1]
  · exact mem_range_self _

end
end M212
end

section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

namespace M212
section
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- a field of bilinear forms is smooth if it is smooth when read in the trivialization -/
lemma bundle_smooth (g : ∀ b, V b →L[ℝ] V b →L[ℝ] ℝ) (x0 : X) (G : X → F →L[ℝ] F →L[ℝ] ℝ)
    (hG : ContMDiffAt IB (modelWithCornersSelf ℝ (F →L[ℝ] F →L[ℝ] ℝ)) n G x0)
    (h : ∀ᶠ b in 𝓝 x0, ∀ v w : F, g b ((trivializationAt F V x0).symmL ℝ b v)
      ((trivializationAt F V x0).symmL ℝ b w) = G b v w) :
    ContMDiffAt IB (IB.prod (modelWithCornersSelf ℝ (F →L[ℝ] F →L[ℝ] ℝ))) n
      (fun b => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b => V b →L[ℝ] V b →L[ℝ] ℝ) b (g b)) x0 := by
  rw [contMDiffAt_section]
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [h, (trivializationAt F V x0).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x0)] with b hb hbase
  ext v w
  rw [← hb]
  have hb2 : b ∈ (trivializationAt (F →L[ℝ] ℝ) (fun x => V x →L[ℝ] ℝ) x0).baseSet := by
    rw [hom_trivializationAt_baseSet]; exact ⟨hbase, mem_univ _⟩
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  simp only [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  rw [Trivialization.linearMapAt_apply, if_pos hb2, hom_trivializationAt_apply]
  simp [ContinuousLinearMap.inCoordinates]

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter Bundle

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)] {Z : Type} [TopologicalSpace Z]

lemma Pf_smooth (N : ℝ) : ContDiff ℝ ∞ (Pf N) := by unfold Pf; fun_prop
lemma Qf_smooth (N : ℝ) : ContDiff ℝ ∞ (Qf N) := by unfold Qf; fun_prop

lemma Gf_cont (N : ℝ) : Continuous (Gf (ε := ε) N) := by
  have h1 : Continuous fun q : X0 ε => Pf N q.1 := (Pf_smooth N).continuous.comp (by fun_prop)
  have h2 : Continuous fun q : X0 ε => Qt N q.2.1 := by
    have := cosT_cont.comp (by fun_prop : Continuous fun q : X0 ε => q.2.1)
    exact continuous_const.add (continuous_const.mul ((continuous_const.sub this).pow 2))
  rw [continuous_clm_apply]
  intro v
  rw [continuous_clm_apply]
  intro u
  simp only [Gf_apply]
  exact (continuous_const.add (h1.mul continuous_const)).add ((h1.mul h2).mul continuous_const)

lemma Gf_symm (N : ℝ) (q : X0 ε) (v w : E 3) : Gf N q v w = Gf N q w v := by
  rw [Gf_apply, Gf_apply]; ring

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma Gf_smooth {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    ContMDiff (𝓡∂ 3) (modelWithCornersSelf ℝ (E 3 →L[ℝ] E 3 →L[ℝ] ℝ)) ∞
      (fun q : Z => Gf N (h q)) := by
  apply smooth_of h (Gf N) (Gf_cont N)
    (fun _ w => B 0 + Pf N (w 0) • B 1 + (Pf N (w 0) * Qf N (w 1)) • B 2)
  · intro _
    have h0 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w : E 3 => w i) := fun i => by fun_prop
    have h1 := (Pf_smooth N).comp (h0 0)
    have h2 := (Qf_smooth N).comp (h0 1)
    rw [contDiff_clm_apply_iff]
    intro v
    rw [contDiff_clm_apply_iff]
    intro u
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, B_apply, smul_eq_mul]
    exact (contDiff_const.add (h1.mul contDiff_const)).add ((h1.mul h2).mul contDiff_const)
  · intro b w w0 w1
    exact Gf_Φ hN b w0 w1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma gm_smooth {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    haveI := mf h
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod (modelWithCornersSelf ℝ (E 3 →L[ℝ] E 3 →L[ℝ] ℝ))) ∞
      (fun q : Z => TotalSpace.mk' (E 3 →L[ℝ] E 3 →L[ℝ] ℝ)
        (E := fun q : Z => TangentSpace (𝓡∂ 3) q →L[ℝ] TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ) q
        (Gf N (h q))) := by
  letI := cs h
  haveI := mf h
  intro q0
  refine bundle_smooth (F := E 3) (V := (TangentSpace (𝓡∂ 3) : Z → Type)) (fun q => Gf N (h q)) q0
    (fun q => Gf N (h q)) (Gf_smooth hN h q0) ?_
  filter_upwards [(chartAt (EuclideanHalfSpace 3) q0).open_source.mem_nhds (mem_chart_source _ q0)]
    with q hq v w
  have h1 := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ 3) (b₀ := q0) (b := q) hq
  have h2 := tangentBundleCore_coordChange_achart (I := 𝓡∂ 3) q0 q q
  have h3 : fderivWithin ℝ (extChartAt (𝓡∂ 3) q ∘ (extChartAt (𝓡∂ 3) q0).symm) (range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) q0 q) = J (sn (bb (h q0)) (bb (h q))) := by
    have hz : extChartAt (𝓡∂ 3) q0 q ∈ (extChartAt (𝓡∂ 3) q0).target :=
      (extChartAt (𝓡∂ 3) q0).map_source (by rwa [extChartAt_source])
    obtain ⟨z0, z1⟩ := ext_target h q0 hz
    have hq2 : Φ ε (bb (h q0)) (extChartAt (𝓡∂ 3) q0 q) = h q := by
      rw [ext_apply]; exact Φ_ψ _ _ _ _
    have H := core_deriv h q0 q z0 z1 (by rw [hq2]; exact mem_cq _)
    rw [range_I]
    exact H.fderivWithin ((range_I ▸ (𝓡∂ 3).uniqueDiffOn) _ z0)
  have hD : ∀ v : E 3, ((trivializationAt (E 3) (TangentSpace (𝓡∂ 3)) q0).symmL ℝ q v : E 3) =
      J (sn (bb (h q0)) (bb (h q))) v :=
    fun v => DFunLike.congr_fun (h1.trans (h2.trans h3)) v
  exact (congrArg₂ (fun v w : E 3 => Gf N (h q) v w) (hD v) (hD w)).trans
    (Gf_J N _ (sn_sq _ _) v w)

/-- the metric on `Z` -/
def gm {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    haveI := mf h
    ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (E 3) (TangentSpace (𝓡∂ 3) : Z → Type) :=
  letI := cs h
  haveI := mf h
  { inner := fun q => Gf N (h q)
    symm := fun q v w => Gf_symm N (h q) v w
    pos := fun q v hv => by
      have h1 := Gf_ge hN (h q) v
      have h2 : 0 < ‖(show E 3 from v)‖ := norm_pos_iff.2 hv
      exact lt_of_lt_of_le (pow_pos h2 2) h1
    isVonNBounded := fun q => by
      change Bornology.IsVonNBounded ℝ {v : E 3 | Gf N (h q) v v < 1}
      refine (NormedSpace.isVonNBounded_ball ℝ (E 3) 1).subset fun v hv => ?_
      have h1 := Gf_ge hN (h q) v
      have h2 : Gf N (h q) v v < 1 := hv
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg v]
    contMDiff := gm_smooth hN h }

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)] {Z : Type} [TopologicalSpace Z]

/-- derivative along a curve of a function given in all coordinates by the same formula -/
lemma comp_deriv (h : Z ≃ₜ X0 ε) (f : X0 ε → ℝ) (f' : E 3 → ℝ) (hf : ∀ b w, f (Φ ε b w) = f' w)
    (df : Differentiable ℝ f') {γ : ℝ → Z} {s : Set ℝ} {t : ℝ}
    (hγ : letI := cs h; MDifferentiableWithinAt (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ s t) :
    letI := cs h
    HasDerivWithinAt (fun u => f (h (γ u))) (fderiv ℝ f' (ψq (h (γ t)) (h (γ t)))
      (mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ s t (1:ℝ) : E 3)) s t := by
  letI := cs h
  have H : HasFDerivWithinAt (fun u => ψq (h (γ t)) (h (γ u)))
      (mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ s t : ℝ →L[ℝ] E 3) s t := by
    have := hγ.hasMFDerivWithinAt.2
    simp only [mfld_simps] at this
    exact this
  have H2 := (df _).hasFDerivAt.comp_hasFDerivWithinAt t H
  have e : (fun u => f (h (γ u))) = f' ∘ fun u => ψq (h (γ t)) (h (γ u)) := by
    funext u
    change _ = f' (ψ _ _ _ _)
    rw [← hf (bb (h (γ t))), Φ_ψ]
  rw [e]
  exact H2.hasDerivWithinAt

/-- the separating functions -/
def fj (j : ℕ) (w : E 3) : ℝ := 1 / 2 * (1 - Real.cos (w 1)) * Real.cos (2 ^ j * w 2)
def Fj (j : ℕ) (q : X0 ε) : ℝ := 1 / 2 * (1 - cosT q.2.1) * cosT ((2 ^ j : ℕ) • q.2.2)

lemma Fj_Φ (j : ℕ) (b : Bool) (w : E 3) : Fj j (Φ ε b w) = fj j w := by
  simp only [Fj, Φ, fj, cosT_coe]
  rw [← AddCircle.coe_nsmul, cosT_coe, nsmul_eq_mul]
  push_cast; rfl

lemma fj_der (j : ℕ) (w : E 3) : HasFDerivAt (fj j)
    ((1 / 2 * Real.sin (w 1) * Real.cos (2 ^ j * w 2)) • (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ) -
      (1 / 2 * (1 - Real.cos (w 1)) * (2 ^ j * Real.sin (2 ^ j * w 2))) •
        (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) w := by
  have h1 : HasFDerivAt (fun w : E 3 => w 1) (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ) w :=
    (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun w : E 3 => w 2) (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ) w :=
    (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).hasFDerivAt
  have := ((h1.cos.const_sub 1).const_mul (1/2)).mul (h2.const_mul (2 ^ j)).cos
  refine HasFDerivAt.congr_fderiv this ?_
  ext v
  simp
  ring

lemma fj_diff (j : ℕ) : Differentiable ℝ (fj j) := fun w => (fj_der j w).differentiableAt

/-- the functions are `1`-Lipschitz for the metric -/
lemma fj_bound {N : ℝ} (hN : N ^ 2 * ε = 1) {j : ℕ} (hj : (2:ℝ) ^ j ≤ N) (q0 q : X0 ε) (v : E 3) :
    (fderiv ℝ (fj j) (ψq q0 q) v) ^ 2 ≤ Gf N q v v := by
  rw [(fj_der j _).fderiv, Gf_apply]
  set w := ψq q0 q with hw
  have hQ : Qt N q.2.1 = Qf N (w 1) := by
    rw [← Qt_coe]; congr 1; exact (L_coe _ _).symm
  have hP := Pf_ge' hN q
  rw [hQ]
  have hQ1 : Qf N (w 1) = 1 + N ^ 2 * (1 - Real.cos (w 1)) ^ 2 := rfl
  have hp : (0:ℝ) < 2 ^ j := by positivity
  have p1 : ∀ i, (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) v = v i := fun _ => rfl
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, p1, smul_eq_mul]
  set c := Real.cos (w 1)
  set s := Real.sin (w 1)
  set c' := Real.cos (2 ^ j * w 2)
  set s' := Real.sin (2 ^ j * w 2)
  have a1 : (s * c') ^ 2 ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h2 : c' ^ 2 ≤ 1 := Real.cos_sq_le_one _
    calc (s * c') ^ 2 = s ^ 2 * c' ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have a2 : (2 ^ j * s') ^ 2 ≤ N ^ 2 := by
    have h1 : s' ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h2 : ((2:ℝ) ^ j) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hp.le hj 2
    calc (2 ^ j * s') ^ 2 = (2 ^ j) ^ 2 * s' ^ 2 := by ring
      _ ≤ N ^ 2 * 1 := mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
      _ = N ^ 2 := mul_one _
  have b1 : (s * c' * v 1) ^ 2 ≤ v 1 ^ 2 := by
    calc (s * c' * v 1) ^ 2 = (s * c') ^ 2 * v 1 ^ 2 := by ring
      _ ≤ 1 * v 1 ^ 2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
      _ = v 1 ^ 2 := one_mul _
  have b2 : ((1 - c) * (2 ^ j * s') * v 2) ^ 2 ≤ N ^ 2 * (1 - c) ^ 2 * v 2 ^ 2 := by
    calc ((1 - c) * (2 ^ j * s') * v 2) ^ 2 = (2 ^ j * s') ^ 2 * ((1 - c) ^ 2 * v 2 ^ 2) := by ring
      _ ≤ N ^ 2 * ((1 - c) ^ 2 * v 2 ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = _ := by ring
  have b3 : v 1 ^ 2 ≤ Pf N q.1 * (v 1 * v 1) := by nlinarith [mul_self_nonneg (v 1)]
  have b4 : N ^ 2 * (1 - c) ^ 2 * v 2 ^ 2 ≤ Pf N q.1 * Qf N (w 1) * (v 2 * v 2) := by
    have h0 : 0 ≤ N ^ 2 * (1 - c) ^ 2 := by positivity
    have h1 : N ^ 2 * (1 - c) ^ 2 ≤ Qf N (w 1) := by rw [hQ1]; linarith
    have h2 : N ^ 2 * (1 - c) ^ 2 ≤ Pf N q.1 * Qf N (w 1) := by nlinarith
    calc N ^ 2 * (1 - c) ^ 2 * v 2 ^ 2 ≤ Pf N q.1 * Qf N (w 1) * v 2 ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  nlinarith [sq_nonneg (s * c' * v 1 + (1 - c) * (2 ^ j * s') * v 2), mul_self_nonneg (v 0),
    sq_nonneg (s * c' * v 1 - (1 - c) * (2 ^ j * s') * v 2), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- the separated points -/
def pt (ε : ℝ) [hε : Fact (0 < ε)] (i : ℕ) : X0 ε :=
  (⟨0, le_rfl, hε.out.le⟩, ((Real.pi : ℝ) : T), ((Real.pi / 2 ^ i : ℝ) : T))

lemma Fj_pt (i j : ℕ) : Fj j (pt ε i) = Real.cos (2 ^ j * (Real.pi / 2 ^ i)) := by
  simp only [Fj, pt, cosT_coe]
  rw [← AddCircle.coe_nsmul, cosT_coe, nsmul_eq_mul, Real.cos_pi]
  push_cast; ring

lemma Fj_pt_self (j : ℕ) : Fj j (pt ε j) = -1 := by
  rw [Fj_pt, mul_div_cancel₀ _ (by positivity), Real.cos_pi]

lemma Fj_pt_lt {i j : ℕ} (hij : i < j) : Fj j (pt ε i) = 1 := by
  rw [Fj_pt]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have : (2:ℝ) ^ (i + k + 1) * (Real.pi / 2 ^ i) = ((2 ^ k : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp; ring
  rw [this, Real.cos_nat_mul_two_pi]

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter MeasureTheory

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)]

/-- `C^1` curves in the slab, read in the coordinates centred at each of their points -/
def Cg (c : ℝ → X0 ε) : Prop := ContinuousOn c (Icc 0 1) ∧
  ∀ t ∈ Icc (0:ℝ) 1, ContDiffWithinAt ℝ 1 (fun u => ψq (c t) (c u)) (Icc 0 1) t

/-- velocity -/
def dc (c : ℝ → X0 ε) (t : ℝ) : E 3 := fderivWithin ℝ (fun u => ψq (c t) (c u)) (Icc 0 1) t 1

/-- length -/
def len (N : ℝ) (c : ℝ → X0 ε) : ENNReal :=
  ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal √(Gf N (c t) (dc c t) (dc c t))

/-- the distance on the slab -/
def ρ0 (N : ℝ) (x y : X0 ε) : ENNReal :=
  ⨅ (c : ℝ → X0 ε) (_ : Cg c ∧ c 0 = x ∧ c 1 = y), len N c

lemma ρ0_le {N : ℝ} {c : ℝ → X0 ε} (hc : Cg c) : ρ0 N (c 0) (c 1) ≤ len N c :=
  iInf₂_le c ⟨hc, rfl, rfl⟩

/-- the separating functions are `1`-Lipschitz -/
lemma ρ0_ge {N : ℝ} (hN : N ^ 2 * ε = 1) {j : ℕ} (hj : (2:ℝ) ^ j ≤ N) (x y : X0 ε) :
    ENNReal.ofReal |Fj j y - Fj j x| ≤ ρ0 N x y := by
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨⟨hc1, hc2⟩, rfl, rfl⟩ := hc
  have e : ∀ t, (fun u => Fj j (c u)) = fj j ∘ fun u => ψq (c t) (c u) := by
    intro t
    funext u
    change _ = fj j (ψ _ _ _ _)
    rw [← Fj_Φ (ε := ε) j (bb (c t)), Φ_ψ]
  have hs : ContDiff ℝ 1 (fj j) := by unfold fj; fun_prop
  have hD : ContDiffOn ℝ 1 (fun u => Fj j (c u)) (Icc 0 1) := by
    intro t ht
    rw [e t]
    exact hs.contDiffAt.comp_contDiffWithinAt t (hc2 t ht)
  have H := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hD zero_le_one
  rw [← Real.enorm_eq_ofReal_abs]
  refine H.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
  have h1 := ((hc2 t ht).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have h2 := (fj_diff j (ψq (c t) (c t))).hasFDerivAt.comp_hasFDerivWithinAt t h1
  rw [← e t] at h2
  have h3 := h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [h3, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt (fj_bound hN hj (c t) (c t) (dc c t)))

/-- a coordinate segment -/
def sgm (b : Bool) (z v : E 3) (t : ℝ) : X0 ε := Φ ε b (z + t • v)

lemma sgm_aux (z v : E 3) (t : ℝ) : HasFDerivWithinAt (fun u : ℝ => z + u • v)
    ((1 : ℝ →L[ℝ] ℝ).smulRight v) (Icc 0 1) t :=
  (((1 : ℝ →L[ℝ] ℝ).hasFDerivAt.smul_const v).const_add z).hasFDerivWithinAt

/-- length of a coordinate segment -/
lemma seg_le {N K : ℝ} (b : Bool) (z v : E 3)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (z + t • v) 0 ∧ (z + t • v) 0 < ε)
    (hK : ∀ t ∈ Icc (0:ℝ) 1, Gf N (Φ ε b (z + t • v)) v v ≤ K ^ 2) (hK0 : 0 ≤ K) :
    ρ0 N (Φ ε b z) (Φ ε b (z + v)) ≤ ENNReal.ofReal K := by
  have hm : MapsTo (fun u : ℝ => z + u • v) (Icc 0 1) HS := fun t ht => (hz t ht).1
  have hC : Cg (sgm (ε := ε) b z v) := by
    refine ⟨((Φ_cont b).comp (by fun_prop)).continuousOn, fun t ht => ?_⟩
    have H := trans_smooth b (bb (sgm (ε := ε) b z v t)) (aa (sgm (ε := ε) b z v t).2.1)
      (aa (sgm (ε := ε) b z v t).2.2) (hz t ht).1 (hz t ht).2 (mem_cq _)
    have H' := H.of_le (m := 1) (by exact_mod_cast le_top)
    have a : ContDiffWithinAt ℝ 1 (fun u : ℝ => z + u • v) (Icc 0 1) t :=
      (by fun_prop : ContDiff ℝ 1 fun u : ℝ => z + u • v).contDiffWithinAt
    exact ContDiffWithinAt.comp (f := fun u : ℝ => z + u • v) t H' a hm
  have h0 : sgm (ε := ε) b z v 0 = Φ ε b z := by simp [sgm]
  have h1 : sgm (ε := ε) b z v 1 = Φ ε b (z + v) := by simp [sgm]
  rw [← h0, ← h1]
  refine (ρ0_le hC).trans ?_
  have : len N (sgm (ε := ε) b z v) ≤ ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal K := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have H := trans_deriv b (bb (sgm (ε := ε) b z v t)) (aa (sgm (ε := ε) b z v t).2.1)
      (aa (sgm (ε := ε) b z v t).2.2) (hz t ht).1 (hz t ht).2 (mem_cq _)
    have H2 := HasFDerivWithinAt.comp (f := fun u : ℝ => z + u • v) t H (sgm_aux z v t) hm
    have H3 : dc (sgm (ε := ε) b z v) t = J (sn b (bb (sgm (ε := ε) b z v t))) v := by
      have H4 := H2.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have H5 := congrArg (fun L : ℝ →L[ℝ] E 3 => L 1) H4
      refine Eq.trans H5 ?_
      simp
    rw [H3, Gf_J N _ (sn_sq _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.sqrt_le_left hK0]
    exact hK t ht
  refine this.trans ?_
  simp

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter Bundle

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)] {Z : Type}

lemma dsymm [TopologicalSpace Z] (h : Z ≃ₜ X0 ε) (p : Z) {z : E 3}
    (hz : letI := cs h; z ∈ (extChartAt (𝓡∂ 3) p).target) :
    letI := cs h
    HasMFDerivWithinAt (𝓡 3) (𝓡∂ 3) (extChartAt (𝓡∂ 3) p).symm (extChartAt (𝓡∂ 3) p).target z
      (J (sn (bb (h p)) (bb (Φ ε (bb (h p)) z)))) := by
  letI := cs h
  obtain ⟨z0, z1⟩ := ext_target h p hz
  have hq2 : h ((extChartAt (𝓡∂ 3) p).symm z) = Φ ε (bb (h p)) z := by
    rw [ext_symm h p z0, h.apply_symm_apply]
  have H := (core_deriv h p ((extChartAt (𝓡∂ 3) p).symm z) z0 z1 (by rw [hq2]; exact mem_cq _)).mono
    (range_I ▸ extChartAt_target_subset_range (I := 𝓡∂ 3) p)
  rw [hq2] at H
  refine ⟨(continuousOn_extChartAt_symm (I := 𝓡∂ 3) p) z hz, ?_⟩
  exact HasFDerivWithinAt.mono H inter_subset_left

variable [MetricSpace Z]

lemma metric_eq {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) (p : Z) {z : E 3}
    (hz : letI := cs h; z ∈ (extChartAt (𝓡∂ 3) p).target) :
    letI := cs h
    haveI := mf h
    metricInChart (gm hN h) p z = mod (Pf N) (Qf N) z := by
  letI := cs h
  haveI := mf h
  obtain ⟨z0, z1⟩ := ext_target h p hz
  have hq2 : h ((extChartAt (𝓡∂ 3) p).symm z) = Φ ε (bb (h p)) z := by
    rw [ext_symm h p z0, h.apply_symm_apply]
  have hd := (dsymm h p hz).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_extChartAt_target p z hz))
  ext i j
  have e : metricInChart (gm hN h) p z i j = Gf N (h ((extChartAt (𝓡∂ 3) p).symm z))
      (J (sn (bb (h p)) (bb (Φ ε (bb (h p)) z))) (axis i))
      (J (sn (bb (h p)) (bb (Φ ε (bb (h p)) z))) (axis j)) :=
    congrArg₂ (fun v w : E 3 => Gf N (h ((extChartAt (𝓡∂ 3) p).symm z)) v w)
      (DFunLike.congr_fun hd (axis i)) (DFunLike.congr_fun hd (axis j))
  rw [e, hq2, Gf_J N _ (sn_sq _ _), Gf_Φ hN _ z0 z1]
  fin_cases i <;> fin_cases j <;> simp [B_apply, axis, mod]

/-- the two lower bounds of the statement -/
theorem lower {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    haveI := mf h
    LowerBounds (gm hN h) 0 (-1) := by
  letI := cs h
  haveI := mf h
  intro p
  have hs : UniqueDiffOn ℝ (extChartAt (𝓡∂ 3) p).target := uniqueDiffOn_extChartAt_target p
  have hmem : extChartAt (𝓡∂ 3) p p ∈ (extChartAt (𝓡∂ 3) p).target := mem_extChartAt_target p
  refine model_lower (P := Pf N) (P1 := Pf1 N) (P2 := Pf2 N) (Q := Qf N) (Q1 := Qf1 N) (Q2 := Qf2 N)
    hs (Pf_der N) (Pf1_der N) (Qf_der N) (Qf1_der N) ?_ (Qf_ge N) ?_ (fun t u => curv N t u) ?_ ?_ ?_ hmem
  · intro z hz
    obtain ⟨h0, h1⟩ := ext_target h p hz
    exact lt_of_lt_of_le one_pos (Pf_ge h0 (by nlinarith [sq_nonneg N]))
  · intro t; unfold Pf2; nlinarith [sq_nonneg N]
  · simp [Pf]
  · simp [Pf1]
  · intro z hz; exact metric_eq hN h p hz

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter Bundle MeasureTheory

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)] {Z : Type} [TopologicalSpace Z]

abbrev rb {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    RiemannianBundle (TangentSpace (𝓡∂ 3) : Z → Type) :=
  letI := cs h
  haveI := mf h
  ⟨(gm hN h).toRiemannianMetric⟩

/-- the Riemannian distance on `Z` -/
def ρ {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) (a b : Z) : ENNReal :=
  letI := cs h
  letI := rb hN h
  Manifold.riemannianEDist (𝓡∂ 3) a b

lemma nrm {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) :
    letI := cs h
    letI := rb hN h
    ∀ (q : Z) (v : TangentSpace (𝓡∂ 3) q), ‖v‖ₑ = ENNReal.ofReal √(Gf N (h q) v v) := by
  letI := cs h
  letI := rb hN h
  intro q v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

lemma mfd (h : Z ≃ₜ X0 ε) {γ : ℝ → Z} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hγ : letI := cs h; MDifferentiableWithinAt (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ (Icc 0 1) t) :
    letI := cs h
    (mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ (Icc 0 1) t (1:ℝ) : E 3) = dc (h ∘ γ) t := by
  letI := cs h
  let A : ℝ →L[ℝ] E 3 := mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ (Icc 0 1) t
  have H : HasFDerivWithinAt (fun u => ψq (h (γ t)) (h (γ u))) A (Icc 0 1) t := by
    have := hγ.hasMFDerivWithinAt.2
    simp only [mfld_simps] at this
    exact this
  have K : dc (h ∘ γ) t = A 1 := congrArg (fun A : ℝ →L[ℝ] E 3 => A 1)
    (H.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
  exact K.symm

lemma Cg_iff (h : Z ≃ₜ X0 ε) (γ : ℝ → Z) :
    letI := cs h
    ContMDiffOn (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) 1 γ (Icc 0 1) ↔ Cg (h ∘ γ) := by
  letI := cs h
  constructor
  · intro H
    refine ⟨h.continuous.comp_continuousOn H.continuousOn, fun t ht => ?_⟩
    have := (contMDiffWithinAt_iff.1 (H t ht)).2
    simp only [mfld_simps] at this
    exact this
  · rintro ⟨H1, H2⟩ t ht
    rw [contMDiffWithinAt_iff]
    refine ⟨?_, ?_⟩
    · have : γ = h.symm ∘ (h ∘ γ) := by funext u; simp
      rw [this]
      exact h.symm.continuous.continuousAt.comp_continuousWithinAt (H1 t ht)
    · simp only [mfld_simps]
      exact H2 t ht

lemma len_eq {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) {γ : ℝ → Z}
    (hγ : letI := cs h; ContMDiffOn (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) 1 γ (Icc 0 1)) :
    letI := cs h
    letI := rb hN h
    Manifold.pathELength (𝓡∂ 3) γ 0 1 = len N (h ∘ γ) := by
  letI := cs h
  letI := rb hN h
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have H := mfd h ht ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
  change ‖mfderivWithin (modelWithCornersSelf ℝ ℝ) (𝓡∂ 3) γ (Icc 0 1) t (1:ℝ)‖ₑ = _
  rw [nrm hN h (γ t), H]
  rfl

/-- the Riemannian distance only depends on the coordinates -/
theorem ρ_eq {N : ℝ} (hN : N ^ 2 * ε = 1) (h : Z ≃ₜ X0 ε) (a b : Z) :
    ρ hN h a b = ρ0 N (h a) (h b) := by
  letI := cs h
  haveI := mf h
  letI := rb hN h
  apply le_antisymm
  · refine le_iInf₂ fun c hc => ?_
    obtain ⟨hc, c0, c1⟩ := hc
    have e : h ∘ (h.symm ∘ c) = c := by funext u; simp
    have hγ := (Cg_iff h (h.symm ∘ c)).2 (by rw [e]; exact hc)
    have H := Manifold.riemannianEDist_le_pathELength hγ (x := a) (y := b) (by simp [c0]) (by simp [c1])
      zero_le_one
    refine H.trans_eq ?_
    rw [len_eq hN h hγ, e]
  · refine le_of_forall_gt fun r hr => ?_
    obtain ⟨γ, rfl, rfl, hγ, hl⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
    rw [len_eq hN h hγ] at hl
    exact (ρ0_le ((Cg_iff h γ).1 hγ)).trans_lt hl

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter

namespace M212
noncomputable section
variable {ε : ℝ} [hε : Fact (0 < ε)]

lemma L0_mem (u : T) : 0 ≤ L 0 u ∧ L 0 u ≤ 2 * Real.pi := by
  have h1 := (AddCircle.equivIco (2 * Real.pi) 0 u).2
  exact ⟨h1.1, h1.2.le.trans_eq (zero_add _)⟩

lemma Pf_le {N : ℝ} (hN1 : 1 ≤ N) (t : ℝ) : Pf N t ≤ 3 / 2 := by
  unfold Pf
  nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg (sub_nonneg.2 (one_le_pow₀ hN1 : 1 ≤ N ^ 2)) (sq_nonneg t)]

lemma sq_bd {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 2 * Real.pi) : 3 / 2 * c ^ 2 ≤ 8 ^ 2 := by
  have := Real.pi_lt_d2
  have h2 : c ≤ 6.3 := by linarith
  nlinarith

lemma Gf_seg {N : ℝ} (hN : N ^ 2 * ε = 1) (b : Bool) {w : E 3} (h0 : 0 ≤ w 0) (h1 : w 0 < ε) (v : E 3) :
    Gf N (Φ ε b w) v v = v 0 ^ 2 + Pf N (w 0) * v 1 ^ 2 + Pf N (w 0) * Qf N (w 1) * v 2 ^ 2 := by
  rw [Gf_Φ hN b h0 h1]
  simp [B_apply]; ring

/-- the centre of the slab -/
def ctr (ε : ℝ) [hε : Fact (0 < ε)] : X0 ε := Φ ε false !₂[ε / 2, 0, 0]

/-- every point is joined to the centre by three short segments -/
lemma to_ctr {N : ℝ} (hN : N ^ 2 * ε = 1) (hN1 : 1 ≤ N) (x : X0 ε) :
    ∃ x1 x2 : X0 ε, ρ0 N x x1 ≤ ENNReal.ofReal 8 ∧ ρ0 N x1 x2 ≤ ENNReal.ofReal 8 ∧
      ρ0 N x2 (ctr ε) ≤ ENNReal.ofReal 8 := by
  have he := hε.out
  have he1 : ε ≤ 1 := by nlinarith [one_le_pow₀ hN1 (n := 2)]
  set b := bb x
  have c0 : 0 ≤ sg ε b x.1 := (sg_mem b x.1.2).1
  have c0' : sg ε b x.1 < ε := bb_lt x
  obtain ⟨c1, c1'⟩ := L0_mem x.2.1
  obtain ⟨c2, c2'⟩ := L0_mem x.2.2
  set s := sg ε b x.1 with hs
  set y := L 0 x.2.1 with hy
  set u := L 0 x.2.2 with hu
  have ex : Φ ε b !₂[s, y, u] = x := Φ_ψ b 0 0 x
  refine ⟨Φ ε b !₂[ε / 2, y, u], Φ ε b !₂[ε / 2, 0, u], ?_, ?_, ?_⟩
  · have e : (!₂[ε / 2, y, u] : E 3) = !₂[s, y, u] + !₂[ε / 2 - s, 0, 0] := by
      ext i; fin_cases i <;> simp
    have k : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ((!₂[s, y, u] : E 3) + t • (!₂[ε / 2 - s, 0, 0] : E 3)) 0 ∧
        ((!₂[s, y, u] : E 3) + t • (!₂[ε / 2 - s, 0, 0] : E 3)) 0 < ε := by
      intro t ht
      have : ((!₂[s, y, u] : E 3) + t • (!₂[ε / 2 - s, 0, 0] : E 3)) 0 = s + t * (ε / 2 - s) := by simp
      rw [this]
      obtain ⟨t0, t1⟩ := ht
      constructor <;> nlinarith
    nth_rewrite 1 [← ex]
    rw [e]
    refine seg_le b _ _ k (fun t ht => ?_) (by norm_num)
    rw [Gf_seg hN b (k t ht).1 (k t ht).2]
    simp
    nlinarith
  · have e : (!₂[ε / 2, 0, u] : E 3) = !₂[ε / 2, y, u] + !₂[0, -y, 0] := by
      ext i; fin_cases i <;> simp
    have k : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ((!₂[ε / 2, y, u] : E 3) + t • (!₂[0, -y, 0] : E 3)) 0 ∧
        ((!₂[ε / 2, y, u] : E 3) + t • (!₂[0, -y, 0] : E 3)) 0 < ε := by
      intro t _
      have : ((!₂[ε / 2, y, u] : E 3) + t • (!₂[0, -y, 0] : E 3)) 0 = ε / 2 := by simp
      rw [this]
      constructor <;> linarith
    rw [e]
    refine seg_le b _ _ k (fun t ht => ?_) (by norm_num)
    rw [Gf_seg hN b (k t ht).1 (k t ht).2]
    simp
    have h1 := Pf_le hN1 (ε / 2)
    have h2 := sq_bd c1 c1'
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]
  · have e : (!₂[ε / 2, 0, 0] : E 3) = !₂[ε / 2, 0, u] + !₂[0, 0, -u] := by
      ext i; fin_cases i <;> simp
    have k : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ((!₂[ε / 2, 0, u] : E 3) + t • (!₂[0, 0, -u] : E 3)) 0 ∧
        ((!₂[ε / 2, 0, u] : E 3) + t • (!₂[0, 0, -u] : E 3)) 0 < ε := by
      intro t _
      have : ((!₂[ε / 2, 0, u] : E 3) + t • (!₂[0, 0, -u] : E 3)) 0 = ε / 2 := by simp
      rw [this]
      constructor <;> linarith
    have ec : ctr ε = Φ ε b !₂[ε / 2, 0, 0] := by
      unfold ctr Φ
      have : ∀ b', sg ε b' (ε / 2) = ε / 2 := by intro b'; cases b' <;> simp [sg]; ring
      simp [this]
    rw [ec, e]
    refine seg_le b _ _ k (fun t ht => ?_) (by norm_num)
    rw [Gf_seg hN b (k t ht).1 (k t ht).2]
    simp [Qf]
    have h1 := Pf_le hN1 (ε / 2)
    have h2 := sq_bd c2 c2'
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)]

end
end M212
end

section
open scoped Manifold ContDiff Topology
open OMA.S_mo_212452 Set Filter Bundle GromovHausdorff

namespace M212
noncomputable section

/-- the Riemannian distance makes the slab an extended metric space, with the same topology -/
abbrev EM {ε : ℝ} [hε : Fact (0 < ε)] {N : ℝ} (hN : N ^ 2 * ε = 1) : EMetricSpace (X0 ε) :=
  letI := cs (Homeomorph.refl (X0 ε))
  haveI := mf (Homeomorph.refl (X0 ε))
  letI := rb hN (Homeomorph.refl (X0 ε))
  haveI : IsContinuousRiemannianBundle (E 3) (TangentSpace (𝓡∂ 3) : X0 ε → Type) :=
    ⟨⟨fun q => Gf N q, (gm_smooth hN (Homeomorph.refl (X0 ε))).continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric (𝓡∂ 3) (X0 ε)

/-- thickness -/
def ee (n : ℕ) : ℝ := (((2:ℝ) ^ n) ^ 2)⁻¹
instance ee_pos (n : ℕ) : Fact (0 < ee n) := ⟨by unfold ee; positivity⟩
lemma hee (n : ℕ) : ((2:ℝ) ^ n) ^ 2 * ee n = 1 := mul_inv_cancel₀ (by positivity)
lemma one_le_two_pow' (n : ℕ) : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)

/-- the `n`-th slab, with its Riemannian distance -/
def Sl (n : ℕ) : Type := X0 (ee n)

/-- the identity -/
def toS (n : ℕ) (x : X0 (ee n)) : Sl n := x

abbrev emS (n : ℕ) : EMetricSpace (Sl n) := EM (hee n)

lemma edS (n : ℕ) (a b : Sl n) : (letI := emS n; edist a b) = ρ0 (2 ^ n) (ε := ee n) a b :=
  ρ_eq (hee n) (Homeomorph.refl (X0 (ee n))) a b

lemma bdS (n : ℕ) (a b : Sl n) : (letI := emS n; edist a b) ≤ ENNReal.ofReal 48 := by
  letI := emS n
  have k : ∀ x : Sl n, edist x (toS n (ctr (ee n))) ≤ ENNReal.ofReal 24 := by
    intro x
    obtain ⟨x1, x2, h1, h2, h3⟩ := to_ctr (hee n) (one_le_two_pow' n) x
    have h1' : edist x (toS n x1) ≤ ENNReal.ofReal 8 := (edS n x (toS n x1)).trans_le h1
    have h2' : edist (toS n x1) (toS n x2) ≤ ENNReal.ofReal 8 :=
      (edS n (toS n x1) (toS n x2)).trans_le h2
    have h3' : edist (toS n x2) (toS n (ctr (ee n))) ≤ ENNReal.ofReal 8 :=
      (edS n (toS n x2) (toS n (ctr (ee n)))).trans_le h3
    refine (edist_triangle4 x (toS n x1) (toS n x2) (toS n (ctr (ee n)))).trans ?_
    refine (add_le_add (add_le_add h1' h2') h3').trans_eq ?_
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num
  have kb := k b
  rw [edist_comm] at kb
  refine (edist_triangle a (toS n (ctr (ee n))) b).trans ((add_le_add (k a) kb).trans_eq ?_)
  rw [← ENNReal.ofReal_add] <;> norm_num

instance msS (n : ℕ) : MetricSpace (Sl n) :=
  letI := emS n
  EMetricSpace.toMetricSpace fun x y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bdS n x y)

lemma edS' (n : ℕ) (a b : Sl n) : edist a b = ρ0 (2 ^ n) (ε := ee n) a b := edS n a b

/-- the identity, as a homeomorphism to the product topology -/
def hS (n : ℕ) : Sl n ≃ₜ X0 (ee n) where
  toEquiv := Equiv.refl _
  continuous_toFun := (continuous_id : Continuous (id : X0 (ee n) → X0 (ee n)))
  continuous_invFun := (continuous_id : Continuous (id : X0 (ee n) → X0 (ee n)))

instance (n : ℕ) : CompactSpace (Sl n) := (hS n).symm.compactSpace
instance (n : ℕ) : Nonempty (Sl n) := ⟨(ctr (ee n) : X0 (ee n))⟩

/-- the counterexample sequence -/
def Aseq (n : ℕ) : GHSpace := toGHSpace (Sl n)

def φiso (n : ℕ) : (Aseq n).Rep ≃ᵢ Sl n :=
  Classical.choice (toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (Aseq n).toGHSpace_rep)

def hR (n : ℕ) : (Aseq n).Rep ≃ₜ X0 (ee n) := (φiso n).toHomeomorph.trans (hS n)

lemma edR (n : ℕ) (a b : (Aseq n).Rep) : edist a b = ρ (hee n) (hR n) a b := by
  rw [ρ_eq, ← (φiso n).edist_eq a b]
  exact edS' n _ _

theorem adm (n : ℕ) : Admissible 3 48 0 (-1) (Aseq n) := by
  refine ⟨fun x y => ?_, cs (hR n), mf (hR n), gm (hee n) (hR n), ?_, lower (hee n) (hR n)⟩
  · rw [← edist_le_ofReal (by norm_num), ← (φiso n).edist_eq]
    exact bdS n _ _
  · letI := cs (hR n)
    haveI := mf (hR n)
    letI := rb (hee n) (hR n)
    exact (⟨fun a b => edR n a b⟩ : IsRiemannianManifold (𝓡∂ 3) (Aseq n).Rep)

/-- the separated points -/
def qpt (n : ℕ) (i : Fin n) : (Aseq n).Rep := (φiso n).symm (toS n (pt (ee n) i))

lemma sep (n : ℕ) (i j : Fin n) (hij : i ≠ j) : 2 ≤ dist (qpt n i) (qpt n j) := by
  have key : ∀ i j : Fin n, i < j → 2 ≤ dist (qpt n i) (qpt n j) := by
    intro i j hij
    have h1 := ρ0_ge (hee n) (j := j) (pow_le_pow_right₀ one_le_two j.2.le) (pt (ee n) i) (pt (ee n) j)
    rw [Fj_pt_self, Fj_pt_lt (show (i:ℕ) < j from hij)] at h1
    have h2 : edist (qpt n i) (qpt n j) = ρ0 (2 ^ n) (pt (ee n) i) (pt (ee n) j) := by
      unfold qpt
      rw [(φiso n).symm.edist_eq]
      exact edS' n _ _
    rw [← h2, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    have h3 : |(-1:ℝ) - 1| = 2 := by norm_num
    rwa [h3] at h1
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [dist_comm]; exact key j i h

end
end M212
end

/-- the sequence of thin slabs refutes the statement (`m = 3`, `diam = 48`, `r = 0`, `b = -1`) -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212452.main) := fun H =>
  M212.no_limit M212.Aseq M212.qpt M212.sep (H 3 48 0 (-1) M212.Aseq M212.adm)
