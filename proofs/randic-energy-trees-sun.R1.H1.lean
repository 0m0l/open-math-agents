import OMAReductions.R_randic_energy_trees_sun_R1
import Mathlib

/-!
Step H1 of the reduction: for odd n every tree has Randic energy at most that of the sun. The rank hypothesis of H1 is not used.

Let R be the Randic matrix, n = 2p + 1, s = 1/X^2.
1. Elimination from the leaves of a rooted tree: |det (X + i R)| = X^n * prod h_v, with h_v = 1 + (s/d_v) * sum of 1/(d_c h_c) over the children c.
2. A vertex has type U if none of its children has type U. For odd n some root has type U, and each other U vertex belongs to its parent,
   so prod h_v is a product over the vertices that have a child of type U.
3. Each such factor is bounded by an explicit function of s; the correction terms of the children telescope.
4. The bound is integrated through antiderivatives in X (Coulson), without improper integrals: the energy is at most 2 + sqrt 2 * (p - 1),
   which the reduction proves to be a lower bound for the sun.
-/

section

/-! Randic energy of trees, odd n: definitions and interfaces. -/

namespace Ran
open Finset Matrix

noncomputable def sg (s : ℝ) : ℝ := s / (2 + s)
noncomputable def gg (s : ℝ) : ℝ := 1 + sg s
noncomputable def PP (s : ℝ) : ℝ := 1 + s / 2
noncomputable def xx (s a : ℝ) : ℝ := s * max (a - 1 / (2 + s)) 0 / gg s
noncomputable def qq (ν σ : ℝ) : ℝ := 27 / 25 - 54 / 25 * σ + ν ^ 2 * (91 / 50 * σ ^ 2 - 312 / 125 * σ ^ 4)

/-- the Randic matrix -/
noncomputable def rm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0

/-- a parent function with a depth -/
structure Rooted (n : ℕ) where
  r : Fin n
  par : Fin n → Fin n
  dep : Fin n → ℕ
  hlt : ∀ v, v ≠ r → dep (par v) < dep v

namespace Rooted
variable {n : ℕ} (R : Rooted n)

def ch (u : Fin n) : Finset (Fin n) := univ.filter fun v => v ≠ R.r ∧ R.par v = u

def Of (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.Adj u v ↔ (u ≠ R.r ∧ v = R.par u) ∨ (v ≠ R.r ∧ u = R.par v)

def deg (v : Fin n) : ℕ := (R.ch v).card + if v = R.r then 0 else 1

def top : ℕ := univ.sup R.dep

lemma mem_ch {u v : Fin n} : v ∈ R.ch u ↔ v ≠ R.r ∧ R.par v = u := by simp [ch]

lemma meas {u v : Fin n} (h : v ∈ R.ch u) : R.top - R.dep v < R.top - R.dep u := by
  rw [mem_ch] at h
  have h1 := R.hlt v h.1
  rw [h.2] at h1
  have h2 : R.dep v ≤ R.top := Finset.le_sup (f := R.dep) (mem_univ v)
  omega

noncomputable def hh (s : ℝ) (v : Fin n) : ℝ :=
  1 + s / R.deg v * ∑ c ∈ (R.ch v).attach, 1 / (R.deg c.1 * hh s c.1)
termination_by R.top - R.dep v
decreasing_by exact R.meas c.2

noncomputable def aa (s : ℝ) (c : Fin n) : ℝ := 1 / (R.deg c * R.hh s c)

lemma hh_eq (s : ℝ) (v : Fin n) : R.hh s v = 1 + s / R.deg v * ∑ c ∈ R.ch v, R.aa s c := by
  rw [hh]
  simp only [aa]
  rw [Finset.sum_attach (R.ch v) (fun c => 1 / ((R.deg c : ℝ) * R.hh s c))]

lemma hh_pos {s : ℝ} (hs : 0 < s) (v : Fin n) : 0 < R.hh s v := by
  induction hm : R.top - R.dep v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [hh_eq]
    have : 0 ≤ ∑ c ∈ R.ch v, R.aa s c := by
      refine sum_nonneg fun c hc => ?_
      have := ih _ (hm ▸ R.meas hc) c rfl
      unfold aa
      positivity
    positivity

/-- type U: no child of type U -/
def isU (v : Fin n) : Prop := ∀ c : {c // c ∈ R.ch v}, ¬ isU c.1
termination_by R.top - R.dep v
decreasing_by exact R.meas c.2

lemma isU_iff (v : Fin n) : R.isU v ↔ ∀ c ∈ R.ch v, ¬ R.isU c := by
  rw [isU]
  exact ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.1 c.2⟩

end Rooted

/-- L2: the elimination -/
def IElim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R : Rooted n), R.Of G → ∀ X : ℝ, 0 < X →
    Complex.normSq (Matrix.det ((X : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (rm G).map (algebraMap ℝ ℂ)))
      = (X ^ n * ∏ v, R.hh (1 / X ^ 2) v) ^ 2

/-- L3: the bound of the product over a suitable root -/
def IComb : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Odd n → ∀ (G : SimpleGraph (Fin n)), G.IsTree →
    ∃ R : Rooted n, R.Of G ∧ ∃ (m K : ℕ) (ν : Fin m → ℝ), 2 * m + K + 1 = n ∧
      ∀ s : ℝ, 0 < s → ∏ v, R.hh s v
        ≤ gg s ^ (K + 1) * PP s ^ m * Real.exp (∑ i, ν i * sg s * qq (ν i) (sg s))

/-- steps 4-8 -/
def ILoc : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ (w m : ℕ), 1 ≤ w → ∀ (q : Fin w → ℕ) (b : Fin m → ℝ) (c : (i : Fin w) → Fin (q i) → ℝ),
    (∀ j, 0 < b j) → (∀ i j, 0 < c i j) → ∀ (h : Fin w → ℝ) (hv a : ℝ),
    (∀ i, h i = 1 + s / ((q i : ℝ) + 1) * ∑ j, c i j) →
    hv = 1 + s / ((m : ℝ) + w + 1) * (∑ j, b j + ∑ i, 1 / (((q i : ℝ) + 1) * h i)) →
    a = 1 / (((m : ℝ) + w + 1) * hv) →
    hv * (∏ i, h i) * (1 + xx s a) ≤ gg s ^ (w - 1) * PP s
      * Real.exp ((m : ℝ) / (m + 2) * sg s * qq ((m : ℝ) / (m + 2)) (sg s))
      * (∏ j, (1 + xx s (b j))) * ∏ i, ∏ j, (1 + xx s (c i j))

end Ran

end

section

namespace Ran.Cert

noncomputable def Pa_0_c0 (t : ℝ) : ℝ :=
  (243/100 : ℝ) * t^0 + (-261/100 : ℝ) * t^1 + (91/200 : ℝ) * t^2 + (3/8 : ℝ) * t^3 + (-78/125 : ℝ) * t^4 + (1/12 : ℝ) * t^5

theorem Pa_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pa_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pa_0_c0 t =
      (243/100 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (477/50 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (2863/200 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (519/50 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (3201/1000 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (41/375 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold Pa_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (243/100 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (477/50 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2863/200 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (519/50 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3201/1000 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (41/375 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def Pa_0_c1 (t : ℝ) : ℝ :=
  (243/50 : ℝ) * t^0 + (-261/50 : ℝ) * t^1 + (273/100 : ℝ) * t^2 + (3/2 : ℝ) * t^3 + (-468/125 : ℝ) * t^4 + (1/2 : ℝ) * t^5

theorem Pa_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pa_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pa_0_c1 t =
      (243/50 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (477/25 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (609/20 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (2697/100 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (5433/500 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (313/500 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold Pa_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (243/50 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (477/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (609/20 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2697/100 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5433/500 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (313/500 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def Pa_0_c2 (t : ℝ) : ℝ :=
  (243/100 : ℝ) * t^0 + (-261/100 : ℝ) * t^1 + (819/200 : ℝ) * t^2 + (9/8 : ℝ) * t^3 + (-702/125 : ℝ) * t^4 + (3/4 : ℝ) * t^5

theorem Pa_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pa_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pa_0_c2 t =
      (243/100 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (477/50 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (3591/200 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (441/20 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (10629/1000 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (87/500 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold Pa_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (243/100 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (477/50 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3591/200 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (441/20 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10629/1000 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (87/500 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem Pa_0 (nu t : ℝ) (h1 : (1/3 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ t + nu*t^3/2 + nu^2*t^5/3 + qq nu t := by
  have u1 : 0 ≤ nu - (1/3 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : t + nu*t^3/2 + nu^2*t^5/3 + qq nu t =
      (nu - (1/3 : ℝ))^0 * ((1 : ℝ) - nu)^2 * Pa_0_c0 t +
      (nu - (1/3 : ℝ))^1 * ((1 : ℝ) - nu)^1 * Pa_0_c1 t +
      (nu - (1/3 : ℝ))^2 * ((1 : ℝ) - nu)^0 * Pa_0_c2 t := by
    unfold qq Pa_0_c0 Pa_0_c1 Pa_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 2)) (Pa_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 1)) (Pa_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 0)) (Pa_0_c2_nn t h3 h4)))

theorem Pa_pos (nu t : ℝ) (h1 : 1/3 ≤ nu) (h2 : nu ≤ 1) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ t + nu*t^3/2 + nu^2*t^5/3 + qq nu t := by
  exact Pa_0 nu t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def Pb_0_c0 (t : ℝ) : ℝ :=
  (18/25 : ℝ) * t^0 + (453/50 : ℝ) * t^1 + (223/150 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-187/125 : ℝ) * t^4 + (9/2 : ℝ) * t^5 + (8 : ℝ) * t^6 + (3 : ℝ) * t^7 + (1/3 : ℝ) * t^8

theorem Pb_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_0_c0 t =
      (4608/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (65856/25 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (200608/15 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (891952/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (7131808/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (21402716/375 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (4407228/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (1550682/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (240193/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4608/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (65856/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (200608/15 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (891952/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7131808/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21402716/375 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4407228/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1550682/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (240193/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_0_c1 (t : ℝ) : ℝ :=
  (72/25 : ℝ) * t^0 + (537/50 : ℝ) * t^1 + (223/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-1122/125 : ℝ) * t^4 + (9/2 : ℝ) * t^5 + (30 : ℝ) * t^6 + (15 : ℝ) * t^7 + (2 : ℝ) * t^8

theorem Pb_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_0_c1 t =
      (18432/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (181824/25 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (770944/25 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (1871952/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (14328048/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (14155252/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (8800308/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (3153762/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (502908/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (18432/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (181824/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (770944/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1871952/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14328048/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14155252/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8800308/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3153762/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (502908/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_0_c2 (t : ℝ) : ℝ :=
  (18/5 : ℝ) * t^0 + (-21/5 : ℝ) * t^1 + (446/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-2244/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (33 : ℝ) * t^6 + (24 : ℝ) * t^7 + (4 : ℝ) * t^8

theorem Pb_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_0_c2 t =
      (4608/5 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (34176/5 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (579584/25 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (1211664/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (8626896/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (8420984/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (5349276/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (1985904/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (330816/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4608/5 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (34176/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (579584/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1211664/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8626896/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8420984/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5349276/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1985904/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (330816/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_0_c3 (t : ℝ) : ℝ :=
  (36/25 : ℝ) * t^0 + (-147/25 : ℝ) * t^1 + (892/75 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-1496/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (10 : ℝ) * t^6 + (12 : ℝ) * t^7 + (8/3 : ℝ) * t^8

theorem Pb_0_c3_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_0_c3 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_0_c3 t =
      (9216/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (54912/25 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (436096/75 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (245936/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (1606064/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (4877608/375 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (1116144/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (441216/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (76544/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9216/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (54912/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (436096/75 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (245936/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1606064/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4877608/375 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1116144/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (441216/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (76544/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_0 (nu t : ℝ) (h1 : (1/3 : ℝ) ≤ nu) (h2 : nu ≤ (2/3 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (1/3 : ℝ) := by linarith
  have u2 : 0 ≤ (2/3 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (1/3 : ℝ))^0 * ((2/3 : ℝ) - nu)^3 * Pb_0_c0 t +
      (nu - (1/3 : ℝ))^1 * ((2/3 : ℝ) - nu)^2 * Pb_0_c1 t +
      (nu - (1/3 : ℝ))^2 * ((2/3 : ℝ) - nu)^1 * Pb_0_c2 t +
      (nu - (1/3 : ℝ))^3 * ((2/3 : ℝ) - nu)^0 * Pb_0_c3 t := by
    unfold qq Pb_0_c0 Pb_0_c1 Pb_0_c2 Pb_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_0_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_0_c3_nn t h3 h4)))

noncomputable def Pb_1_c0 (t : ℝ) : ℝ :=
  (36/25 : ℝ) * t^0 + (-147/25 : ℝ) * t^1 + (892/75 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-1496/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (10 : ℝ) * t^6 + (12 : ℝ) * t^7 + (8/3 : ℝ) * t^8

theorem Pb_1_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/4 : ℝ)) : 0 ≤ Pb_1_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/4 : ℝ) - t := by linarith
  have e : Pb_1_c0 t =
      (2359296/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/4 : ℝ) - t)^8 +
      (3293184/5 : ℝ) * (t - (0 : ℝ))^1 * ((1/4 : ℝ) - t)^7 +
      (151257088/75 : ℝ) * (t - (0 : ℝ))^2 * ((1/4 : ℝ) - t)^6 +
      (89196032/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/4 : ℝ) - t)^5 +
      (503873024/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/4 : ℝ) - t)^4 +
      (1129764928/375 : ℝ) * (t - (0 : ℝ))^5 * ((1/4 : ℝ) - t)^3 +
      (183541344/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/4 : ℝ) - t)^2 +
      (53550576/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/4 : ℝ) - t)^1 +
      (7142984/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/4 : ℝ) - t)^0 := by
    unfold Pb_1_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2359296/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3293184/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (151257088/75 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (89196032/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (503873024/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1129764928/375 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (183541344/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (53550576/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7142984/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_1_c1 (t : ℝ) : ℝ :=
  (126/25 : ℝ) * t^0 + (-777/25 : ℝ) * t^1 + (1338/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-6732/125 : ℝ) * t^4 + (-45 : ℝ) * t^5 + (27 : ℝ) * t^6 + (48 : ℝ) * t^7 + (12 : ℝ) * t^8

theorem Pb_1_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/4 : ℝ)) : 0 ≤ Pb_1_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/4 : ℝ) - t := by linarith
  have e : Pb_1_c1 t =
      (8257536/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/4 : ℝ) - t)^8 +
      (10665984/5 : ℝ) * (t - (0 : ℝ))^1 * ((1/4 : ℝ) - t)^7 +
      (29515776/5 : ℝ) * (t - (0 : ℝ))^2 * ((1/4 : ℝ) - t)^6 +
      (229003776/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/4 : ℝ) - t)^5 +
      (1097553408/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/4 : ℝ) - t)^4 +
      (676926912/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/4 : ℝ) - t)^3 +
      (270873648/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/4 : ℝ) - t)^2 +
      (67230432/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/4 : ℝ) - t)^1 +
      (8218188/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/4 : ℝ) - t)^0 := by
    unfold Pb_1_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8257536/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10665984/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29515776/5 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (229003776/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1097553408/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (676926912/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (270873648/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (67230432/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8218188/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_1_c2 (t : ℝ) : ℝ :=
  (144/25 : ℝ) * t^0 + (-2151/50 : ℝ) * t^1 + (2007/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-10098/125 : ℝ) * t^4 + (-135/2 : ℝ) * t^5 + (18 : ℝ) * t^6 + (63 : ℝ) * t^7 + (18 : ℝ) * t^8

theorem Pb_1_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/4 : ℝ)) : 0 ≤ Pb_1_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/4 : ℝ) - t := by linarith
  have e : Pb_1_c2 t =
      (9437184/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/4 : ℝ) - t)^8 +
      (11575296/5 : ℝ) * (t - (0 : ℝ))^1 * ((1/4 : ℝ) - t)^7 +
      (29822976/5 : ℝ) * (t - (0 : ℝ))^2 * ((1/4 : ℝ) - t)^6 +
      (208802304/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/4 : ℝ) - t)^5 +
      (859226112/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/4 : ℝ) - t)^4 +
      (421764768/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/4 : ℝ) - t)^3 +
      (122297472/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/4 : ℝ) - t)^2 +
      (21435948/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/4 : ℝ) - t)^1 +
      (2312982/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/4 : ℝ) - t)^0 := by
    unfold Pb_1_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9437184/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11575296/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29822976/5 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (208802304/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (859226112/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (421764768/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (122297472/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21435948/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2312982/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_1_c3 (t : ℝ) : ℝ :=
  (54/25 : ℝ) * t^0 + (-891/50 : ℝ) * t^1 + (2007/50 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-5049/125 : ℝ) * t^4 + (-63/2 : ℝ) * t^5 + (27 : ℝ) * t^7 + (9 : ℝ) * t^8

theorem Pb_1_c3_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/4 : ℝ)) : 0 ≤ Pb_1_c3 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/4 : ℝ) - t := by linarith
  have e : Pb_1_c3 t =
      (3538944/25 : ℝ) * (t - (0 : ℝ))^0 * ((1/4 : ℝ) - t)^8 +
      (4202496/5 : ℝ) * (t - (0 : ℝ))^1 * ((1/4 : ℝ) - t)^7 +
      (52107264/25 : ℝ) * (t - (0 : ℝ))^2 * ((1/4 : ℝ) - t)^6 +
      (69907968/25 : ℝ) * (t - (0 : ℝ))^3 * ((1/4 : ℝ) - t)^5 +
      (276915456/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/4 : ℝ) - t)^4 +
      (136458144/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/4 : ℝ) - t)^3 +
      (46093536/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/4 : ℝ) - t)^2 +
      (12127644/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/4 : ℝ) - t)^1 +
      (1949121/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/4 : ℝ) - t)^0 := by
    unfold Pb_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3538944/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4202496/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (52107264/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (69907968/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (276915456/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (136458144/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (46093536/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12127644/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1949121/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_1 (nu t : ℝ) (h1 : (2/3 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/4 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (2/3 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (2/3 : ℝ))^0 * ((1 : ℝ) - nu)^3 * Pb_1_c0 t +
      (nu - (2/3 : ℝ))^1 * ((1 : ℝ) - nu)^2 * Pb_1_c1 t +
      (nu - (2/3 : ℝ))^2 * ((1 : ℝ) - nu)^1 * Pb_1_c2 t +
      (nu - (2/3 : ℝ))^3 * ((1 : ℝ) - nu)^0 * Pb_1_c3 t := by
    unfold qq Pb_1_c0 Pb_1_c1 Pb_1_c2 Pb_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_1_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_1_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_1_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_1_c3_nn t h3 h4)))

noncomputable def Pb_2_c0 (t : ℝ) : ℝ :=
  (36/25 : ℝ) * t^0 + (-147/25 : ℝ) * t^1 + (892/75 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-1496/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (10 : ℝ) * t^6 + (12 : ℝ) * t^7 + (8/3 : ℝ) * t^8

theorem Pb_2_c0_nn (t : ℝ) (h3 : (1/4 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_2_c0 t := by
  have u3 : 0 ≤ t - (1/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_2_c0 t =
      (7142984/125 : ℝ) * (t - (1/4 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (60737168/125 : ℝ) * (t - (1/4 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (233847488/125 : ℝ) * (t - (1/4 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (63325952/15 : ℝ) * (t - (1/4 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (2269354112/375 : ℝ) * (t - (1/4 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (83998976/15 : ℝ) * (t - (1/4 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (406264832/125 : ℝ) * (t - (1/4 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (134856704/125 : ℝ) * (t - (1/4 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (19595264/125 : ℝ) * (t - (1/4 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_2_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7142984/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (60737168/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (233847488/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (63325952/15 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2269354112/375 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (83998976/15 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (406264832/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (134856704/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19595264/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_2_c1 (t : ℝ) : ℝ :=
  (126/25 : ℝ) * t^0 + (-777/25 : ℝ) * t^1 + (1338/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-6732/125 : ℝ) * t^4 + (-45 : ℝ) * t^5 + (27 : ℝ) * t^6 + (48 : ℝ) * t^7 + (12 : ℝ) * t^8

theorem Pb_2_c1_nn (t : ℝ) (h3 : (1/4 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_2_c1 t := by
  have u3 : 0 ≤ t - (1/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_2_c1 t =
      (8218188/125 : ℝ) * (t - (1/4 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (64260576/125 : ℝ) * (t - (1/4 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (250084656/125 : ℝ) * (t - (1/4 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (24317952/5 : ℝ) * (t - (1/4 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (960552768/125 : ℝ) * (t - (1/4 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (195213312/25 : ℝ) * (t - (1/4 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (612728064/125 : ℝ) * (t - (1/4 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (216188928/125 : ℝ) * (t - (1/4 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (32882688/125 : ℝ) * (t - (1/4 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_2_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8218188/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (64260576/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (250084656/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24317952/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (960552768/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (195213312/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (612728064/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (216188928/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32882688/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_2_c2 (t : ℝ) : ℝ :=
  (144/25 : ℝ) * t^0 + (-2151/50 : ℝ) * t^1 + (2007/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-10098/125 : ℝ) * t^4 + (-135/2 : ℝ) * t^5 + (18 : ℝ) * t^6 + (63 : ℝ) * t^7 + (18 : ℝ) * t^8

theorem Pb_2_c2_nn (t : ℝ) (h3 : (1/4 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_2_c2 t := by
  have u3 : 0 ≤ t - (1/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_2_c2 t =
      (2312982/125 : ℝ) * (t - (1/4 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (15571764/125 : ℝ) * (t - (1/4 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (81248184/125 : ℝ) * (t - (1/4 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (11256048/5 : ℝ) * (t - (1/4 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (567901152/125 : ℝ) * (t - (1/4 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (133507008/25 : ℝ) * (t - (1/4 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (453050496/125 : ℝ) * (t - (1/4 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (165134592/125 : ℝ) * (t - (1/4 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (25132032/125 : ℝ) * (t - (1/4 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_2_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2312982/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15571764/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (81248184/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11256048/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (567901152/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (133507008/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (453050496/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (165134592/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25132032/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_2_c3 (t : ℝ) : ℝ :=
  (54/25 : ℝ) * t^0 + (-891/50 : ℝ) * t^1 + (2007/50 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-5049/125 : ℝ) * t^4 + (-63/2 : ℝ) * t^5 + (27 : ℝ) * t^7 + (9 : ℝ) * t^8

theorem Pb_2_c3_nn (t : ℝ) (h3 : (1/4 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ Pb_2_c3 t := by
  have u3 : 0 ≤ t - (1/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : Pb_2_c3 t =
      (1949121/125 : ℝ) * (t - (1/4 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (19058292/125 : ℝ) * (t - (1/4 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (94608072/125 : ℝ) * (t - (1/4 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (10845936/5 : ℝ) * (t - (1/4 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (465221376/125 : ℝ) * (t - (1/4 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (3870144 : ℝ) * (t - (1/4 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (298113408/125 : ℝ) * (t - (1/4 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (99922176/125 : ℝ) * (t - (1/4 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (14006016/125 : ℝ) * (t - (1/4 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold Pb_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1949121/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19058292/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (94608072/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10845936/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (465221376/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3870144 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (298113408/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (99922176/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14006016/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_2 (nu t : ℝ) (h1 : (2/3 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (1/4 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (2/3 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (2/3 : ℝ))^0 * ((1 : ℝ) - nu)^3 * Pb_2_c0 t +
      (nu - (2/3 : ℝ))^1 * ((1 : ℝ) - nu)^2 * Pb_2_c1 t +
      (nu - (2/3 : ℝ))^2 * ((1 : ℝ) - nu)^1 * Pb_2_c2 t +
      (nu - (2/3 : ℝ))^3 * ((1 : ℝ) - nu)^0 * Pb_2_c3 t := by
    unfold qq Pb_2_c0 Pb_2_c1 Pb_2_c2 Pb_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_2_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_2_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_2_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_2_c3_nn t h3 h4)))

noncomputable def Pb_3_c0 (t : ℝ) : ℝ :=
  (18/25 : ℝ) * t^0 + (453/50 : ℝ) * t^1 + (223/150 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-187/125 : ℝ) * t^4 + (9/2 : ℝ) * t^5 + (8 : ℝ) * t^6 + (3 : ℝ) * t^7 + (1/3 : ℝ) * t^8

theorem Pb_3_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_3_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_3_c0 t =
      (240193/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (2292406/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (9599296/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (13861004/75 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (105144904/375 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (20655344/75 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (21439744/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (7759168/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1251328/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_3_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (240193/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2292406/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9599296/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (13861004/75 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (105144904/375 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20655344/75 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21439744/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7759168/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1251328/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_3_c1 (t : ℝ) : ℝ :=
  (72/25 : ℝ) * t^0 + (537/50 : ℝ) * t^1 + (223/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-1122/125 : ℝ) * t^4 + (9/2 : ℝ) * t^5 + (30 : ℝ) * t^6 + (15 : ℝ) * t^7 + (2 : ℝ) * t^8

theorem Pb_3_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_3_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_3_c1 t =
      (502908/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (4892766/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (20973336/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (10367044/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (80997608/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (16441648/25 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (53106144/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (20021568/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (3378048/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_3_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (502908/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4892766/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20973336/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10367044/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (80997608/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16441648/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (53106144/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20021568/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3378048/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_3_c2 (t : ℝ) : ℝ :=
  (18/5 : ℝ) * t^0 + (-21/5 : ℝ) * t^1 + (446/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-2244/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (33 : ℝ) * t^6 + (24 : ℝ) * t^7 + (4 : ℝ) * t^8

theorem Pb_3_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_3_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_3_c2 t =
      (330816/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (3307152/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (14598012/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (7431992/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (59834416/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (12543536/25 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (42035808/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (16550976/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (2937216/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_3_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (330816/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3307152/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14598012/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7431992/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (59834416/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12543536/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (42035808/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16550976/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2937216/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_3_c3 (t : ℝ) : ℝ :=
  (36/25 : ℝ) * t^0 + (-147/25 : ℝ) * t^1 + (892/75 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-1496/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (10 : ℝ) * t^6 + (12 : ℝ) * t^7 + (8/3 : ℝ) * t^8

theorem Pb_3_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_3_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_3_c3 t =
      (76544/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (783488/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (3512048/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (5398456/75 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (43514432/375 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (9151792/75 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (10368992/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (4217024/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (788864/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (76544/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (783488/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3512048/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5398456/75 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (43514432/375 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9151792/75 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10368992/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4217024/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (788864/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_3 (nu t : ℝ) (h1 : (1/3 : ℝ) ≤ nu) (h2 : nu ≤ (2/3 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (1/3 : ℝ) := by linarith
  have u2 : 0 ≤ (2/3 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (1/3 : ℝ))^0 * ((2/3 : ℝ) - nu)^3 * Pb_3_c0 t +
      (nu - (1/3 : ℝ))^1 * ((2/3 : ℝ) - nu)^2 * Pb_3_c1 t +
      (nu - (1/3 : ℝ))^2 * ((2/3 : ℝ) - nu)^1 * Pb_3_c2 t +
      (nu - (1/3 : ℝ))^3 * ((2/3 : ℝ) - nu)^0 * Pb_3_c3 t := by
    unfold qq Pb_3_c0 Pb_3_c1 Pb_3_c2 Pb_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_3_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_3_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_3_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_3_c3_nn t h3 h4)))

noncomputable def Pb_4_c0 (t : ℝ) : ℝ :=
  (36/25 : ℝ) * t^0 + (-147/25 : ℝ) * t^1 + (892/75 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-1496/125 : ℝ) * t^4 + (-9 : ℝ) * t^5 + (10 : ℝ) * t^6 + (12 : ℝ) * t^7 + (8/3 : ℝ) * t^8

theorem Pb_4_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ Pb_4_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : Pb_4_c0 t =
      (19595264/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^8 +
      (35733504/25 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^7 +
      (712940544/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^6 +
      (975540992/75 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^5 +
      (2319245184/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^4 +
      (16972544 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^3 +
      (3652899392/375 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^2 +
      (16071152/5 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^1 +
      (58502184/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^0 := by
    unfold Pb_4_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19595264/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (35733504/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (712940544/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (975540992/75 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2319245184/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16972544 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3652899392/375 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16071152/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (58502184/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_4_c1 (t : ℝ) : ℝ :=
  (126/25 : ℝ) * t^0 + (-777/25 : ℝ) * t^1 + (1338/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-6732/125 : ℝ) * t^4 + (-45 : ℝ) * t^5 + (27 : ℝ) * t^6 + (48 : ℝ) * t^7 + (12 : ℝ) * t^8

theorem Pb_4_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ Pb_4_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : Pb_4_c1 t =
      (32882688/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^8 +
      (61986816/25 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^7 +
      (1268944128/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^6 +
      (589648896/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^5 +
      (4259281728/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^4 +
      (157211136/5 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^3 +
      (2271886128/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^2 +
      (151215456/25 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^1 +
      (111541068/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^0 := by
    unfold Pb_4_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32882688/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (61986816/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1268944128/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (589648896/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4259281728/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (157211136/5 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2271886128/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (151215456/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (111541068/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_4_c2 (t : ℝ) : ℝ :=
  (144/25 : ℝ) * t^0 + (-2151/50 : ℝ) * t^1 + (2007/25 : ℝ) * t^2 + (81/2 : ℝ) * t^3 + (-10098/125 : ℝ) * t^4 + (-135/2 : ℝ) * t^5 + (18 : ℝ) * t^6 + (63 : ℝ) * t^7 + (18 : ℝ) * t^8

theorem Pb_4_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ Pb_4_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : Pb_4_c2 t =
      (25132032/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^8 +
      (47395584/25 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^7 +
      (955953792/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^6 +
      (431383104/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^5 +
      (2985770592/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^4 +
      (104388624/5 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^3 +
      (1417939992/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^2 +
      (88647804/25 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^1 +
      (62053902/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^0 := by
    unfold Pb_4_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25132032/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (47395584/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (955953792/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (431383104/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2985770592/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (104388624/5 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1417939992/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (88647804/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (62053902/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_4_c3 (t : ℝ) : ℝ :=
  (54/25 : ℝ) * t^0 + (-891/50 : ℝ) * t^1 + (2007/50 : ℝ) * t^2 + (27/2 : ℝ) * t^3 + (-5049/125 : ℝ) * t^4 + (-63/2 : ℝ) * t^5 + (27 : ℝ) * t^7 + (9 : ℝ) * t^8

theorem Pb_4_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ Pb_4_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : Pb_4_c3 t =
      (14006016/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^8 +
      (24834816/25 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^7 +
      (467876736/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^6 +
      (194965056/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^5 +
      (1222874496/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^4 +
      (7523280 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^3 +
      (429887016/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^2 +
      (4241484/5 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^1 +
      (10803321/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^0 := by
    unfold Pb_4_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14006016/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24834816/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (467876736/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (194965056/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1222874496/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7523280 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (429887016/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4241484/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10803321/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_4 (nu t : ℝ) (h1 : (2/3 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (2/3 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (2/3 : ℝ))^0 * ((1 : ℝ) - nu)^3 * Pb_4_c0 t +
      (nu - (2/3 : ℝ))^1 * ((1 : ℝ) - nu)^2 * Pb_4_c1 t +
      (nu - (2/3 : ℝ))^2 * ((1 : ℝ) - nu)^1 * Pb_4_c2 t +
      (nu - (2/3 : ℝ))^3 * ((1 : ℝ) - nu)^0 * Pb_4_c3 t := by
    unfold qq Pb_4_c0 Pb_4_c1 Pb_4_c2 Pb_4_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_4_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_4_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_4_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_4_c3_nn t h3 h4)))

noncomputable def Pb_5_c0 (t : ℝ) : ℝ :=
  (288/25 : ℝ) * t^0 + (-1176/25 : ℝ) * t^1 + (7136/75 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-11968/125 : ℝ) * t^4 + (-72 : ℝ) * t^5 + (80 : ℝ) * t^6 + (96 : ℝ) * t^7 + (64/3 : ℝ) * t^8

theorem Pb_5_c0_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_5_c0 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_5_c0 t =
      (468017472/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (4274049152/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (51479388928/375 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (1583868416/5 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (57487480832/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (32286846976/75 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (31731892224/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (10780606464/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1615593472/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_5_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (468017472/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4274049152/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (51479388928/375 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1583868416/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (57487480832/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32286846976/75 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (31731892224/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10780606464/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1615593472/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_5_c1 (t : ℝ) : ℝ :=
  (936/25 : ℝ) * t^0 + (-4872/25 : ℝ) * t^1 + (1784/5 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-8976/25 : ℝ) * t^4 + (-288 : ℝ) * t^5 + (228 : ℝ) * t^6 + (336 : ℝ) * t^7 + (80 : ℝ) * t^8

theorem Pb_5_c1_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_5_c1 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_5_c1 t =
      (229638096/25 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (2105078592/25 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (8491461952/25 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (19712822784/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (28841462784/25 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (27259400192/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (16263806976/25 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (5601558528/25 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (852492288/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_5_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (229638096/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2105078592/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8491461952/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19712822784/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (28841462784/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (27259400192/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16263806976/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5601558528/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (852492288/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_5_c2 (t : ℝ) : ℝ :=
  (1008/25 : ℝ) * t^0 + (-6141/25 : ℝ) * t^1 + (446 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-2244/5 : ℝ) * t^4 + (-369 : ℝ) * t^5 + (204 : ℝ) * t^6 + (390 : ℝ) * t^7 + (100 : ℝ) * t^8

theorem Pb_5_c2_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_5_c2 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_5_c2 t =
      (184257036/25 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (1683820584/25 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (271301792 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (15762770112/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (4632344832/5 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (22066794496/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (13322133504/25 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (186384384 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (722337792/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_5_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (184257036/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1683820584/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (271301792 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15762770112/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4632344832/5 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22066794496/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (13322133504/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (186384384 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (722337792/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_5_c3 (t : ℝ) : ℝ :=
  (72/5 : ℝ) * t^0 + (-489/5 : ℝ) * t^1 + (1115/6 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-187 : ℝ) * t^4 + (-153 : ℝ) * t^5 + (55 : ℝ) * t^6 + (150 : ℝ) * t^7 + (125/3 : ℝ) * t^8

theorem Pb_5_c3_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_5_c3 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_5_c3 t =
      (9716019/5 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (87171016/5 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (207416368/3 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (794659648/5 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (232477952 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (3332595712/15 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (678107136/5 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (48316416 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (38371328/5 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_5_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9716019/5 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (87171016/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (207416368/3 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (794659648/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (232477952 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3332595712/15 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (678107136/5 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (48316416 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (38371328/5 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_5 (nu t : ℝ) (h1 : (2/3 : ℝ) ≤ nu) (h2 : nu ≤ (5/6 : ℝ)) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (2/3 : ℝ) := by linarith
  have u2 : 0 ≤ (5/6 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (2/3 : ℝ))^0 * ((5/6 : ℝ) - nu)^3 * Pb_5_c0 t +
      (nu - (2/3 : ℝ))^1 * ((5/6 : ℝ) - nu)^2 * Pb_5_c1 t +
      (nu - (2/3 : ℝ))^2 * ((5/6 : ℝ) - nu)^1 * Pb_5_c2 t +
      (nu - (2/3 : ℝ))^3 * ((5/6 : ℝ) - nu)^0 * Pb_5_c3 t := by
    unfold qq Pb_5_c0 Pb_5_c1 Pb_5_c2 Pb_5_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_5_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_5_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_5_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_5_c3_nn t h3 h4)))

noncomputable def Pb_6_c0 (t : ℝ) : ℝ :=
  (72/5 : ℝ) * t^0 + (-489/5 : ℝ) * t^1 + (1115/6 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-187 : ℝ) * t^4 + (-153 : ℝ) * t^5 + (55 : ℝ) * t^6 + (150 : ℝ) * t^7 + (125/3 : ℝ) * t^8

theorem Pb_6_c0_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ Pb_6_c0 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : Pb_6_c0 t =
      (2487300864/5 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^8 +
      (21107093504/5 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^7 +
      (235764401408/15 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^6 +
      (167792375296/5 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^5 +
      (44967053088 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^4 +
      (581183575552/15 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^3 +
      (104878747824/5 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^2 +
      (32630676576/5 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^1 +
      (4468556171/5 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^0 := by
    unfold Pb_6_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2487300864/5 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21107093504/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (235764401408/15 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (167792375296/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (44967053088 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (581183575552/15 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (104878747824/5 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32630676576/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4468556171/5 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_6_c1 (t : ℝ) : ℝ :=
  (1152/25 : ℝ) * t^0 + (-8529/25 : ℝ) * t^1 + (669 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-3366/5 : ℝ) * t^4 + (-549 : ℝ) * t^5 + (126 : ℝ) * t^6 + (510 : ℝ) * t^7 + (150 : ℝ) * t^8

theorem Pb_6_c1_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ Pb_6_c1 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : Pb_6_c1 t =
      (27449224704/25 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^8 +
      (229004565504/25 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^7 +
      (839020916736/25 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^6 +
      (1765397972736/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^5 +
      (467266121664/5 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^4 +
      (1993880533824/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^3 +
      (1072849777344/25 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^2 +
      (333078144336/25 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^1 +
      (45710693046/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^0 := by
    unfold Pb_6_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (27449224704/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (229004565504/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (839020916736/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1765397972736/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (467266121664/5 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1993880533824/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1072849777344/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (333078144336/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (45710693046/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_6_c2 (t : ℝ) : ℝ :=
  (1224/25 : ℝ) * t^0 + (-9648/25 : ℝ) * t^1 + (4014/5 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-20196/25 : ℝ) * t^4 + (-648 : ℝ) * t^5 + (72 : ℝ) * t^6 + (576 : ℝ) * t^7 + (180 : ℝ) * t^8

theorem Pb_6_c2_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ Pb_6_c2 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : Pb_6_c2 t =
      (19346199552/25 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^8 +
      (154192121856/25 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^7 +
      (107767176192/5 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^6 +
      (1081344678912/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^5 +
      (1367685281664/25 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^4 +
      (1120812242688/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^3 +
      (116716814784/5 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^2 +
      (177189512256/25 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^1 +
      (24087124116/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^0 := by
    unfold Pb_6_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19346199552/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (154192121856/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (107767176192/5 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1081344678912/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1367685281664/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1120812242688/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (116716814784/5 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (177189512256/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24087124116/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_6_c3 (t : ℝ) : ℝ :=
  (432/25 : ℝ) * t^0 + (-3564/25 : ℝ) * t^1 + (8028/25 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-40392/125 : ℝ) * t^4 + (-252 : ℝ) * t^5 + (216 : ℝ) * t^7 + (72 : ℝ) * t^8

theorem Pb_6_c3_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ Pb_6_c3 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : Pb_6_c3 t =
      (22125201408/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^8 +
      (156920426496/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^7 +
      (473878941696/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^6 +
      (158267685888/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^5 +
      (793759004928/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^4 +
      (97256588544/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^3 +
      (177336428544/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^2 +
      (36000825408/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^1 +
      (3443056488/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^0 := by
    unfold Pb_6_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22125201408/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (156920426496/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (473878941696/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (158267685888/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (793759004928/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (97256588544/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (177336428544/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36000825408/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3443056488/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_6 (nu t : ℝ) (h1 : (5/6 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (5/6 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (5/6 : ℝ))^0 * ((1 : ℝ) - nu)^3 * Pb_6_c0 t +
      (nu - (5/6 : ℝ))^1 * ((1 : ℝ) - nu)^2 * Pb_6_c1 t +
      (nu - (5/6 : ℝ))^2 * ((1 : ℝ) - nu)^1 * Pb_6_c2 t +
      (nu - (5/6 : ℝ))^3 * ((1 : ℝ) - nu)^0 * Pb_6_c3 t := by
    unfold qq Pb_6_c0 Pb_6_c1 Pb_6_c2 Pb_6_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_6_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_6_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_6_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_6_c3_nn t h3 h4)))

noncomputable def Pb_7_c0 (t : ℝ) : ℝ :=
  (72/5 : ℝ) * t^0 + (-489/5 : ℝ) * t^1 + (1115/6 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-187 : ℝ) * t^4 + (-153 : ℝ) * t^5 + (55 : ℝ) * t^6 + (150 : ℝ) * t^7 + (125/3 : ℝ) * t^8

theorem Pb_7_c0_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_7_c0 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_7_c0 t =
      (4468556171/5 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (7773244432 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (148527566912/5 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (977260342784/15 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (269085011968/3 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (1190546505728/15 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (44077809664 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (70214746112/5 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (9823059968/5 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_7_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4468556171/5 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7773244432 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (148527566912/5 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (977260342784/15 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (269085011968/3 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1190546505728/15 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (44077809664 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (70214746112/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9823059968/5 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_7_c1 (t : ℝ) : ℝ :=
  (1152/25 : ℝ) * t^0 + (-8529/25 : ℝ) * t^1 + (669 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-3366/5 : ℝ) * t^4 + (-549 : ℝ) * t^5 + (126 : ℝ) * t^6 + (510 : ℝ) * t^7 + (150 : ℝ) * t^8

theorem Pb_7_c1_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_7_c1 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_7_c1 t =
      (45710693046/25 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (15931717776 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (1529353377792/25 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (3380143154688/25 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (940521541632/5 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (4215791026176/25 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (475424096256/5 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (770338455552/25 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (109773324288/25 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_7_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (45710693046/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15931717776 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1529353377792/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3380143154688/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (940521541632/5 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4215791026176/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (475424096256/5 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (770338455552/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (109773324288/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_7_c2 (t : ℝ) : ℝ :=
  (1224/25 : ℝ) * t^0 + (-9648/25 : ℝ) * t^1 + (4014/5 : ℝ) * t^2 + (324 : ℝ) * t^3 + (-20196/25 : ℝ) * t^4 + (-648 : ℝ) * t^5 + (72 : ℝ) * t^6 + (576 : ℝ) * t^7 + (180 : ℝ) * t^8

theorem Pb_7_c2_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_7_c2 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_7_c2 t =
      (24087124116/25 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (8328178944 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (800688803328/25 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (1789309218816/25 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (2539122868224/25 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (2339099246592/25 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (1363187073024/25 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (458420649984/25 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (2717908992 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_7_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24087124116/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8328178944 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (800688803328/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1789309218816/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2539122868224/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2339099246592/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1363187073024/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (458420649984/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2717908992 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def Pb_7_c3 (t : ℝ) : ℝ :=
  (432/25 : ℝ) * t^0 + (-3564/25 : ℝ) * t^1 + (8028/25 : ℝ) * t^2 + (108 : ℝ) * t^3 + (-40392/125 : ℝ) * t^4 + (-252 : ℝ) * t^5 + (216 : ℝ) * t^7 + (72 : ℝ) * t^8

theorem Pb_7_c3_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ Pb_7_c3 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : Pb_7_c3 t =
      (3443056488/125 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (763523136/5 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (58947199488/125 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (32034834432/25 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (347107442688/125 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (98147893248/25 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (411574468608/125 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (37220253696/25 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (35030827008/125 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold Pb_7_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3443056488/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (763523136/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (58947199488/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32034834432/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (347107442688/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (98147893248/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (411574468608/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (37220253696/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (35030827008/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem Pb_7 (nu t : ℝ) (h1 : (5/6 : ℝ) ≤ nu) (h2 : nu ≤ (1 : ℝ)) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  have u1 : 0 ≤ nu - (5/6 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - nu := by linarith
  have e : nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) =
      (nu - (5/6 : ℝ))^0 * ((1 : ℝ) - nu)^3 * Pb_7_c0 t +
      (nu - (5/6 : ℝ))^1 * ((1 : ℝ) - nu)^2 * Pb_7_c1 t +
      (nu - (5/6 : ℝ))^2 * ((1 : ℝ) - nu)^1 * Pb_7_c2 t +
      (nu - (5/6 : ℝ))^3 * ((1 : ℝ) - nu)^0 * Pb_7_c3 t := by
    unfold qq Pb_7_c0 Pb_7_c1 Pb_7_c2 Pb_7_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (Pb_7_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (Pb_7_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (Pb_7_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (Pb_7_c3_nn t h3 h4)))

theorem Pb_pos (nu t : ℝ) (h1 : 1/3 ≤ nu) (h2 : nu ≤ 1) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ nu * qq nu t - (nu - t - nu*t^2) * (1 - (t*(nu - t - nu*t^2))/2 + (t*(nu - t - nu*t^2))^2/3) := by
  rcases le_total t (1/2 : ℝ) with h | h
  ·
    rcases le_total nu (2/3 : ℝ) with h | h
    ·
      exact Pb_0 nu t (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total t (1/4 : ℝ) with h | h
      ·
        exact Pb_1 nu t (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        exact Pb_2 nu t (by linarith) (by linarith) (by linarith) (by linarith)
  ·
    rcases le_total nu (2/3 : ℝ) with h | h
    ·
      exact Pb_3 nu t (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total t (3/4 : ℝ) with h | h
      ·
        exact Pb_4 nu t (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total nu (5/6 : ℝ) with h | h
        ·
          exact Pb_5 nu t (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total t (7/8 : ℝ) with h | h
          ·
            exact Pb_6 nu t (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact Pb_7 nu t (by linarith) (by linarith) (by linarith) (by linarith)

end Ran.Cert

end

section

/-! Steps 4-8 of the paper proof: the local inequality. -/

namespace Ran
namespace Loc

open Finset

lemma one_add_sum_le_prod {ι : Type*} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    1 + ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 + f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h1 : 0 ≤ f a := hf a (mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have h3 : 0 ≤ ∑ i ∈ t, f i := sum_nonneg (fun i hi => hf i (mem_insert_of_mem hi))
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 + f a)
    nlinarith [mul_nonneg h1 h3]

lemma sg_pos {s : ℝ} (hs : 0 < s) : 0 < sg s := by unfold sg; positivity

lemma sg_lt {s : ℝ} (hs : 0 < s) : sg s < 1 := by
  unfold sg; rw [div_lt_one (by linarith)]; linarith

lemma gg_pos {s : ℝ} (hs : 0 < s) : 0 < gg s := by
  unfold gg; have := sg_pos hs; linarith

lemma xx_nonneg {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 ≤ xx s a := by
  unfold xx
  have := gg_pos hs
  have : 0 ≤ max (a - 1 / (2 + s)) 0 := le_max_right _ _
  positivity

lemma one_add_xx {s : ℝ} (hs : 0 < s) (a : ℝ) : 1 + xx s a = max 1 ((1 + s * a) / gg s) := by
  have hg := gg_pos hs
  have h2 : (2:ℝ) + s ≠ 0 := by linarith
  have key : (1 + s * a) / gg s = 1 + s * (a - 1 / (2 + s)) / gg s := by
    have e : gg s = 1 + s * (1 / (2 + s)) := by unfold gg sg; ring
    have e2 : 1 + s * (a - 1 / (2 + s)) / gg s = (gg s + s * (a - 1 / (2 + s))) / gg s := by
      rw [add_div, div_self hg.ne']
    have e3 : gg s + s * (a - 1 / (2 + s)) = 1 + s * a := by rw [e]; ring
    rw [e2, e3]
  rw [key]
  unfold xx
  rcases le_total (a - 1 / (2 + s)) 0 with h | h
  · rw [max_eq_right h, max_eq_left]
    · simp
    · have : s * (a - 1 / (2 + s)) / gg s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le h) hg.le
      linarith
  · rw [max_eq_left h, max_eq_right]
    have : 0 ≤ s * (a - 1 / (2 + s)) / gg s := div_nonneg (mul_nonneg hs.le h) hg.le
    linarith

/-- the raised value `max c (1/(2+s))` in terms of `xx` -/
lemma max_eq_xx {s : ℝ} (hs : 0 < s) (c : ℝ) :
    s * max c (1 / (2 + s)) = sg s + gg s * xx s c := by
  have hg := (gg_pos hs).ne'
  have h : max c (1 / (2 + s)) = 1 / (2 + s) + max (c - 1 / (2 + s)) 0 := by
    rw [← max_add_add_left, add_zero]; congr 1; ring
  rw [h]; unfold xx
  have e : sg s = s * (1 / (2 + s)) := by unfold sg; ring
  rw [e]; field_simp

/-! ### steps 5 and 6, in terms of the y -/

noncomputable def tt (s y : ℝ) : ℝ := (1 + s) * (2 - y) / y - 1

noncomputable def BB (s : ℝ) (m w : ℕ) (y : Fin w → ℝ) : ℝ :=
  1 + ((m:ℝ) * sg s + ∑ i, tt s (y i)) / ((m:ℝ) + w + 1)

noncomputable def N1 (s : ℝ) (m w : ℕ) (y : Fin w → ℝ) : ℝ := BB s m w y * ∏ i, y i

noncomputable def N2 (s : ℝ) (m w : ℕ) (y : Fin w → ℝ) : ℝ :=
  (BB s m w y + s / ((m:ℝ) + w + 1)) * (∏ i, y i) / gg s

lemma tt_nonneg {s y : ℝ} (hs : 0 < s) (h1 : 1 ≤ y) (h2 : y ≤ gg s) : 0 ≤ tt s y := by
  unfold tt
  have hy : 0 < y := by linarith
  rw [sub_nonneg, one_le_div hy]
  have e : gg s * (2 + s) = 2 + 2 * s := by
    unfold gg sg; field_simp; ring
  have := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 2 + s)
  nlinarith

lemma step5 (s g d A P y : ℝ) (hs : 0 < s) (hg : 1 ≤ g) (hgs : (1 + s) * (2 - g) = g)
    (hd : 2 ≤ d) (hA : 1 ≤ A) (hP : 0 ≤ P) (hy1 : 1 ≤ y) (hy2 : y ≤ g) :
    P * ((d * A * y + (1 + s) * (2 - y)) / (d + 1)) ≤ g * max (A * P) ((A + s / d) * P / g) ∧
    P * (((d * A + s) * y + (1 + s) * (2 - y)) / ((d + 1) * g)) ≤ g * max (A * P) ((A + s / d) * P / g) := by
  have hg0 : 0 < g := by linarith
  have hd0 : 0 < d := by linarith
  have hdA : d ≤ d * A := le_mul_of_one_le_right hd0.le hA
  have hR : g * ((A + s / d) * P / g) = (A + s / d) * P := by field_simp
  have hN2 : (A + s / d) * P ≤ g * max (A * P) ((A + s / d) * P / g) := by
    rw [← hR]; rw [hR]
    calc (A + s / d) * P = g * ((A + s / d) * P / g) := hR.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hg0.le
  have hN1 : g * (A * P) ≤ g * max (A * P) ((A + s / d) * P / g) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hg0.le
  have key : (d * A + 1 + s) / (d + 1) ≤ A + s / d := by
    have e : A + s / d = (d * A + s) / d := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) hd0]
    nlinarith
  have keyP : P * ((d * A + 1 + s) / (d + 1)) ≤ (A + s / d) * P := by
    rw [mul_comm (A + s / d) P]; exact mul_le_mul_of_nonneg_left key hP
  constructor
  · rcases le_total (1 + s) (d * A) with h | h
    · refine le_trans ?_ hN1
      have h1 : d * A * y + (1 + s) * (2 - y) ≤ g * (d * A + 1) := by
        have := mul_le_mul_of_nonneg_left hy2 (sub_nonneg.2 h)
        nlinarith
      have h2 : g * (d * A + 1) / (d + 1) ≤ g * A := by
        rw [div_le_iff₀ (by linarith)]
        have : d * A + 1 ≤ A * (d + 1) := by nlinarith
        have := mul_le_mul_of_nonneg_left this hg0.le
        nlinarith
      have h3 := le_trans (div_le_div_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ d + 1)) h2
      have := mul_le_mul_of_nonneg_left h3 hP
      nlinarith
    · refine le_trans ?_ hN2
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hP) keyP
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have := mul_le_mul_of_nonpos_left hy1 (sub_nonpos.2 h)
      nlinarith
  · refine le_trans ?_ hN2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hP) keyP
    have h1 : (d * A + s) * y + (1 + s) * (2 - y) ≤ g * (d * A + s + 1) := by
      have hc : 0 ≤ d * A + s - (1 + s) := by linarith
      have := mul_le_mul_of_nonneg_left hy2 hc
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ d + 1)
    nlinarith

lemma reduce (s : ℝ) (hs : 0 < s) (m : ℕ) : ∀ (w : ℕ) (y : Fin (w+1) → ℝ), (∀ i, 1 ≤ y i ∧ y i ≤ gg s) →
    max (N1 s m (w+1) y) (N2 s m (w+1) y)
      ≤ gg s ^ w * max (N1 s m 1 (fun _ => y 0)) (N2 s m 1 (fun _ => y 0)) := by
  intro w
  induction w with
  | zero =>
    intro y _
    have : y = fun _ => y 0 := by
      funext i; rw [show i = 0 from Fin.eq_zero i]
    rw [pow_zero, one_mul, ← this]
  | succ w ih =>
    intro y hy
    set z : Fin (w+1) → ℝ := fun i => y i.castSucc with hz
    have hz' : ∀ i, 1 ≤ z i ∧ z i ≤ gg s := fun i => hy _
    have hz0 : z 0 = y 0 := rfl
    have h1 := ih z hz'
    rw [hz0] at h1
    have hg := gg_pos hs
    have hg1 : 1 ≤ gg s := by unfold gg; linarith [sg_pos hs]
    have hgs : (1 + s) * (2 - gg s) = gg s := by unfold gg sg; field_simp; ring
    set d : ℝ := (m:ℝ) + (w+1 : ℕ) + 1 with hd
    have hd2 : 2 ≤ d := by
      rw [hd]; push_cast
      have : (0:ℝ) ≤ m := Nat.cast_nonneg _
      have : (0:ℝ) ≤ w := Nat.cast_nonneg _
      linarith
    have hA : 1 ≤ BB s m (w+1) z := by
      unfold BB
      have h0 : 0 ≤ ∑ i, tt s (z i) := sum_nonneg fun i _ => tt_nonneg hs (hz' i).1 (hz' i).2
      have := sg_pos hs
      have : 0 ≤ ((m:ℝ) * sg s + ∑ i, tt s (z i)) / ((m:ℝ) + (w+1 : ℕ) + 1) := by positivity
      linarith
    have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => le_trans zero_le_one (hz' i).1
    set yl := y (Fin.last (w+1)) with hyl
    have hy0 : 0 < yl := lt_of_lt_of_le zero_lt_one (hy _).1
    have h5 := step5 s (gg s) d (BB s m (w+1) z) (∏ i, z i) yl hs hg1 hgs hd2 hA hP (hy _).1 (hy _).2
    have eP : ∏ i, y i = (∏ i, z i) * yl := Fin.prod_univ_castSucc y
    have ed : (m:ℝ) + (w+1+1 : ℕ) + 1 = d + 1 := by rw [hd]; push_cast; ring
    have dA : d * BB s m (w+1) z = d + ((m:ℝ) * sg s + ∑ i, tt s (z i)) := by
      unfold BB; rw [← hd]
      have : d ≠ 0 := by linarith
      field_simp
    have eB : BB s m (w+1+1) y = (d * BB s m (w+1) z + 1 + tt s yl) / (d+1) := by
      rw [dA]
      unfold BB
      rw [ed, Fin.sum_univ_castSucc (fun i => tt s (y i)), ← hyl]
      have : d + 1 ≠ 0 := by linarith
      field_simp
      ring
    have e1 : N1 s m (w+1+1) y
        = (∏ i, z i) * ((d * BB s m (w+1) z * yl + (1 + s) * (2 - yl)) / (d + 1)) := by
      unfold N1
      rw [eB, eP]; unfold tt
      have : d + 1 ≠ 0 := by linarith
      field_simp
      ring
    have e2 : N2 s m (w+1+1) y
        = (∏ i, z i) * (((d * BB s m (w+1) z + s) * yl + (1 + s) * (2 - yl)) / ((d + 1) * gg s)) := by
      unfold N2
      rw [eB, eP, ed]; unfold tt
      have : d + 1 ≠ 0 := by linarith
      have := hg.ne'
      field_simp
      ring
    have e3 : (BB s m (w+1) z + s / d) * (∏ i, z i) / gg s = N2 s m (w+1) z := rfl
    have e4 : BB s m (w+1) z * ∏ i, z i = N1 s m (w+1) z := rfl
    rw [e3, e4, ← e1, ← e2] at h5
    refine le_trans (max_le h5.1 h5.2) ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hg.le

/-! ### step 8 -/

lemma log_le_cubic {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x - x^2/2 + x^3/3 := by
  set f : ℝ → ℝ := fun x => x - x^2/2 + x^3/3 - Real.log (1 + x) with hf
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt f (x^3 / (1 + x)) x := by
    intro x hx
    have h1 : (1:ℝ) + x ≠ 0 := by linarith
    have a : HasDerivAt (fun x : ℝ => x - x^2/2 + x^3/3) (1 - x + x^2) x := by
      have := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 3)
      refine this.congr_deriv ?_
      norm_num
      try ring
    have b : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    refine (a.sub b).congr_deriv ?_
    field_simp
    ring
  have f0 : f 0 = 0 := by simp [hf]
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  rcases le_total 0 x with h | h
  · have m : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x^3 / (1 + x)) (convex_Ici 0) ?_ ?_ ?_
      · intro y hy
        exact (hd y (by have := Set.mem_Ici.1 hy; linarith)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        exact (hd y (by have := Set.mem_Ioi.1 hy; linarith)).hasDerivWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have : 0 < y := hy
        positivity
    have := m (Set.self_mem_Ici) (Set.mem_Ici.2 h) h
    linarith
  · have m : AntitoneOn f (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => x^3 / (1 + x)) (convex_Ioc _ _) ?_ ?_ ?_
      · intro y hy
        exact (hd y hy.1).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        exact (hd y hy.1).hasDerivWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        have h1 : 0 < 1 + y := by linarith [hy.1]
        have h2 : y^3 ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy.2.le
          nlinarith
        exact div_nonpos_of_nonpos_of_nonneg h2 h1.le
    have := m ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h
    linarith

lemma le_exp_of_cubic {x z : ℝ} (hx : -1 < x) (h : x - x^2/2 + x^3/3 ≤ z) : 1 + x ≤ Real.exp z := by
  have h1 : 0 < 1 + x := by linarith
  calc 1 + x = Real.exp (Real.log (1 + x)) := (Real.exp_log h1).symm
    _ ≤ _ := Real.exp_le_exp.2 (le_trans (log_le_cubic hx) h)

lemma step8 (m : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    max (1 - (m:ℝ)/(m+2) * t^2) ((1 - t^2) * (1 + (m:ℝ)/(m+2) * t))
      ≤ Real.exp ((m:ℝ)/(m+2) * t * qq ((m:ℝ)/(m+2)) t) := by
  set nu : ℝ := (m:ℝ)/(m+2) with hnu
  have ht2 : t^2 < 1 := by nlinarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : nu = 0 := by rw [hnu, hm]; simp
    rw [this]; simp; exact sq_nonneg t
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : 1/3 ≤ nu := by
    rw [hnu, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hn2 : nu ≤ 1 := by
    rw [hnu, div_le_one (by positivity)]; linarith
  have hn0 : 0 ≤ nu := by linarith
  have Pa := Cert.Pa_pos nu t hn1 hn2 h0 h1.le
  have Pb := Cert.Pb_pos nu t hn1 hn2 h0 h1.le
  refine max_le ?_ ?_
  · have hu : nu * t^2 < 1 := by
      have := mul_le_mul_of_nonneg_right hn2 (sq_nonneg t)
      linarith
    have := le_exp_of_cubic (x := -(nu * t^2)) (z := nu * t * qq nu t) (by linarith) (by
      have := mul_nonneg (mul_nonneg hn0 h0) Pa
      nlinarith)
    linarith
  · set Y := nu - t - nu * t^2 with hY
    have e : (1 - t^2) * (1 + nu * t) = 1 + t * Y := by rw [hY]; ring
    rw [e]
    have hx : -1 < t * Y := by
      have : 0 < (1 - t^2) * (1 + nu * t) := mul_pos (by linarith) (by positivity)
      linarith
    refine le_exp_of_cubic hx ?_
    have := mul_nonneg h0 Pb
    nlinarith

/-! ### step 6 -/

lemma step6 (s : ℝ) (hs : 0 < s) (m : ℕ) (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ gg s) :
    max (N1 s m 1 (fun _ => y)) (N2 s m 1 (fun _ => y))
      ≤ PP s * Real.exp ((m:ℝ)/(m+2) * sg s * qq ((m:ℝ)/(m+2)) (sg s)) := by
  have ht0 := sg_pos hs
  have ht1 := sg_lt hs
  have H := step8 m (sg s) ht0.le ht1
  set t := sg s with ht
  set nu : ℝ := (m:ℝ)/(m+2) with hnu
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : 0 ≤ nu := by positivity
  have hn1 : nu ≤ 1 := by rw [hnu, div_le_one (by positivity)]; linarith
  have hm : (m:ℝ) * (1 - nu) = 2 * nu := by rw [hnu]; field_simp; ring
  have h1t : 0 < 1 - t := by linarith
  have es : s = 2 * t / (1 - t) := by
    have : (2:ℝ) + s ≠ 0 := by linarith
    rw [eq_div_iff h1t.ne', ht]; unfold sg; field_simp; ring
  have eP : PP s = 1 / (1 - t) := by
    unfold PP; rw [es]; field_simp; ring
  have eg : gg s = 1 + t := rfl
  rw [eg] at h2
  have em : (m:ℝ) = 2 * nu / (1 - nu) ∧ nu < 1 := by
    have : nu < 1 := by rw [hnu, div_lt_one (by positivity)]; linarith
    refine ⟨?_, this⟩
    rw [eq_div_iff (by linarith : (1:ℝ) - nu ≠ 0)]; exact hm
  have hnu1 : 1 - nu ≠ 0 := by linarith [em.2]
  have ed : (m:ℝ) + (1:ℕ) + 1 = 2 / (1 - nu) := by
    rw [em.1]; push_cast; field_simp; ring
  have h1y : y ≠ 0 := by linarith
  have h1t' : (1:ℝ) + t ≠ 0 := by linarith
  have e1 : N1 s m 1 (fun _ => y)
      = PP s * (nu * (1 - t^2) * y + (1 - nu) * (1 + t - t * y)) := by
    unfold N1 BB tt
    rw [Fin.sum_univ_one, Fin.prod_univ_one, ed, eP, ← ht, em.1, es]
    field_simp
    ring
  have e2 : N2 s m 1 (fun _ => y) = PP s * (nu * (1 - t) * y + (1 - nu)) := by
    unfold N2 BB tt
    rw [Fin.sum_univ_one, Fin.prod_univ_one, ed, eg, eP, ← ht, em.1, es]
    field_simp
    ring
  have hP : 0 ≤ PP s := by unfold PP; linarith
  rw [e1, e2]
  refine max_le (mul_le_mul_of_nonneg_left (le_trans ?_ H) hP)
    (mul_le_mul_of_nonneg_left (le_trans ?_ (le_trans (le_max_left _ _) H)) hP)
  · set M := max (1 - nu * t^2) ((1 - t^2) * (1 + nu * t)) with hM
    have a : 1 - nu * t^2 ≤ M := le_max_left _ _
    have b : (1 - t^2) * (1 + nu * t) ≤ M := le_max_right _ _
    -- affine in y on [1, 1+t]
    set k := nu * (1 - t^2) - (1 - nu) * t with hk
    have e : nu * (1 - t^2) * y + (1 - nu) * (1 + t - t * y) = (1 - nu) * (1 + t) + k * y := by
      rw [hk]; ring
    rw [e]
    rcases le_total 0 k with h | h
    · have := mul_le_mul_of_nonneg_left h2 h
      refine le_trans ?_ b
      have e' : (1 - nu) * (1 + t) + k * (1 + t) = (1 - t^2) * (1 + nu * t) := by rw [hk]; ring
      linarith
    · have := mul_le_mul_of_nonpos_left h1 h
      refine le_trans ?_ a
      have e' : (1 - nu) * (1 + t) + k * 1 = 1 - nu * t^2 := by rw [hk]; ring
      linarith
  · have c : 0 ≤ nu * (1 - t) := mul_nonneg hn0 h1t.le
    have := mul_le_mul_of_nonneg_left h2 c
    nlinarith

end Loc

open Finset Loc

set_option maxHeartbeats 1000000 in
/-- steps 4-8 -/
theorem loc : ILoc := by
  intro s hs w m hw q b c hb hc h hv a hh hhv ha
  have ht0 := sg_pos hs
  have ht1 := sg_lt hs
  have hg := gg_pos hs
  have hg1 : 1 ≤ gg s := by unfold gg; linarith
  have hg2 : gg s ≤ 2 := by unfold gg; linarith
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set d : ℝ := (m:ℝ) + (w'+1 : ℕ) + 1 with hd
  have hd2 : 2 ≤ d := by
    rw [hd]; push_cast
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have : (0:ℝ) ≤ w' := Nat.cast_nonneg _
    linarith
  have hd0 : 0 < d := by linarith
  set y : Fin (w'+1) → ℝ := fun i => 1 + (q i : ℝ) / ((q i : ℝ) + 1) * sg s with hy
  have hyb : ∀ i, 1 ≤ y i ∧ y i ≤ gg s := by
    intro i
    have h0 : 0 ≤ (q i : ℝ) / ((q i : ℝ) + 1) := by positivity
    have h1 : (q i : ℝ) / ((q i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have := mul_nonneg h0 ht0.le
    have := mul_le_mul_of_nonneg_right h1 ht0.le
    constructor
    · simp only [hy]; linarith
    · simp only [hy, gg]; linarith
  -- the raised values
  set h' : Fin (w'+1) → ℝ := fun i => 1 + s/((q i:ℝ)+1) * ∑ j, max (c i j) (1/(2+s)) with hh'
  set X : Fin (w'+1) → ℝ := fun i => ∏ j, (1 + xx s (c i j)) with hX
  set Xb : ℝ := ∏ j, (1 + xx s (b j)) with hXb
  have h_le : ∀ i, h i ≤ h' i := by
    intro i
    rw [hh i]
    simp only [hh']
    have : 0 ≤ s/((q i:ℝ)+1) := by positivity
    have := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun j (_ : j ∈ univ) => le_max_left (c i j) (1/(2+s))) this
    linarith
  have h_pos : ∀ i, 0 < h i := by
    intro i
    rw [hh i]
    have : 0 ≤ ∑ j, c i j := sum_nonneg fun j _ => (hc i j).le
    positivity
  have h'eq : ∀ i, h' i = y i + gg s / ((q i:ℝ)+1) * ∑ j, xx s (c i j) := by
    intro i
    have e : s * ∑ j, max (c i j) (1/(2+s)) = (q i : ℝ) * sg s + gg s * ∑ j, xx s (c i j) := by
      rw [mul_sum]
      simp only [max_eq_xx hs]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hh', hy]
    rw [div_mul_eq_mul_div, e]
    ring
  have h'low : ∀ i, y i ≤ h' i := by
    intro i
    rw [h'eq i]
    have : 0 ≤ ∑ j, xx s (c i j) := sum_nonneg fun j _ => xx_nonneg hs _
    have : 0 ≤ gg s / ((q i:ℝ)+1) * ∑ j, xx s (c i j) := by positivity
    linarith
  have h'up : ∀ i, h' i ≤ y i * X i := by
    intro i
    have hS : 0 ≤ ∑ j, xx s (c i j) := sum_nonneg fun j _ => xx_nonneg hs _
    have hXi : 1 + ∑ j, xx s (c i j) ≤ X i :=
      one_add_sum_le_prod _ _ fun j _ => xx_nonneg hs _
    have hy1 := (hyb i).1
    have h1 := mul_le_mul_of_nonneg_left hXi (le_trans zero_le_one hy1)
    refine le_trans ?_ h1
    rw [h'eq i]
    have key : gg s / ((q i:ℝ)+1) * ∑ j, xx s (c i j) ≤ y i * ∑ j, xx s (c i j) := by
      rcases Nat.eq_zero_or_pos (q i) with h0 | h0
      · have : ∑ j, xx s (c i j) = 0 := by
          have : IsEmpty (Fin (q i)) := by rw [h0]; infer_instance
          simp
        rw [this, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (le_trans ?_ hy1) hS
        have : (1:ℝ) ≤ q i := by exact_mod_cast h0
        rw [div_le_one (by positivity)]; linarith
    linarith
  set H : ℝ := ∏ i, h i with hH
  set Y : ℝ := ∏ i, y i with hY
  have hH0 : 0 < H := prod_pos fun i _ => h_pos i
  have hY0 : 0 < Y := prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hyb i).1
  have hXb1 : 1 + ∑ j, xx s (b j) ≤ Xb := one_add_sum_le_prod _ _ fun j _ => xx_nonneg hs _
  have hSb : 0 ≤ ∑ j, xx s (b j) := sum_nonneg fun j _ => xx_nonneg hs _
  have hHup : H ≤ Y * ∏ i, X i := by
    rw [hH, hY, ← prod_mul_distrib]
    exact prod_le_prod (fun i _ => (h_pos i).le) fun i _ => le_trans (h_le i) (h'up i)
  set B : ℝ := BB s m (w'+1) y with hB
  have hB1 : 1 ≤ B := by
    rw [hB]; unfold BB
    have h0 : 0 ≤ ∑ i, tt s (y i) := sum_nonneg fun i _ => tt_nonneg hs (hyb i).1 (hyb i).2
    have : 0 ≤ ((m:ℝ) * sg s + ∑ i, tt s (y i)) / ((m:ℝ) + (w'+1 : ℕ) + 1) := by positivity
    linarith
  -- raise every b and c to at least 1/(2+s)
  set H' : ℝ := ∏ i, h' i with hH'
  set hv' : ℝ := 1 + s / d * (∑ j, max (b j) (1/(2+s)) + ∑ i, 1 / (((q i : ℝ) + 1) * h' i)) with hhv'
  have h'pos : ∀ i, 0 < h' i := fun i => lt_of_lt_of_le (h_pos i) (h_le i)
  have hHH : H ≤ H' := prod_le_prod (fun i _ => (h_pos i).le) fun i _ => h_le i
  have expand : ∀ (f : Fin (w'+1) → ℝ) (β : ℝ), (∀ i, 0 < f i) →
      (1 + s / d * (β + ∑ i, 1 / (((q i : ℝ) + 1) * f i))) * ∏ i, f i
        = ∏ i, f i + s / d * (β * ∏ i, f i + ∑ i, (∏ k ∈ univ.erase i, f k) / ((q i : ℝ) + 1)) := by
    intro f β hf
    have e : (∑ i, 1 / (((q i : ℝ) + 1) * f i)) * ∏ i, f i
        = ∑ i, (∏ k ∈ univ.erase i, f k) / ((q i : ℝ) + 1) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      have hi := (hf i).ne'
      have hq : (q i:ℝ) + 1 ≠ 0 := by positivity
      rw [← mul_prod_erase univ f (mem_univ i)]
      field_simp
    rw [← e]; ring
  have hmono : hv * H ≤ hv' * H' := by
    rw [hhv, hhv', hH, hH', expand h _ h_pos, expand h' _ h'pos]
    rw [← hH, ← hH']
    refine add_le_add hHH (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg hs.le hd0.le))
    · refine mul_le_mul (sum_le_sum fun j _ => le_max_left _ _) hHH hH0.le ?_
      exact sum_nonneg fun j _ => le_trans (hb j).le (le_max_left _ _)
    · refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by positivity)
      exact prod_le_prod (fun k _ => (h_pos k).le) fun k _ => h_le k
  have hv0 : 0 < hv := by
    rw [hhv]
    have h1 : 0 ≤ ∑ j, b j := sum_nonneg fun j _ => (hb j).le
    have h2 : 0 ≤ ∑ i, 1 / (((q i : ℝ) + 1) * h i) :=
      sum_nonneg fun i _ => by
        have := h_pos i
        positivity
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hs.le hd0.le) (add_nonneg h1 h2))
  have hv'0 : 0 < hv' := by
    have h1 : 0 ≤ ∑ j, max (b j) (1/(2+s)) :=
      sum_nonneg fun j _ => le_trans (hb j).le (le_max_left _ _)
    have h2 : 0 ≤ ∑ i, 1 / (((q i : ℝ) + 1) * h' i) :=
      sum_nonneg fun i _ => by
        have := h'pos i
        positivity
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hs.le hd0.le) (add_nonneg h1 h2))
  -- bound of hv'
  have hvup : hv' ≤ B * Xb := by
    have hbsum : s * ∑ j, max (b j) (1/(2+s)) = (m : ℝ) * sg s + gg s * ∑ j, xx s (b j) := by
      rw [mul_sum]
      simp only [max_eq_xx hs]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hisum : s * ∑ i, 1 / (((q i : ℝ) + 1) * h' i) ≤ ∑ i, tt s (y i) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hy0 : 0 < y i := lt_of_lt_of_le zero_lt_one (hyb i).1
      have e : tt s (y i) = s * (1 / (((q i : ℝ) + 1) * y i)) := by
        have hq : (q i:ℝ) + 1 ≠ 0 := by positivity
        have h2 : (2:ℝ) + s ≠ 0 := by linarith
        have e0 : (1 + s) * (2 - y i) - y i = s / ((q i:ℝ)+1) := by
          simp only [hy]; unfold sg; field_simp; ring
        unfold tt
        rw [div_sub_one hy0.ne', e0]; field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) hs.le
      exact mul_le_mul_of_nonneg_left (h'low i) (by positivity)
    have hxb : gg s / d * ∑ j, xx s (b j) ≤ B * ∑ j, xx s (b j) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hB1) hSb
      rw [div_le_one hd0]; linarith
    have h1 : hv' ≤ B + gg s / d * ∑ j, xx s (b j) := by
      have eB : B = 1 + ((m:ℝ) * sg s + ∑ i, tt s (y i)) / d := rfl
      have e1 : hv' = 1 + (s * ∑ j, max (b j) (1/(2+s))
          + s * ∑ i, 1 / (((q i : ℝ) + 1) * h' i)) / d := by
        rw [hhv']; ring
      have e2 : B + gg s / d * ∑ j, xx s (b j)
          = 1 + ((m:ℝ) * sg s + gg s * ∑ j, xx s (b j) + ∑ i, tt s (y i)) / d := by
        rw [eB]; ring
      rw [e1, e2, hbsum]
      have := div_le_div_of_nonneg_right
        (add_le_add_right hisum ((m:ℝ) * sg s + gg s * ∑ j, xx s (b j))) hd0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hXb1 (le_trans zero_le_one hB1)
    nlinarith
  have hXb0 : 1 ≤ Xb := le_trans (by linarith) hXb1
  set PX : ℝ := ∏ i, X i with hPX
  have hPX0 : 0 ≤ PX := prod_nonneg fun i _ => prod_nonneg fun j _ => by
    have := xx_nonneg hs (c i j); linarith
  have hH'up : H' ≤ Y * PX := by
    rw [hH', hY, hPX, ← prod_mul_distrib]
    exact prod_le_prod (fun i _ => (h'pos i).le) fun i _ => h'up i
  have hH'0 : 0 < H' := prod_pos fun i _ => h'pos i
  -- LHS
  have hsa : s * a = s / d / hv := by
    rw [ha]; field_simp
  have eL : hv * H * (1 + xx s a) = max (hv * H) ((hv * H + s / d * H) / gg s) := by
    rw [one_add_xx hs, mul_max_of_nonneg _ _ (mul_nonneg hv0.le hH0.le), mul_one, hsa]
    congr 1
    field_simp
  have u1 : hv * H ≤ N1 s m (w'+1) y * (Xb * PX) := by
    refine le_trans hmono (le_trans (mul_le_mul hvup hH'up hH'0.le
      (mul_nonneg (le_trans zero_le_one hB1) (le_trans zero_le_one hXb0))) (le_of_eq ?_))
    unfold N1; rw [← hB, ← hY]; ring
  have u2 : (hv * H + s / d * H) / gg s ≤ N2 s m (w'+1) y * (Xb * PX) := by
    have hsd : 0 ≤ s / d := div_nonneg hs.le hd0.le
    have a1 : hv * H + s / d * H ≤ (hv' + s / d) * H' := by
      have := mul_le_mul_of_nonneg_left hHH hsd
      nlinarith
    have a2 : hv' + s / d ≤ (B + s / d) * Xb := by
      have := mul_le_mul_of_nonneg_left hXb0 hsd
      nlinarith
    have a3 := le_trans a1 (mul_le_mul a2 hH'up hH'0.le
      (mul_nonneg (add_nonneg (le_trans zero_le_one hB1) hsd) (le_trans zero_le_one hXb0)))
    refine le_trans (div_le_div_of_nonneg_right a3 hg.le) (le_of_eq ?_)
    unfold N2; rw [← hB, ← hY, ← hd]; ring
  have hXP : 0 ≤ Xb * PX := mul_nonneg (le_trans zero_le_one hXb0) hPX0
  have h5 := reduce s hs m w' y hyb
  have h6 := step6 s hs m (y 0) (hyb 0).1 (hyb 0).2
  have h56 := le_trans h5 (mul_le_mul_of_nonneg_left h6 (pow_nonneg hg.le w'))
  rw [eL]
  refine le_trans (max_le (le_trans u1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hXP))
    (le_trans u2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hXP))) ?_
  refine le_trans (mul_le_mul_of_nonneg_right h56 hXP) (le_of_eq ?_)
  ring

/-- the antiderivative of step 8 -/
noncomputable def FF (ν X : ℝ) : ℝ :=
  -ν * X * ((27/25) * (1 / (1 + 2 * X^2))
    + ν^2 * (91/50) * ((1 / (1 + 2 * X^2))^3 / 5 + 6 * (1 / (1 + 2 * X^2))^4 / 35))

lemma FF_deriv (ν X : ℝ) : HasDerivAt (FF ν)
    (ν * (1 / (1 + 2 * X^2)) * qq ν (1 / (1 + 2 * X^2))) X := by
  have h0 : (1:ℝ) + 2 * X^2 ≠ 0 := by positivity
  have hS : HasDerivAt (fun X : ℝ => 1 / (1 + 2 * X^2)) (-(4 * X) / (1 + 2 * X^2)^2) X := by
    have hD : HasDerivAt (fun X : ℝ => 1 + 2 * X^2) (4 * X) X := by
      refine (((hasDerivAt_pow 2 X).const_mul 2).const_add 1).congr_deriv ?_
      norm_num; ring
    simp only [one_div]
    exact hD.inv h0
  have h1 := (hasDerivAt_id X).const_mul (-ν)
  have h2 := (hS.const_mul (27/25 : ℝ)).add
    ((((hS.pow 3).div_const 5).add (((hS.pow 4).const_mul 6).div_const 35)).const_mul (ν^2 * (91/50)))
  refine (h1.mul h2).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, id]
  unfold qq
  push_cast
  field_simp
  ring

lemma FF_zero (ν : ℝ) : FF ν 0 = 0 := by simp [FF]

lemma FF_lim (ν : ℝ) : Filter.Tendsto (FF ν) Filter.atTop (nhds 0) := by
  have hS : Filter.Tendsto (fun X : ℝ => 1 / (1 + 2 * X^2)) Filter.atTop (nhds 0) := by
    simp only [one_div]
    refine Filter.Tendsto.inv_tendsto_atTop ?_
    exact Filter.tendsto_atTop_add_const_left _ 1
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
  have hXS : Filter.Tendsto (fun X : ℝ => X * (1 / (1 + 2 * X^2))) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with X hX
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with X hX
      rw [mul_one_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hX]
      nlinarith
  have h := (hXS.mul ((tendsto_const_nhds (x := (27/25 : ℝ))).add
    ((((hS.pow 2).div_const 5).add (((hS.pow 3).const_mul 6).div_const 35)).const_mul (ν^2 * (91/50))))).const_mul (-ν)
  simp only [zero_mul, mul_zero] at h
  refine h.congr fun X => ?_
  unfold FF; ring

end Ran

end

section

/-! Package L2: elimination on a rooted tree, `det (X + i R) = X^n * prod h`. -/

namespace Ran
open Finset Matrix

namespace Rooted
variable {n : ℕ} (R : Rooted n) {G : SimpleGraph (Fin n)}

lemma nbr (h : R.Of G) (v : Fin n) [Fintype (G.neighborSet v)] :
    G.neighborFinset v = R.ch v ∪ (if v = R.r then ∅ else {R.par v}) := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, h v u, mem_union, mem_ch]
  by_cases hv : v = R.r
  · simp [hv, eq_comm]
  · simp [hv, eq_comm, or_comm]

lemma par_notMem_ch {v : Fin n} (hv : v ≠ R.r) : R.par v ∉ R.ch v := by
  rw [mem_ch]
  rintro ⟨h1, h2⟩
  have a := R.hlt _ h1
  have b := R.hlt _ hv
  rw [h2] at a
  omega

lemma degree_eq (h : R.Of G) (v : Fin n) [Fintype (G.neighborSet v)] : G.degree v = R.deg v := by
  rw [← G.card_neighborFinset_eq_degree, R.nbr h v, deg]
  by_cases hv : v = R.r
  · simp [hv]
  · rw [if_neg hv, if_neg hv, card_union_of_disjoint (disjoint_singleton_right.2 (R.par_notMem_ch hv)),
      card_singleton]

lemma dep_ne_par {v : Fin n} (hv : v ≠ R.r) : R.par v ≠ v := by
  intro e
  have := R.hlt v hv
  rw [e] at this
  omega

end Rooted

theorem elim_holds : IElim := by
  intro n G _ R hR X hX
  set t : ℂ := Complex.I / (X : ℂ) with ht
  set β : Fin n → ℂ := fun c => t * ((1 / Real.sqrt ((R.deg c : ℝ) * R.deg (R.par c)) : ℝ) : ℂ) with hβ
  set s : ℝ := 1 / X ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set D : Fin n → ℂ := fun v => ((R.hh s v : ℝ) : ℂ) with hD
  have D0 : ∀ v, D v ≠ 0 := fun v => by
    simp only [hD, ne_eq, Complex.ofReal_eq_zero]; exact (R.hh_pos hs0 v).ne'
  -- the triangular factor: entry in the parent row, child column
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p c => if c ∈ R.ch p then β c / D c else 0 with hE
  set M : Matrix (Fin n) (Fin n) ℂ := 1 + t • (rm G).map (algebraMap ℝ ℂ) with hM
  -- the diagonal identity
  have diag : ∀ u, D u + ∑ c ∈ R.ch u, β c ^ 2 / D c = 1 := by
    intro u
    have key : ∀ c ∈ R.ch u, β c ^ 2 / D c = -((s / R.deg u * R.aa s c : ℝ) : ℂ) := by
      intro c hc
      have hcp := (R.mem_ch.1 hc).2
      have h2 : (1 / Real.sqrt ((R.deg c : ℝ) * R.deg u)) ^ 2 = 1 / ((R.deg c : ℝ) * R.deg u) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have h3 : t ^ 2 = -(s : ℂ) := by
        rw [ht, hs, div_pow, Complex.I_sq]; push_cast; ring
      simp only [hβ, hcp]
      rw [mul_pow, h3, ← Complex.ofReal_pow, h2]
      simp only [hD, Rooted.aa]
      push_cast
      ring
    rw [sum_congr rfl key, sum_neg_distrib, ← Complex.ofReal_sum, ← mul_sum]
    simp only [hD]
    rw [R.hh_eq s u]
    push_cast
    ring
  -- entries of M
  have Mapp : ∀ u v, M u v = (if u = v then 1 else 0) + (if v ∈ R.ch u then β v else 0)
      + (if u ∈ R.ch v then β u else 0) := by
    intro u v
    have excl : ¬ (v ∈ R.ch u ∧ u ∈ R.ch v) := by
      rintro ⟨a, b⟩
      have a1 := R.meas a
      have b1 := R.meas b
      omega
    have adj : G.Adj u v ↔ v ∈ R.ch u ∨ u ∈ R.ch v := by
      rw [hR u v, R.mem_ch, R.mem_ch]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact Or.inr ⟨a, b.symm⟩
        · exact Or.inl ⟨a, b.symm⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact Or.inr ⟨a, b.symm⟩
        · exact Or.inl ⟨a, b.symm⟩
    have off : t * (algebraMap ℝ ℂ) (rm G u v)
        = (if v ∈ R.ch u then β v else 0) + (if u ∈ R.ch v then β u else 0) := by
      unfold rm
      rw [Matrix.of_apply, R.degree_eq hR u, R.degree_eq hR v]
      by_cases h1 : v ∈ R.ch u
      · have h2 : u ∉ R.ch v := fun b => excl ⟨h1, b⟩
        rw [if_pos (adj.2 (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
        simp only [hβ, (R.mem_ch.1 h1).2, mul_comm (R.deg u : ℝ), Complex.coe_algebraMap]
      · by_cases h2 : u ∈ R.ch v
        · rw [if_pos (adj.2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
          simp only [hβ, (R.mem_ch.1 h2).2, Complex.coe_algebraMap]
        · rw [if_neg (fun a => (adj.1 a).elim h1 h2), if_neg h1, if_neg h2, map_zero, mul_zero, add_zero]
    simp only [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    rw [off, add_assoc]
  -- factorisation
  have fac : (1 + E) * Matrix.diagonal D * (1 + E)ᵀ = M := by
    have e1 : (1 + E) * Matrix.diagonal D * (1 + E)ᵀ
        = Matrix.diagonal D + E * Matrix.diagonal D + Matrix.diagonal D * Eᵀ + E * Matrix.diagonal D * Eᵀ := by
      rw [transpose_add, transpose_one]
      noncomm_ring
    have eED : ∀ u v, (E * Matrix.diagonal D) u v = if v ∈ R.ch u then β v else 0 := by
      intro u v
      rw [Matrix.mul_diagonal]
      simp only [hE, Matrix.of_apply]
      split
      · rw [div_mul_cancel₀ _ (D0 v)]
      · rw [zero_mul]
    have eDE : ∀ u v, (Matrix.diagonal D * Eᵀ) u v = if u ∈ R.ch v then β u else 0 := by
      intro u v
      rw [Matrix.diagonal_mul]
      simp only [hE, Matrix.transpose_apply, Matrix.of_apply]
      split
      · rw [mul_div_cancel₀ _ (D0 u)]
      · rw [mul_zero]
    have eEDE : ∀ u v, (E * Matrix.diagonal D * Eᵀ) u v
        = if u = v then ∑ c ∈ R.ch u, β c ^ 2 / D c else 0 := by
      intro u v
      have term : ∀ c, (E * Matrix.diagonal D) u c * Eᵀ c v
          = (if c ∈ R.ch u then β c else 0) * (if c ∈ R.ch v then β c / D c else 0) := by
        intro c
        rw [eED, Matrix.transpose_apply]
        rfl
      rw [Matrix.mul_apply, sum_congr rfl fun c _ => term c]
      split
      · rename_i huv
        subst huv
        rw [← sum_filter_add_sum_filter_not univ (fun c => c ∈ R.ch u), filter_univ_mem]
        rw [sum_eq_zero (s := univ.filter fun c => c ∉ R.ch u), add_zero]
        · refine sum_congr rfl fun c hc => ?_
          rw [if_pos hc, if_pos hc]; ring
        · intro c hc
          rw [if_neg (mem_filter.1 hc).2, zero_mul]
      · rename_i huv
        refine sum_eq_zero fun c _ => ?_
        by_cases h1 : c ∈ R.ch u
        · have h2 : c ∉ R.ch v := fun h2 => huv ((R.mem_ch.1 h1).2.symm.trans (R.mem_ch.1 h2).2)
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [e1]
    ext u v
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, eED, eDE, eEDE, Mapp, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, if_pos rfl, if_pos rfl, ← diag u]
      ring
    · rw [if_neg huv, if_neg huv, if_neg huv]
      ring
  have detE : (1 + E).det = 1 := by
    have bt : (1 + E).BlockTriangular R.dep := by
      intro i j hij
      have hne : i ≠ j := fun e => by subst e; omega
      have : j ∉ R.ch i := fun h => by
        have h1 := R.mem_ch.1 h
        have h2 := R.hlt j h1.1
        rw [h1.2] at h2
        omega
      simp [hE, hne, this]
    rw [bt.det]
    refine prod_eq_one fun k _ => ?_
    have : (1 + E).toSquareBlock R.dep k = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have : j ∉ R.ch i := fun h => by
        have h1 := R.mem_ch.1 h
        have h2 := R.hlt j h1.1
        rw [h1.2] at h2
        omega
      simp [Matrix.toSquareBlock_def, hE, this, Matrix.one_apply, Subtype.ext_iff]
    rw [this, det_one]
  have detM : M.det = ((∏ v, R.hh s v : ℝ) : ℂ) := by
    rw [← fac, det_mul, det_mul, det_transpose, detE, det_diagonal, one_mul, mul_one, Complex.ofReal_prod]
  have hsplit : (X : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (rm G).map (algebraMap ℝ ℂ)
      = (X : ℂ) • M := by
    have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    rw [hM, smul_add, smul_smul, ht, mul_div_cancel₀ _ hXc]
  rw [hsplit, det_smul, detM, Fintype.card_fin, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.normSq_ofReal, sq]

end Ran

end

section

/-! Package L3: a root of type U, and the regrouping over the vertices of type M. -/

namespace Ran
open Finset

lemma mkRooted {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsTree) (r : Fin n) :
    ∃ R : Rooted n, R.r = r ∧ R.Of G := by
  classical
  have step : ∀ v, ∃ u, v ≠ r → G.Adj v u ∧ G.dist r u < G.dist r v := by
    intro v
    by_cases hv : v = r
    · exact ⟨v, fun h => absurd hv h⟩
    obtain ⟨p, hp⟩ := (hG.connected.preconnected v r).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ u _ h q =>
      refine ⟨u, fun _ => ⟨h, ?_⟩⟩
      have h1 := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [SimpleGraph.dist_comm (u := r), SimpleGraph.dist_comm (u := r)]
      omega
  choose par hpar using step
  let R : Rooted n := ⟨r, par, fun v => G.dist r v, fun v hv => (hpar v hv).2⟩
  refine ⟨R, rfl, ?_⟩
  set S : Finset (Sym2 (Fin n)) := (univ.erase r).image (fun v => s(v, par v)) with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, mem_image] at he
    obtain ⟨v, hv, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hpar v (ne_of_mem_erase hv)).1
  have hcard : S.card = (univ.erase r).card := by
    refine card_image_of_injOn fun v hv w hw e => ?_
    rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · have a := (hpar v (ne_of_mem_erase hv)).2
      have b := (hpar w (ne_of_mem_erase hw)).2
      rw [h2] at a
      rw [← h1] at b
      omega
  have heq : S = G.edgeFinset := by
    refine eq_of_subset_of_card_le hsub ?_
    have h1 := hG.card_edgeFinset
    rw [hcard, card_erase_of_mem (mem_univ r), card_univ]
    omega
  intro u v
  constructor
  · intro h
    have : s(u, v) ∈ S := by rw [heq, SimpleGraph.mem_edgeFinset]; exact h
    rw [hS, mem_image] at this
    obtain ⟨x, hx, e⟩ := this
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact Or.inl ⟨ne_of_mem_erase hx, h2.symm⟩
    · subst h1
      exact Or.inr ⟨ne_of_mem_erase hx, h2.symm⟩
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · rw [e]; exact (hpar u h).1
    · rw [e]; exact (hpar v h).1.symm

namespace Rooted
variable {n : ℕ} (R : Rooted n)

open Classical in
noncomputable def uch (v : Fin n) : Finset (Fin n) := (R.ch v).filter fun c => R.isU c
open Classical in
noncomputable def mch (v : Fin n) : Finset (Fin n) := (R.ch v).filter fun c => ¬ R.isU c
open Classical in
noncomputable def mset : Finset (Fin n) := univ.filter fun v => ¬ R.isU v

lemma mem_uch {v c : Fin n} : c ∈ R.uch v ↔ c ∈ R.ch v ∧ R.isU c := by simp [uch]
lemma mem_mch {v c : Fin n} : c ∈ R.mch v ↔ c ∈ R.ch v ∧ ¬ R.isU c := by simp [mch]
lemma mem_mset {v : Fin n} : v ∈ R.mset ↔ ¬ R.isU v := by simp [mset]

lemma uch_pos {v : Fin n} (h : v ∈ R.mset) : 1 ≤ (R.uch v).card := by
  rw [mem_mset, isU_iff] at h
  push Not at h
  obtain ⟨c, hc, hu⟩ := h
  exact card_pos.2 ⟨c, R.mem_uch.2 ⟨hc, hu⟩⟩

lemma par_mset {v : Fin n} (hv : v ≠ R.r) (hu : R.isU v) : R.par v ∈ R.mset := by
  rw [mem_mset, isU_iff]
  push Not
  exact ⟨v, R.mem_ch.2 ⟨hv, rfl⟩, hu⟩

lemma ch_par {u v c : Fin n} (h : c ∈ R.ch u) (h' : c ∈ R.ch v) : u = v :=
  (R.mem_ch.1 h).2.symm.trans (R.mem_ch.1 h').2

lemma uch_disj (s : Finset (Fin n)) : (s : Set (Fin n)).PairwiseDisjoint R.uch := by
  intro a _ b _ hab
  refine disjoint_left.2 fun x hx hx' => hab ?_
  exact R.ch_par (R.mem_uch.1 hx).1 (R.mem_uch.1 hx').1

lemma ch_disj (s : Finset (Fin n)) : (s : Set (Fin n)).PairwiseDisjoint R.ch := by
  intro a _ b _ hab
  exact disjoint_left.2 fun x hx hx' => hab (R.ch_par hx hx')

/-- the vertices counted at `v` -/
noncomputable def gr (v : Fin n) : Finset (Fin n) := R.mch v ∪ (R.uch v).biUnion R.ch

lemma prod_gr {β : Type*} [CommMonoid β] (f : Fin n → β) (v : Fin n) :
    ∏ x ∈ R.gr v, f x = (∏ j ∈ R.mch v, f j) * ∏ i ∈ R.uch v, ∏ k ∈ R.ch i, f k := by
  rw [gr, prod_union, prod_biUnion (R.ch_disj _)]
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx'
  have := R.ch_par (R.mem_mch.1 hx).1 hxi
  subst this
  have a := R.meas (R.mem_uch.1 hi).1
  omega

section root
variable (hr : R.isU R.r)
include hr

lemma r_notMem : R.r ∉ R.mset := by rw [mem_mset]; exact fun h => h hr

lemma univ_split {β : Type*} [CommMonoid β] (f : Fin n → β) :
    ∏ v, f v = f R.r * ∏ v ∈ R.mset, (f v * ∏ i ∈ R.uch v, f i) := by
  classical
  have h1 : (univ : Finset (Fin n)) = insert R.r (R.mset ∪ R.mset.biUnion R.uch) := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rw [mem_insert, mem_union, mem_biUnion]
    by_cases hx : x = R.r
    · exact Or.inl hx
    by_cases hu : R.isU x
    · exact Or.inr (Or.inr ⟨R.par x, R.par_mset hx hu, R.mem_uch.2 ⟨R.mem_ch.2 ⟨hx, rfl⟩, hu⟩⟩)
    · exact Or.inr (Or.inl (R.mem_mset.2 hu))
  have h2 : R.r ∉ R.mset ∪ R.mset.biUnion R.uch := by
    rw [mem_union, mem_biUnion]
    rintro (h | ⟨v, _, h⟩)
    · exact R.r_notMem hr h
    · exact (R.mem_ch.1 (R.mem_uch.1 h).1).1 rfl
  have h3 : Disjoint R.mset (R.mset.biUnion R.uch) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, _, h⟩ := mem_biUnion.1 hx'
    exact R.mem_mset.1 hx (R.mem_uch.1 h).2
  rw [h1, prod_insert h2, prod_union h3, prod_biUnion (R.uch_disj _), ← prod_mul_distrib]

lemma mset_split {β : Type*} [CommMonoid β] (f : Fin n → β) :
    ∏ v ∈ R.mset, f v = (∏ c ∈ R.ch R.r, f c) * ∏ v ∈ R.mset, ∏ x ∈ R.gr v, f x := by
  classical
  have chM : ∀ c ∈ R.ch R.r, c ∈ R.mset := fun c hc =>
    R.mem_mset.2 ((R.isU_iff _).1 hr c hc)
  have grspec : ∀ v ∈ R.mset, ∀ x ∈ R.gr v, x ∈ R.mset ∧ x ≠ R.r ∧
      ((R.par x = v ∧ R.par x ∈ R.mset) ∨ (R.isU (R.par x) ∧ R.par x ≠ R.r ∧ R.par (R.par x) = v)) := by
    intro v hv x hx
    rw [gr, mem_union, mem_biUnion] at hx
    rcases hx with hx | ⟨i, hi, hx⟩
    · rw [mem_mch] at hx
      have h := R.mem_ch.1 hx.1
      exact ⟨R.mem_mset.2 hx.2, h.1, Or.inl ⟨h.2, h.2.symm ▸ hv⟩⟩
    · rw [mem_uch] at hi
      have h := R.mem_ch.1 hx
      have h' := R.mem_ch.1 hi.1
      refine ⟨R.mem_mset.2 ((R.isU_iff _).1 hi.2 x hx), h.1, Or.inr ?_⟩
      rw [h.2]
      exact ⟨hi.2, h'.1, h'.2⟩
  have h1 : R.mset = R.ch R.r ∪ R.mset.biUnion R.gr := by
    ext x
    rw [mem_union, mem_biUnion]
    constructor
    · intro hx
      have hxr : x ≠ R.r := fun e => R.r_notMem hr (e ▸ hx)
      have hxch : x ∈ R.ch (R.par x) := R.mem_ch.2 ⟨hxr, rfl⟩
      by_cases hp : R.par x = R.r
      · exact Or.inl (hp ▸ hxch)
      refine Or.inr ?_
      by_cases hu : R.isU (R.par x)
      · refine ⟨R.par (R.par x), R.par_mset hp hu, ?_⟩
        rw [gr, mem_union, mem_biUnion]
        exact Or.inr ⟨R.par x, R.mem_uch.2 ⟨R.mem_ch.2 ⟨hp, rfl⟩, hu⟩, hxch⟩
      · refine ⟨R.par x, R.mem_mset.2 hu, ?_⟩
        rw [gr, mem_union]
        exact Or.inl (R.mem_mch.2 ⟨hxch, R.mem_mset.1 hx⟩)
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact chM x hx
      · exact (grspec v hv x hx).1
  have h2 : Disjoint (R.ch R.r) (R.mset.biUnion R.gr) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, hv, h⟩ := mem_biUnion.1 hx'
    have hp := (R.mem_ch.1 hx).2
    rcases (grspec v hv x h).2.2 with ⟨_, b⟩ | ⟨_, b, _⟩
    · exact R.r_notMem hr (hp ▸ b)
    · exact b hp
  have h3 : (R.mset : Set (Fin n)).PairwiseDisjoint R.gr := by
    intro a ha b hb hab
    refine disjoint_left.2 fun x hx hx' => hab ?_
    rcases (grspec a ha x hx).2.2 with ⟨a1, a2⟩ | ⟨a1, _, a3⟩ <;>
      rcases (grspec b hb x hx').2.2 with ⟨b1, b2⟩ | ⟨b1, _, b3⟩
    · exact a1.symm.trans b1
    · exact absurd b1 (R.mem_mset.1 a2)
    · exact absurd a1 (R.mem_mset.1 b2)
    · exact a3.symm.trans b3
  conv_lhs => rw [h1]
  rw [prod_union h2, prod_biUnion h3]

end root
end Rooted

/-- step 1 -/
lemma exists_U {n : ℕ} (ho : Odd n) (hn : 0 < n) (G : SimpleGraph (Fin n)) (hG : G.IsTree) :
    ∃ R : Rooted n, R.Of G ∧ R.isU R.r := by
  classical
  obtain ⟨R, _, hR⟩ := mkRooted G hG ⟨0, hn⟩
  by_cases hr : R.isU R.r
  · exact ⟨R, hR, hr⟩
  have two : ∃ v ∈ R.mset, 1 < (R.uch v).card := by
    by_contra h
    push Not at h
    have one : ∀ v ∈ R.mset, (R.uch v).card = 1 := fun v hv =>
      le_antisymm (h v hv) (R.uch_pos hv)
    have e : univ.filter (fun v => R.isU v) = R.mset.biUnion R.uch := by
      ext x
      rw [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨_, hu⟩
        have hx : x ≠ R.r := fun e => hr (e ▸ hu)
        exact ⟨R.par x, R.par_mset hx hu, R.mem_uch.2 ⟨R.mem_ch.2 ⟨hx, rfl⟩, hu⟩⟩
      · rintro ⟨v, _, hx⟩
        exact ⟨mem_univ _, (R.mem_uch.1 hx).2⟩
    have c1 : (univ.filter fun v => R.isU v).card = R.mset.card := by
      rw [e, card_biUnion (R.uch_disj _), sum_congr rfl one, card_eq_sum_ones]
    have c2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun v => R.isU v)
    have c3 : (univ.filter fun v => ¬ R.isU v).card = R.mset.card := by
      unfold Rooted.mset
      congr!
    rw [c1, c3, card_univ, Fintype.card_fin] at c2
    exact (Nat.not_even_iff_odd.2 ho) ⟨_, c2.symm⟩
  obtain ⟨v, hv, h2⟩ := two
  obtain ⟨c, hc, c', hc', hcc⟩ := one_lt_card.1 h2
  rw [R.mem_uch] at hc hc'
  obtain ⟨R', hr', hR'⟩ := mkRooted G hG c
  refine ⟨R', hR', ?_⟩
  have hcv := R.mem_ch.1 hc.1
  have hc'v := R.mem_ch.1 hc'.1
  -- subtrees with the same parent edge have the same type
  have transfer : ∀ (k : ℕ) (y : Fin n), R.top - R.dep y = k → y ≠ R.r → y ≠ R'.r → R'.par y = R.par y →
      (R'.isU y ↔ R.isU y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y hk hy hy' hp
      have chs : R'.ch y = R.ch y := by
        have a := R.nbr hR y
        have b := R'.nbr hR' y
        rw [if_neg hy] at a
        rw [if_neg hy', hp] at b
        have d1 := R.par_notMem_ch hy
        have d2 := R'.par_notMem_ch hy'
        rw [hp] at d2
        have e := a.symm.trans b
        ext x
        have := Finset.ext_iff.1 e x
        simp only [mem_union, mem_singleton] at this
        constructor
        · intro hx
          rcases this.2 (Or.inl hx) with h | h
          · exact h
          · exact absurd (h ▸ hx) d2
        · intro hx
          rcases this.1 (Or.inl hx) with h | h
          · exact h
          · exact absurd (h ▸ hx) d1
      rw [R'.isU_iff, R.isU_iff, chs]
      refine forall₂_congr fun x hx => not_congr ?_
      have hx1 := R.mem_ch.1 hx
      have hx2 := R'.mem_ch.1 (chs.symm ▸ hx)
      exact ih _ (hk ▸ R.meas hx) x rfl hx1.1 hx2.1 (hx2.2.trans hx1.2.symm)
  have hcr : c = R'.r := hr'.symm
  rw [R'.isU_iff]
  intro y hy
  have hy1 := R'.mem_ch.1 hy
  have hyc : y ≠ c := hcr ▸ hy1.1
  have hpy : R'.par y = c := hy1.2.trans hcr.symm
  have hadj : G.Adj c y := by
    rw [hR' c y]
    exact Or.inr ⟨hy1.1, hpy.symm⟩
  have hmem : y ∈ R.ch c ∪ {v} := by
    have : y ∈ G.neighborFinset c := by rwa [SimpleGraph.mem_neighborFinset]
    rwa [R.nbr hR, if_neg hcv.1, hcv.2] at this
  rcases mem_union.1 hmem with h | h
  · have h' := R.mem_ch.1 h
    rw [transfer _ y rfl h'.1 hy1.1 (hpy.trans h'.2.symm)]
    exact (R.isU_iff _).1 hc.2 y h
  · rw [mem_singleton] at h
    subst h
    have hadj' : G.Adj y c' := by
      rw [hR y c']
      exact Or.inr ⟨hc'v.1, hc'v.2.symm⟩
    have hyr' : y ≠ R'.r := hy1.1
    have hc'ch : c' ∈ R'.ch y := by
      have : c' ∈ G.neighborFinset y := by rwa [SimpleGraph.mem_neighborFinset]
      rw [R'.nbr hR', if_neg hyr', hpy, mem_union, mem_singleton] at this
      exact this.resolve_right hcc.symm
    have h' := R'.mem_ch.1 hc'ch
    rw [R'.isU_iff]
    push Not
    refine ⟨c', hc'ch, ?_⟩
    rw [transfer _ c' rfl hc'v.1 h'.1 (h'.2.trans hc'v.2.symm)]
    exact hc'.2

lemma xx_nn_tree {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 ≤ xx s a := by
  have : 0 < gg s := by unfold gg sg; positivity
  unfold xx
  positivity

/-- step 2 -/
lemma root_bound {n : ℕ} (R : Rooted n) {s : ℝ} (hs : 0 < s) (hne : (R.ch R.r).Nonempty) :
    R.hh s R.r ≤ gg s * ∏ c ∈ R.ch R.r, (1 + xx s (R.aa s c)) := by
  have hg : 0 < gg s := by unfold gg sg; positivity
  have hk : R.deg R.r = (R.ch R.r).card := by simp [Rooted.deg]
  have hk0 : (0 : ℝ) < (R.ch R.r).card := by exact_mod_cast card_pos.2 hne
  have hk1 : (1 : ℝ) ≤ (R.ch R.r).card := by exact_mod_cast card_pos.2 hne
  have each : ∀ c ∈ R.ch R.r, s * R.aa s c ≤ sg s + gg s * xx s (R.aa s c) := by
    intro c _
    have e : gg s * xx s (R.aa s c) = s * max (R.aa s c - 1 / (2 + s)) 0 := by
      unfold xx; field_simp
    have e2 : sg s = s * (1 / (2 + s)) := by unfold sg; ring
    rw [e, e2]
    have := mul_le_mul_of_nonneg_left (le_max_left (R.aa s c - 1 / (2 + s)) 0) hs.le
    nlinarith
  have h1 := sum_le_sum each
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
  have hx : ∀ t : Finset (Fin n), 1 + ∑ c ∈ t, xx s (R.aa s c) ≤ ∏ c ∈ t, (1 + xx s (R.aa s c)) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have h0 := xx_nn_tree hs (R.aa s a)
      have h2 : 0 ≤ ∑ c ∈ t, xx s (R.aa s c) := sum_nonneg fun c _ => xx_nn_tree hs _
      nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + xx s (R.aa s a) by positivity),
        mul_nonneg h0 h2]
  have hS : 0 ≤ ∑ c ∈ R.ch R.r, xx s (R.aa s c) := sum_nonneg fun c _ => xx_nn_tree hs _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx _) hg.le)
  rw [R.hh_eq s R.r, hk]
  have h3 : s / ((R.ch R.r).card : ℝ) * ∑ c ∈ R.ch R.r, R.aa s c
      ≤ sg s + gg s * ∑ c ∈ R.ch R.r, xx s (R.aa s c) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hg.le hS)
    nlinarith
  have e3 : gg s = 1 + sg s := rfl
  nlinarith

/-- steps 4-8 at a vertex of type M, in terms of the tree -/
lemma local_bound (loc : ILoc) {n : ℕ} (R : Rooted n) {s : ℝ} (hs : 0 < s) {v : Fin n}
    (hv : v ∈ R.mset) (hvr : v ≠ R.r) :
    R.hh s v * (∏ i ∈ R.uch v, R.hh s i) * (1 + xx s (R.aa s v))
      ≤ (gg s ^ ((R.uch v).card - 1) * PP s
          * Real.exp (((R.mch v).card : ℝ) / ((R.mch v).card + 2) * sg s
              * qq (((R.mch v).card : ℝ) / ((R.mch v).card + 2)) (sg s)))
        * ∏ x ∈ R.gr v, (1 + xx s (R.aa s x)) := by
  classical
  set eu := (R.uch v).equivFin.symm with heu
  set em := (R.mch v).equivFin.symm with hem
  set q : Fin (R.uch v).card → ℕ := fun i => (R.ch (eu i).1).card with hq
  set ec : (i : Fin (R.uch v).card) → Fin (q i) ≃ {x // x ∈ R.ch (eu i).1} :=
    fun i => (R.ch (eu i).1).equivFin.symm with hec
  have su : ∀ f : Fin n → ℝ, ∑ i, f (eu i).1 = ∑ x ∈ R.uch v, f x := fun f => by
    rw [← sum_coe_sort (R.uch v) f]; exact Equiv.sum_comp eu (fun x => f x.1)
  have sm : ∀ f : Fin n → ℝ, ∑ i, f (em i).1 = ∑ x ∈ R.mch v, f x := fun f => by
    rw [← sum_coe_sort (R.mch v) f]; exact Equiv.sum_comp em (fun x => f x.1)
  have pu : ∀ f : Fin n → ℝ, ∏ i, f (eu i).1 = ∏ x ∈ R.uch v, f x := fun f => by
    rw [← prod_coe_sort (R.uch v) f]; exact Equiv.prod_comp eu (fun x => f x.1)
  have pm : ∀ f : Fin n → ℝ, ∏ i, f (em i).1 = ∏ x ∈ R.mch v, f x := fun f => by
    rw [← prod_coe_sort (R.mch v) f]; exact Equiv.prod_comp em (fun x => f x.1)
  have sc : ∀ i (f : Fin n → ℝ), ∑ k, f (ec i k).1 = ∑ x ∈ R.ch (eu i).1, f x := fun i f => by
    rw [← sum_coe_sort (R.ch (eu i).1) f]; exact Equiv.sum_comp (ec i) (fun x => f x.1)
  have pc : ∀ i (f : Fin n → ℝ), ∏ k, f (ec i k).1 = ∏ x ∈ R.ch (eu i).1, f x := fun i f => by
    rw [← prod_coe_sort (R.ch (eu i).1) f]; exact Equiv.prod_comp (ec i) (fun x => f x.1)
  have apos : ∀ x, x ≠ R.r → 0 < R.aa s x := fun x hx => by
    have h1 : 0 < R.deg x := by simp only [Rooted.deg, if_neg hx]; omega
    have h2 : (0 : ℝ) < R.deg x := by exact_mod_cast h1
    have h3 := R.hh_pos hs x
    unfold Rooted.aa
    positivity
  have udeg : ∀ i, (R.deg (eu i).1 : ℝ) = (q i : ℝ) + 1 := fun i => by
    have h := (R.mem_ch.1 (R.mem_uch.1 (eu i).2).1).1
    simp only [Rooted.deg, if_neg h, hq]
    push_cast; ring
  have vdeg : (R.deg v : ℝ) = ((R.mch v).card : ℝ) + (R.uch v).card + 1 := by
    have h : (R.uch v).card + (R.mch v).card = (R.ch v).card := by
      unfold Rooted.uch Rooted.mch
      exact card_filter_add_card_filter_not _
    simp only [Rooted.deg, if_neg hvr, ← h]
    push_cast; ring
  have chsum : ∑ x ∈ R.ch v, R.aa s x = (∑ x ∈ R.mch v, R.aa s x) + ∑ x ∈ R.uch v, R.aa s x := by
    unfold Rooted.uch Rooted.mch
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have key := loc s hs (R.uch v).card (R.mch v).card (R.uch_pos hv) q
    (fun j => R.aa s (em j).1) (fun i k => R.aa s (ec i k).1)
    (fun j => apos _ (R.mem_ch.1 (R.mem_mch.1 (em j).2).1).1)
    (fun i k => apos _ (R.mem_ch.1 (ec i k).2).1)
    (fun i => R.hh s (eu i).1) (R.hh s v) (R.aa s v)
    (fun i => by
      show R.hh s (eu i).1 = 1 + s / ((q i : ℝ) + 1) * ∑ k, R.aa s (ec i k).1
      rw [sc i (R.aa s), R.hh_eq s (eu i).1, udeg i])
    (by
      have e : ∀ i, 1 / (((q i : ℝ) + 1) * R.hh s (eu i).1) = R.aa s (eu i).1 := fun i => by
        rw [← udeg i]; rfl
      simp only [e]
      rw [sm (R.aa s), su (R.aa s), R.hh_eq s v, vdeg, chsum])
    (by rw [← vdeg]; rfl)
  rw [pu (R.hh s), pm (fun x => 1 + xx s (R.aa s x))] at key
  have e2 : ∏ i, ∏ k, (1 + xx s (R.aa s (ec i k).1))
      = ∏ i ∈ R.uch v, ∏ x ∈ R.ch i, (1 + xx s (R.aa s x)) := by
    rw [← pu (fun i => ∏ x ∈ R.ch i, (1 + xx s (R.aa s x)))]
    exact prod_congr rfl fun i _ => pc i (fun x => 1 + xx s (R.aa s x))
  rw [e2, mul_assoc _ (∏ j ∈ R.mch v, _)] at key
  rw [R.prod_gr]
  exact key

theorem comb_of (loc : ILoc) : IComb := by
  intro n hn ho G hG
  classical
  obtain ⟨R, hR, hr⟩ := exists_U ho (by omega) G hG
  refine ⟨R, hR, R.mset.card, ∑ v ∈ R.mset, ((R.uch v).card - 1),
    fun j => ((R.mch (R.mset.equivFin.symm j).1).card : ℝ) / ((R.mch (R.mset.equivFin.symm j).1).card + 2), ?_, ?_⟩
  · -- counting
    have h1 := R.univ_split hr (β := ℕ) (fun _ => 2)
    rw [prod_const, card_univ, Fintype.card_fin] at h1
    have h2 : ∀ v ∈ R.mset, (2 : ℕ) * ∏ _i ∈ R.uch v, 2 = 2 ^ (((R.uch v).card - 1) + 2) := by
      intro v hv
      have := R.uch_pos hv
      rw [prod_const, ← pow_succ']
      congr 1
      omega
    rw [prod_congr rfl h2, prod_pow_eq_pow_sum, ← pow_succ'] at h1
    have h3 := Nat.pow_right_injective le_rfl h1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h3
    omega
  intro s hs
  have hg : 0 < gg s := by unfold gg sg; positivity
  have hP : 0 < PP s := by unfold PP; positivity
  set F : Fin n → ℝ := fun x => 1 + xx s (R.aa s x) with hF
  have F0 : ∀ x, 0 < F x := fun x => by
    have := xx_nn_tree hs (R.aa s x)
    simp only [hF]; positivity
  set ν : Fin n → ℝ := fun v => ((R.mch v).card : ℝ) / ((R.mch v).card + 2) with hν
  have hne : (R.ch R.r).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 := R.univ_split hr (β := ℕ) (fun _ => 2)
    have h3 : ∀ y ∈ R.mset, False := by
      intro y
      induction hm : R.dep y using Nat.strong_induction_on generalizing y with
      | _ k ih =>
        intro hy
        have hyr : y ≠ R.r := fun e => R.r_notMem hr (e ▸ hy)
        have hyp := R.hlt y hyr
        have hpr : R.par y ≠ R.r := fun e => by
          have : y ∈ R.ch R.r := R.mem_ch.2 ⟨hyr, e⟩
          simp [h] at this
        by_cases hu : R.isU (R.par y)
        · have := R.hlt _ hpr
          exact ih _ (by omega) _ rfl (R.par_mset hpr hu)
        · exact ih _ (by omega) _ rfl (R.mem_mset.2 hu)
    have e : R.mset = ∅ := eq_empty_of_forall_notMem h3
    rw [e, prod_empty, mul_one, prod_const, card_univ, Fintype.card_fin] at h1
    have := Nat.pow_right_injective le_rfl (h1.trans (pow_one 2).symm)
    omega
  have hloc : ∀ v ∈ R.mset, (R.hh s v * ∏ i ∈ R.uch v, R.hh s i) * F v
      ≤ (gg s ^ ((R.uch v).card - 1) * PP s * Real.exp (ν v * sg s * qq (ν v) (sg s))) * ∏ x ∈ R.gr v, F x :=
    fun v hv => local_bound loc R hs hv (fun e => R.r_notMem hr (e ▸ hv))
  have hprod := prod_le_prod (s := R.mset) (fun v _ => by
    have h1 := R.hh_pos hs v
    have h2 : 0 < ∏ i ∈ R.uch v, R.hh s i := prod_pos fun i _ => R.hh_pos hs i
    exact (mul_pos (mul_pos h1 h2) (F0 v)).le) hloc
  rw [prod_mul_distrib, prod_mul_distrib (f := fun v => gg s ^ ((R.uch v).card - 1) * PP s * _),
    R.mset_split hr F] at hprod
  set H := ∏ v ∈ R.mset, (R.hh s v * ∏ i ∈ R.uch v, R.hh s i) with hH
  set T := ∏ v ∈ R.mset, ∏ x ∈ R.gr v, F x with hT
  have T0 : 0 < T := prod_pos fun v _ => prod_pos fun x _ => F0 x
  have H0 : 0 ≤ H := prod_nonneg fun v _ =>
    (mul_pos (R.hh_pos hs v) (prod_pos fun i _ => R.hh_pos hs i)).le
  rw [← mul_assoc] at hprod
  have hcancel := le_of_mul_le_mul_right hprod T0
  have eC : ∏ v ∈ R.mset, (gg s ^ ((R.uch v).card - 1) * PP s * Real.exp (ν v * sg s * qq (ν v) (sg s)))
      = gg s ^ (∑ v ∈ R.mset, ((R.uch v).card - 1)) * PP s ^ R.mset.card
        * Real.exp (∑ v ∈ R.mset, ν v * sg s * qq (ν v) (sg s)) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, Real.exp_sum]
  have eS : ∑ j, ν (R.mset.equivFin.symm j).1 * sg s * qq (ν (R.mset.equivFin.symm j).1) (sg s)
      = ∑ v ∈ R.mset, ν v * sg s * qq (ν v) (sg s) := by
    rw [← sum_coe_sort R.mset (fun v => ν v * sg s * qq (ν v) (sg s))]
    exact Equiv.sum_comp R.mset.equivFin.symm (fun x => ν x.1 * sg s * qq (ν x.1) (sg s))
  rw [eC] at hcancel
  change _ ≤ _ * Real.exp (∑ j, ν (R.mset.equivFin.symm j).1 * sg s * qq (ν (R.mset.equivFin.symm j).1) (sg s))
  rw [eS, R.univ_split hr (R.hh s), pow_succ']
  refine (mul_le_mul_of_nonneg_right (root_bound R hs hne) H0).trans ?_
  have := mul_le_mul_of_nonneg_left hcancel hg.le
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · simp only [hF]; ring
  · ring

end Ran

end

section

/-! Package L1: the interfaces imply H1 (no improper integrals). -/

namespace Ran
open Filter Topology Finset Matrix

noncomputable def lh (a X : ℝ) : ℝ := X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X

lemma lh_zero (a : ℝ) : lh a 0 = 0 := by simp [lh]

lemma lh_deriv (a : ℝ) {X : ℝ} (hX : 0 < X) : HasDerivAt (lh a) (Real.log (X ^ 2 + a ^ 2)) X := by
  have hp : 0 < X ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun X : ℝ => X ^ 2 + a ^ 2) (2 * X) X := by simpa using (hasDerivAt_pow 2 X).add_const (a ^ 2)
  have h2 := (hasDerivAt_id X).mul (h1.log hp.ne')
  have h3 := (((hasDerivAt_id X).div_const |a|).arctan).const_mul (2 * |a|)
  have h4 := (h2.add h3).sub ((hasDerivAt_id X).const_mul 2)
  refine h4.congr_deriv ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp; field_simp; ring
  · have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
    have e : (1 : ℝ) + (X / |a|) ^ 2 = (X ^ 2 + a ^ 2) / a ^ 2 := by
      rw [div_pow, sq_abs]; field_simp; ring
    simp only [id, e]
    field_simp
    ring

lemma lh_cont (a : ℝ) : ContinuousOn (lh a) (Set.Ici 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : lh 0 = fun X => 2 * (X * Real.log X) - 2 * X := by
      funext X; simp [lh, Real.log_pow]; ring
    rw [this]
    exact ((Real.continuous_mul_log.const_mul 2).sub (continuous_const.mul continuous_id)).continuousOn
  · have hp : ∀ X : ℝ, X ^ 2 + a ^ 2 ≠ 0 := fun X => by positivity
    unfold lh
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Continuous.log (by fun_prop) hp)).add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _)))).sub (by fun_prop)

noncomputable def lk (a X : ℝ) : ℝ := X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|)

lemma lh_eq (a : ℝ) {X : ℝ} (hX : 0 < X) : lh a X = lk a X + (X * Real.log (X ^ 2) - 2 * X) := by
  have : X ^ 2 + a ^ 2 = X ^ 2 * (1 + a ^ 2 / X ^ 2) := by field_simp
  rw [lh, lk, this, Real.log_mul (by positivity) (by positivity)]; ring

lemma lk_lim (a : ℝ) : Tendsto (lk a) atTop (𝓝 (Real.pi * |a|)) := by
  have h1 : Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun X : ℝ => a ^ 2 / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      exact mul_nonneg hX.le (Real.log_nonneg (by have : 0 ≤ a ^ 2 / X ^ 2 := by positivity
                                                  linarith))
    · filter_upwards [eventually_gt_atTop 0] with X hX
      have : Real.log (1 + a ^ 2 / X ^ 2) ≤ a ^ 2 / X ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / X ^ 2 by positivity); linarith
      calc X * Real.log (1 + a ^ 2 / X ^ 2) ≤ X * (a ^ 2 / X ^ 2) := mul_le_mul_of_nonneg_left this hX.le
        _ = a ^ 2 / X := by field_simp
  have h2 : Tendsto (fun X : ℝ => 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h : Tendsto (fun X : ℝ => Real.arctan (X / |a|)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (abs_pos.2 ha))
      have := h.const_mul (2 * |a|)
      rwa [show 2 * |a| * (Real.pi / 2) = Real.pi * |a| by ring] at this
  have := h1.add h2
  rw [zero_add] at this
  exact this

/-- `det (x + i A)` has square modulus `prod (x^2 + eig^2)` -/
lemma det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    Complex.normSq (Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)))
      = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hc : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)
      = (-Complex.I) • (Matrix.scalar (Fin n) (Complex.I * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * Complex.I_mul_I
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hc, Polynomial.eval_prod, map_mul, map_pow, map_prod]
  simp only [Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]; ring

/-- antiderivative of the term of step 8 -/
noncomputable def QQ (ν X : ℝ) : ℝ :=
  -(ν * (X * (2 * X ^ 2 + 1)⁻¹) * (27 / 25 + ν ^ 2 * (91 / 50)
    * (((2 * X ^ 2 + 1)⁻¹) ^ 2 / 5 + 6 * ((2 * X ^ 2 + 1)⁻¹) ^ 3 / 35)))

lemma sg_inv {X : ℝ} (hX : 0 < X) : sg (1 / X ^ 2) = (2 * X ^ 2 + 1)⁻¹ := by
  have h1 : (0 : ℝ) < 2 * X ^ 2 + 1 := by positivity
  unfold sg
  field_simp

lemma QQ_deriv (ν : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (QQ ν) (ν * sg (1 / X ^ 2) * qq ν (sg (1 / X ^ 2))) X := by
  have h0 : (0 : ℝ) < 2 * X ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun X : ℝ => 2 * X ^ 2 + 1) (4 * X) X := by
    refine (((hasDerivAt_pow 2 X).const_mul 2).add_const 1).congr_deriv ?_
    push_cast; ring
  have hu : HasDerivAt (fun X : ℝ => (2 * X ^ 2 + 1)⁻¹) (-(4 * X) / (2 * X ^ 2 + 1) ^ 2) X := h1.inv h0.ne'
  have h2 := ((hasDerivAt_id X).mul hu).const_mul ν
  have h3 := ((((hu.pow 2).div_const 5).add (((hu.pow 3).const_mul 6).div_const 35)).const_mul (ν ^ 2 * (91 / 50))).const_add (27 / 25)
  have h4 := (h2.mul h3).neg
  refine h4.congr_deriv ?_
  rw [sg_inv hX]
  unfold qq
  simp only [id, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

lemma QQ_cont (ν : ℝ) : Continuous (QQ ν) := by
  have h : Continuous fun X : ℝ => (2 * X ^ 2 + 1)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (fun X => by positivity)
  unfold QQ
  fun_prop

lemma QQ_lim (ν : ℝ) : Tendsto (QQ ν) atTop (𝓝 0) := by
  have hu : Tendsto (fun X : ℝ => (2 * X ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos
  have hx : Tendsto (fun X : ℝ => X * (2 * X ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_atTop_zero (𝕜 := ℝ)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      positivity
    · filter_upwards [eventually_gt_atTop 0] with X hX
      have h0 : (0 : ℝ) < 2 * X ^ 2 + 1 := by positivity
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h0 hX]
      nlinarith
  have := ((hx.const_mul ν).mul ((((hu.pow 2).div_const 5).add (((hu.pow 3).const_mul 6).div_const 35)).const_mul (ν ^ 2 * (91 / 50)) |>.const_add (27 / 25))).neg
  simp only [mul_zero, zero_mul, neg_zero] at this
  exact this

/-- the comparison: a bound of the product of `x^2 + eig^2` gives a bound of the energy -/
lemma energy_bound {n m K : ℕ} (hn : 2 * m + K + 1 = n) (lam : Fin n → ℝ) (ν : Fin m → ℝ)
    (h : ∀ X : ℝ, 0 < X → ∏ i, (X ^ 2 + lam i ^ 2)
      ≤ (X ^ n * (gg (1 / X ^ 2) ^ (K + 1) * PP (1 / X ^ 2) ^ m
          * Real.exp (∑ j, ν j * sg (1 / X ^ 2) * qq (ν j) (sg (1 / X ^ 2))))) ^ 2) :
    ∑ i, |lam i| ≤ 2 * (K + 1) * (1 - Real.sqrt 2 / 2) + 2 * m * (Real.sqrt 2 / 2) := by
  set c : ℝ := Real.sqrt 2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set F : ℝ → ℝ := fun X => (n : ℝ) * lh 0 X + 2 * ((K : ℝ) + 1) * (lh 1 X - lh c X)
    + 2 * (m : ℝ) * (lh c X - lh 0 X) + 2 * ∑ j, QQ (ν j) X - ∑ i, lh (lam i) X with hF
  set F' : ℝ → ℝ := fun X => (n : ℝ) * Real.log (X ^ 2 + (0 : ℝ) ^ 2)
    + 2 * ((K : ℝ) + 1) * (Real.log (X ^ 2 + 1 ^ 2) - Real.log (X ^ 2 + c ^ 2))
    + 2 * (m : ℝ) * (Real.log (X ^ 2 + c ^ 2) - Real.log (X ^ 2 + (0 : ℝ) ^ 2))
    + 2 * ∑ j, ν j * sg (1 / X ^ 2) * qq (ν j) (sg (1 / X ^ 2)) - ∑ i, Real.log (X ^ 2 + lam i ^ 2) with hF'
  have fd : ∀ X, 0 < X → HasDerivAt F (F' X) X := fun X hX =>
    (((((lh_deriv 0 hX).const_mul _).add (((lh_deriv 1 hX).sub (lh_deriv c hX)).const_mul _)).add
      (((lh_deriv c hX).sub (lh_deriv 0 hX)).const_mul _)).add
      ((HasDerivAt.fun_sum fun j _ => QQ_deriv (ν j) hX).const_mul 2)).sub
      (HasDerivAt.fun_sum fun i _ => lh_deriv (lam i) hX)
  have fpos : ∀ X, 0 < X → 0 ≤ F' X := by
    intro X hX
    have hXc : 0 < X ^ 2 + c ^ 2 := by positivity
    have hg : gg (1 / X ^ 2) = (X ^ 2 + 1 ^ 2) / (X ^ 2 + c ^ 2) := by
      have h1 : (0 : ℝ) < 2 * X ^ 2 + 1 := by positivity
      rw [gg, sg_inv hX, hc2]; field_simp; ring
    have hP : PP (1 / X ^ 2) = (X ^ 2 + c ^ 2) / X ^ 2 := by
      rw [PP, hc2]; field_simp
    have hg0 : 0 < gg (1 / X ^ 2) := by rw [hg]; positivity
    have hP0 : 0 < PP (1 / X ^ 2) := by rw [hP]; positivity
    have lg : Real.log (gg (1 / X ^ 2)) = Real.log (X ^ 2 + 1 ^ 2) - Real.log (X ^ 2 + c ^ 2) := by
      rw [hg, Real.log_div (by positivity) hXc.ne']
    have lP : Real.log (PP (1 / X ^ 2)) = Real.log (X ^ 2 + c ^ 2) - Real.log (X ^ 2) := by
      rw [hP, Real.log_div hXc.ne' (by positivity)]
    have l0 : Real.log (X ^ 2) = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    have hl := Real.log_le_log (prod_pos fun i _ => by positivity) (h X hX)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow, lg, lP] at hl
    push_cast at hl
    have e0 : X ^ 2 + (0 : ℝ) ^ 2 = X ^ 2 := by ring
    simp only [hF', e0]
    rw [l0] at hl ⊢
    linarith
  have fc : ContinuousOn F (Set.Ici 0) := by
    refine ((((continuousOn_const.mul (lh_cont 0)).add (continuousOn_const.mul ((lh_cont 1).sub (lh_cont c)))).add
      (continuousOn_const.mul ((lh_cont c).sub (lh_cont 0)))).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (QQ_cont (ν j)).continuousOn))).sub
      (continuousOn_finsetSum _ fun i _ => lh_cont (lam i))
  have f0 : F 0 = 0 := by simp [hF, lh_zero, QQ]
  have flim : Tendsto F atTop (𝓝 ((n : ℝ) * (Real.pi * |0|) + 2 * ((K : ℝ) + 1) * (Real.pi * |1| - Real.pi * |c|)
      + 2 * (m : ℝ) * (Real.pi * |c| - Real.pi * |0|) + 2 * ∑ _j : Fin m, (0 : ℝ) - ∑ i, Real.pi * |lam i|)) := by
    have := (((((lk_lim 0).const_mul (n : ℝ)).add (((lk_lim 1).sub (lk_lim c)).const_mul (2 * ((K : ℝ) + 1)))).add
      (((lk_lim c).sub (lk_lim 0)).const_mul (2 * (m : ℝ)))).add
      ((tendsto_finsetSum (univ : Finset (Fin m)) fun j _ => QQ_lim (ν j)).const_mul 2)).sub
      (tendsto_finsetSum (univ : Finset (Fin n)) fun i _ => lk_lim (lam i))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [hF, lh_eq _ hX, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) fc ?_ ?_
    · rw [interior_Ici]; exact fun X hX => (fd X hX).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro X hX
      rw [(fd X hX).deriv]; exact fpos X hX
  have := ge_of_tendsto flim (b := 0) (by
    filter_upwards [eventually_ge_atTop 0] with X hX
    rw [← f0]; exact mono Set.self_mem_Ici hX hX)
  rw [abs_zero, abs_one, abs_of_nonneg hc0, ← mul_sum] at this
  simp only [sum_const_zero, mul_zero, add_zero, sub_zero, zero_add, mul_one] at this
  have h2 : 0 ≤ Real.pi * (2 * ((K : ℝ) + 1) * (1 - c) + 2 * (m : ℝ) * c - ∑ i, |lam i|) := by
    linear_combination this
  have := nonneg_of_mul_nonneg_right h2 Real.pi_pos
  linarith

open OMA.R_randic_energy_trees_sun_R1 in
theorem h1_of (elim : IElim) (comb : IComb) : OMA.R_randic_energy_trees_sun_R1.H1 := by
  classical
  intro n hn ho T hT _
  obtain ⟨R, hR, m, K, ν, hmK, hb⟩ := comb n hn ho T hT
  set p := (n - 1) / 2 with hp
  have hnp : n = 2 * p + 1 := by
    obtain ⟨t, ht⟩ := ho
    omega
  have p1 : 1 ≤ p := by omega
  have hM : (rm T).IsHermitian := rm_herm T
  have hE : OMA.S_randic_energy_trees_sun.randicEnergy T = ((rm T).charpoly.roots.map fun x => |x|).sum := by
    unfold OMA.S_randic_energy_trees_sun.randicEnergy rm
    congr!
  have hS : OMA.S_randic_energy_trees_sun.randicEnergy (OMA.S_randic_energy_trees_sun.sun n p)
      = ((rm (OMA.S_randic_energy_trees_sun.sun n p)).charpoly.roots.map fun x => |x|).sum := by
    unfold OMA.S_randic_energy_trees_sun.randicEnergy rm
    congr!
  have low := sun_bound n hn ho
  rw [← hp] at low
  have low' : 2 + Real.sqrt 2 * (((p - 1 : ℕ)) : ℝ)
      ≤ ((rm (OMA.S_randic_energy_trees_sun.sun n p)).charpoly.roots.map fun x => |x|).sum := by
    unfold rm
    convert low using 8
  have cast : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub p1, Nat.cast_one]
  rw [cast, ← hS] at low'
  have up := energy_bound hmK hM.eigenvalues ν (fun X hX => by
    rw [← det_eig _ hM X, elim n T R hR X hX]
    have hs : (0 : ℝ) < 1 / X ^ 2 := by positivity
    have h0 : 0 ≤ ∏ v, R.hh (1 / X ^ 2) v := prod_nonneg fun v _ => (R.hh_pos hs v).le
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hX.le _) h0)
      (mul_le_mul_of_nonneg_left (hb _ hs) (pow_nonneg hX.le _)) 2)
  rw [← energy_eq hM, ← hE] at up
  refine up.trans (le_trans ?_ low')
  have h2 : (2 : ℝ) * m + K = 2 * p := by
    have : 2 * m + K = 2 * p := by omega
    exact_mod_cast this
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have h3 : (m : ℝ) = (p : ℝ) - K / 2 := by linarith
  rw [h3]
  nlinarith [mul_nonneg hK (sub_nonneg.2 s43)]

end Ran

end

theorem OMA.solution : OMA.R_randic_energy_trees_sun_R1.H1 :=
  Ran.h1_of Ran.elim_holds (Ran.comb_of Ran.loc)
