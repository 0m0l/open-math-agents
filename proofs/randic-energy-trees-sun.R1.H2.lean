import OMAReductions.R_randic_energy_trees_sun_R1
import Mathlib

/-!
Step H2 of the reduction: for even n every tree has Randic energy at most that of the balanced double sun.
The rank hypothesis of H2 is not used.

Let R be the Randic matrix, n = 2N, s = 1/X^2.
1. Elimination from the leaves of a rooted tree: |det (X + i R)| = X^n * prod h_v, with h_v = 1 + (s/d_v) * sum of 1/(d_c h_c) over the children c.
2. Without a perfect matching some rooting has a root none of whose children has that property, and the bound of the odd case applies.
3. With a perfect matching, prod h_v is bounded from any matching edge: an explicit factor for that edge times a factor for each other edge,
   bounded through four polynomial certificates.
4. The bounds are integrated through antiderivatives in X (Coulson), without improper integrals.
5. A matching edge can be chosen so that the bound is at most the energy of the double sun; the path on 8 vertices is treated on its own.
-/

section

namespace Ran
open Finset Matrix

noncomputable def sg (s : ℝ) : ℝ := s / (2 + s)
noncomputable def gg (s : ℝ) : ℝ := 1 + sg s
noncomputable def PP (s : ℝ) : ℝ := 1 + s / 2
noncomputable def xx (s a : ℝ) : ℝ := s * max (a - 1 / (2 + s)) 0 / gg s
noncomputable def qq (ν σ : ℝ) : ℝ := 27 / 25 - 54 / 25 * σ + ν ^ 2 * (91 / 50 * σ ^ 2 - 312 / 125 * σ ^ 4)

noncomputable def rm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0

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

def isU (v : Fin n) : Prop := ∀ c : {c // c ∈ R.ch v}, ¬ isU c.1
termination_by R.top - R.dep v
decreasing_by exact R.meas c.2

lemma isU_iff (v : Fin n) : R.isU v ↔ ∀ c ∈ R.ch v, ¬ R.isU c := by
  rw [isU]
  exact ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.1 c.2⟩

end Rooted

def IElim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R : Rooted n), R.Of G → ∀ X : ℝ, 0 < X →
    Complex.normSq (Matrix.det ((X : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (rm G).map (algebraMap ℝ ℂ)))
      = (X ^ n * ∏ v, R.hh (1 / X ^ 2) v) ^ 2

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

lemma max_eq_xx {s : ℝ} (hs : 0 < s) (c : ℝ) :
    s * max c (1 / (2 + s)) = sg s + gg s * xx s c := by
  have hg := (gg_pos hs).ne'
  have h : max c (1 / (2 + s)) = 1 / (2 + s) + max (c - 1 / (2 + s)) 0 := by
    rw [← max_add_add_left, add_zero]; congr 1; ring
  rw [h]; unfold xx
  have e : sg s = s * (1 / (2 + s)) := by unfold sg; ring
  rw [e]; field_simp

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

end Ran

end

section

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

  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p c => if c ∈ R.ch p then β c / D c else 0 with hE
  set M : Matrix (Fin n) (Fin n) ℂ := 1 + t • (rm G).map (algebraMap ℝ ℂ) with hM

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

lemma xx_nn_tree {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 ≤ xx s a := by
  have : 0 < gg s := by unfold gg sg; positivity
  unfold xx
  positivity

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

end Ran

end

section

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

end Ran

end

section

namespace Ev
open Ran Finset

noncomputable def KK (s : ℝ) : ℝ := 2 + sg s
noncomputable def xe (s a : ℝ) : ℝ := s * max (a - 1 / (2 + s)) 0 / KK s
noncomputable def yy (s : ℝ) (q : ℕ) : ℝ := 1 + (q:ℝ) / ((q:ℝ) + 1) * sg s
noncomputable def u1 (s : ℝ) (m q : ℕ) : ℝ :=
  ((m:ℝ) * (1 - sg s ^ 2) * yy s q + 2 * (1 + sg s) - 2 * sg s * yy s q) / ((m:ℝ) + 2)
noncomputable def u2 (s : ℝ) (m q : ℕ) : ℝ :=
  (2 * u1 s m q + 2 * sg s * yy s q / ((m:ℝ) + 2)) / (2 + sg s)
noncomputable def Rr (s : ℝ) (i j : ℕ) : ℝ :=
  (1 + s) * (1 + (1 - (1/((i:ℝ)+1) + 1/((j:ℝ)+1))/2 + 1/((i:ℝ)+1) * (1/((j:ℝ)+1))) * s
    + 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) / 4 * s^2) / PP s ^ 2

noncomputable def bk (k : ℕ) (t : ℝ) : ℝ := -(2 * (k:ℝ) + 1) * t ^ k + (2 * (k:ℝ) + 2) * t ^ (k+1)

noncomputable def beta (m q : ℕ) : ℝ :=
  if m = 0 then (if q = 0 then 0 else if q = 1 then 94/1000 else 128/1000)
  else if m = 1 then 128/1000 else 88/1000

noncomputable def coefC2 (ν : ℝ) : Fin 6 → ℝ :=
  ![-1/10 - ν, 9/50 - 11/25 * ν - 1/100 * ν^2, 7/100 + 11/100 * ν^2,
    209/100 - 289/50 * ν + 19/10 * ν^2, 71/25 * ν^2, -271/100 + 851/100 * ν - 787/100 * ν^2]

noncomputable def coef (m q : ℕ) : Fin 6 → ℝ :=
  if m = 0 then
    (if q = 0 then 0 else if q = 1 then ![-12/125, 11/1000, 0, 0, 0, 0] else ![-13/100, 3/250, 0, 0, 0, 0])
  else if m = 1 then ![-9/50 - 17/50 * ((q:ℝ) / ((q:ℝ) + 1)), 0, 0, 0, 0, 0]
  else coefC2 ((m:ℝ) / ((m:ℝ) + 2))

noncomputable def GG (m q : ℕ) (X : ℝ) : ℝ :=
  (∑ k : Fin 6, coef m q k * (X * (1 / (1 + 2 * X^2)) ^ ((k:ℕ) + 1)))
    - beta m q * Real.arctan (Real.sqrt 2 * X) / Real.sqrt 2

end Ev

end

section

namespace Ev
open Ran Finset

noncomputable def ee (i j : ℕ) : ℝ :=
  1 - (1/((i:ℝ)+1) + 1/((j:ℝ)+1))/2 + 1/((i:ℝ)+1) * (1/((j:ℝ)+1))

noncomputable def HH (i j : ℕ) : ℝ := Real.sqrt (ee i j + Real.sqrt (1/((i:ℝ)+1) * (1/((j:ℝ)+1))))

noncomputable def PhiDS (N i j : ℕ) (s : ℝ) : ℝ := Rr s i j * PP s ^ (N - 1)

noncomputable def baseE (N i j : ℕ) : ℝ := 2 + (2 * (N:ℝ) - 6) * (Real.sqrt 2 / 2) + 2 * HH i j

def INode : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ (m q : ℕ) (b : Fin m → ℝ) (c : Fin q → ℝ),
    (∀ j, 0 < b j) → (∀ j, 0 < c j) → ∀ (h hv a : ℝ),
    h = 1 + s / ((q:ℝ) + 1) * ∑ j, c j →
    hv = 1 + s / ((m:ℝ) + 2) * (∑ j, b j + 1 / (((q:ℝ) + 1) * h)) →
    a = 1 / (((m:ℝ) + 2) * hv) →
    hv * h * (1 + xe s a) ≤ PP s * max (u1 s m q) (u2 s m q)
      * (∏ j, (1 + xe s (b j))) * ∏ j, (1 + xe s (c j))

def IRoot : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ (i j : ℕ) (b : Fin i → ℝ) (c : Fin j → ℝ),
    (∀ k, 0 < b k) → (∀ k, 0 < c k) → ∀ (hb ha : ℝ),
    hb = 1 + s / ((j:ℝ) + 1) * ∑ k, c k →
    ha = 1 + s / ((i:ℝ) + 1) * (∑ k, b k + 1 / (((j:ℝ) + 1) * hb)) →
    ha * hb ≤ Rr s i j * (∏ k, (1 + xe s (b k))) * ∏ k, (1 + xe s (c k))

def ICert : Prop :=
  ∀ (m q : ℕ), ∃ G g : ℝ → ℝ, G 0 = 0 ∧ ContinuousOn G (Set.Ici 0) ∧
    (∀ X : ℝ, 0 < X → HasDerivAt G (g X) X) ∧
    Filter.Tendsto G Filter.atTop (nhds (-(beta m q) * Real.pi / (2 * Real.sqrt 2))) ∧
    (∀ X : ℝ, 0 < X → max (u1 (1 / X^2) m q) (u2 (1 / X^2) m q) ≤ Real.exp (g X))

noncomputable def W (i j : ℕ) : ℝ :=
  if i + j ≤ 1 then 0
  else if i = 1 ∧ j = 1 then 332/10000
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 452/10000
  else 311/10000

def IE1 : Prop :=
  ∀ i j : ℕ, HH i j ≤ HH ((i+j+1)/2) ((i+j)/2) ∧ 1 ≤ HH ((i+j+1)/2) ((i+j)/2)

def IFin : Prop :=
  ∀ (α : Type) [DecidableEq α] (s : Finset α) (i j : α → ℕ), 2 ≤ s.card →
    (∀ v ∈ s, 1 ≤ i v + j v) → (∑ v ∈ s, (i v + j v)) + 2 = 2 * s.card →
    (∃ r ∈ s, HH (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ HH (s.card / 2) ((s.card - 1) / 2))
    ∨ (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ i a = 1 ∧ j a = 1 ∧ i b = 1 ∧ j b = 1 ∧
        ∀ v ∈ s, v ≠ a → v ≠ b → i v + j v = 1)

def IP8 : Prop :=
  ∀ (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj], T.IsTree → (∀ v, T.degree v ≤ 2) →
    ∃ R : Rooted 8, R.Of T ∧ ∀ s : ℝ, 0 < s → ∏ v, R.hh s v ≤ PhiDS 4 2 1 s

def IDS : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∃ R : Rooted (2*N), R.Of (OMA.S_randic_energy_trees_sun.doubleSun (2*N) (N/2) ((N-1)/2)) ∧
      ∀ s : ℝ, 0 < s → ∏ v, R.hh s v = PhiDS N (N/2) ((N-1)/2) s

end Ev

end

section

namespace Ev
open Ran Ran.Loc Finset

lemma KK_pos {s : ℝ} (hs : 0 < s) : 0 < KK s := by
  unfold KK; have := sg_pos hs; linarith

lemma xe_nonneg {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 ≤ xe s a := by
  unfold xe
  have := KK_pos hs
  have : 0 ≤ max (a - 1 / (2 + s)) 0 := le_max_right _ _
  positivity

lemma max_eq_xe {s : ℝ} (hs : 0 < s) (c : ℝ) :
    s * max c (1 / (2 + s)) = sg s + KK s * xe s c := by
  have hK := (KK_pos hs).ne'
  have h : max c (1 / (2 + s)) = 1 / (2 + s) + max (c - 1 / (2 + s)) 0 := by
    rw [← max_add_add_left, add_zero]; congr 1; ring
  rw [h]; unfold xe
  have e : sg s = s * (1 / (2 + s)) := by unfold sg; ring
  rw [e]; field_simp

lemma one_add_xe {s : ℝ} (hs : 0 < s) (a : ℝ) : 1 + xe s a = max 1 ((2 + s * a) / KK s) := by
  have hK := KK_pos hs
  have key : (2 + s * a) / KK s = 1 + s * (a - 1 / (2 + s)) / KK s := by
    have e : KK s = 2 + s * (1 / (2 + s)) := by unfold KK sg; ring
    have e2 : 1 + s * (a - 1 / (2 + s)) / KK s = (KK s + s * (a - 1 / (2 + s))) / KK s := by
      rw [add_div, div_self hK.ne']
    rw [e2]
    congr 1
    rw [e]; ring
  rw [key]
  unfold xe
  rcases le_total (a - 1 / (2 + s)) 0 with h | h
  · rw [max_eq_right h, mul_zero, zero_div, add_zero, max_eq_left]
    have : s * (a - 1 / (2 + s)) / KK s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.le h) hK.le
    linarith
  · rw [max_eq_left h, max_eq_right]
    have : 0 ≤ s * (a - 1 / (2 + s)) / KK s := div_nonneg (mul_nonneg hs.le h) hK.le
    linarith

lemma xe_eq_zero (s : ℝ) : xe s (1 / (2 + s)) = 0 := by
  unfold xe; simp

lemma yy_bounds {s : ℝ} (hs : 0 < s) (q : ℕ) : 1 ≤ yy s q ∧ yy s q ≤ gg s := by
  have ht0 := sg_pos hs
  have h0 : 0 ≤ (q : ℝ) / ((q : ℝ) + 1) := by positivity
  have h1 : (q : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have := mul_nonneg h0 ht0.le
  have := mul_le_mul_of_nonneg_right h1 ht0.le
  unfold yy gg
  constructor <;> linarith

lemma raised {s : ℝ} (hs : 0 < s) (q : ℕ) (c : Fin q → ℝ) :
    1 + s / ((q:ℝ)+1) * ∑ j, max (c j) (1/(2+s))
      = yy s q + KK s / ((q:ℝ)+1) * ∑ j, xe s (c j) := by
  have e : s * ∑ j, max (c j) (1/(2+s)) = (q : ℝ) * sg s + KK s * ∑ j, xe s (c j) := by
    rw [mul_sum]
    simp only [max_eq_xe hs]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold yy
  rw [div_mul_eq_mul_div, e]
  ring

lemma raised_le {s : ℝ} (hs : 0 < s) (q : ℕ) (c : Fin q → ℝ) :
    yy s q + KK s / ((q:ℝ)+1) * ∑ j, xe s (c j) ≤ yy s q * ∏ j, (1 + xe s (c j)) := by
  have hS : 0 ≤ ∑ j, xe s (c j) := sum_nonneg fun j _ => xe_nonneg hs _
  have hX : 1 + ∑ j, xe s (c j) ≤ ∏ j, (1 + xe s (c j)) :=
    one_add_sum_le_prod _ _ fun j _ => xe_nonneg hs _
  have hy1 := (yy_bounds hs q).1
  have h1 := mul_le_mul_of_nonneg_left hX (le_trans zero_le_one hy1)
  refine le_trans ?_ h1
  have key : KK s / ((q:ℝ)+1) * ∑ j, xe s (c j) ≤ yy s q * ∑ j, xe s (c j) := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · have : ∑ j, xe s (c j) = 0 := by
        have : IsEmpty (Fin q) := by rw [h0]; infer_instance
        simp
      rw [this, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ hS
      have hq : (1:ℝ) ≤ q := by exact_mod_cast h0
      have ht := sg_pos hs
      rw [div_le_iff₀ (by positivity)]
      have e : yy s q * ((q:ℝ)+1) = (q:ℝ) + 1 + q * sg s := by
        unfold yy; field_simp
      rw [e]; unfold KK
      have := mul_le_mul_of_nonneg_right hq ht.le
      linarith
  linarith

set_option maxHeartbeats 1000000 in

theorem node (s : ℝ) (hs : 0 < s) (m q : ℕ) (b : Fin m → ℝ) (c : Fin q → ℝ)
    (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j) (h hv a : ℝ)
    (hh : h = 1 + s / ((q:ℝ)+1) * ∑ j, c j)
    (hhv : hv = 1 + s / ((m:ℝ)+2) * (∑ j, b j + 1 / (((q:ℝ)+1) * h)))
    (ha : a = 1 / (((m:ℝ)+2) * hv)) :
    hv * h * (1 + xe s a) ≤ PP s * max (u1 s m q) (u2 s m q)
      * (∏ j, (1 + xe s (b j))) * ∏ j, (1 + xe s (c j)) := by
  have ht0 := sg_pos hs
  have ht1 := sg_lt hs
  have hK := KK_pos hs
  have hd0 : (0:ℝ) < (m:ℝ)+2 := by positivity
  have hsd : 0 ≤ s / ((m:ℝ)+2) := div_nonneg hs.le hd0.le
  obtain ⟨hy1, hy2⟩ := yy_bounds hs q
  have hy0 : 0 < yy s q := lt_of_lt_of_le zero_lt_one hy1
  set h' : ℝ := 1 + s / ((q:ℝ)+1) * ∑ j, max (c j) (1/(2+s)) with hh'
  set X : ℝ := ∏ j, (1 + xe s (c j)) with hX
  set Xb : ℝ := ∏ j, (1 + xe s (b j)) with hXb
  have h_le : h ≤ h' := by
    rw [hh, hh']
    have : 0 ≤ s/((q:ℝ)+1) := by positivity
    have := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun j (_ : j ∈ univ) => le_max_left (c j) (1/(2+s))) this
    linarith
  have h_pos : 0 < h := by
    rw [hh]
    have : 0 ≤ ∑ j, c j := sum_nonneg fun j _ => (hc j).le
    positivity
  have h'pos : 0 < h' := lt_of_lt_of_le h_pos h_le
  have h'eq : h' = yy s q + KK s / ((q:ℝ)+1) * ∑ j, xe s (c j) := raised hs q c
  have h'low : yy s q ≤ h' := by
    rw [h'eq]
    have : 0 ≤ ∑ j, xe s (c j) := sum_nonneg fun j _ => xe_nonneg hs _
    have : 0 ≤ KK s / ((q:ℝ)+1) * ∑ j, xe s (c j) := by positivity
    linarith
  have h'up : h' ≤ yy s q * X := h'eq ▸ raised_le hs q c
  have hXb1 : 1 + ∑ j, xe s (b j) ≤ Xb := one_add_sum_le_prod _ _ fun j _ => xe_nonneg hs _
  have hSb : 0 ≤ ∑ j, xe s (b j) := sum_nonneg fun j _ => xe_nonneg hs _
  set B : ℝ := 1 + ((m:ℝ) * sg s + tt s (yy s q)) / ((m:ℝ)+2) with hB
  have hB1 : 1 ≤ B := by
    have := tt_nonneg hs hy1 hy2
    have : 0 ≤ ((m:ℝ) * sg s + tt s (yy s q)) / ((m:ℝ)+2) := by positivity
    linarith
  set hv' : ℝ := 1 + s / ((m:ℝ)+2) * (∑ j, max (b j) (1/(2+s)) + 1 / (((q:ℝ)+1) * h')) with hhv'
  have expand : ∀ (f β : ℝ), 0 < f →
      (1 + s / ((m:ℝ)+2) * (β + 1 / (((q:ℝ)+1) * f))) * f
        = f + s / ((m:ℝ)+2) * (β * f + 1 / ((q:ℝ)+1)) := by
    intro f β hf
    have := hf.ne'
    have : (q:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have hmono : hv * h ≤ hv' * h' := by
    rw [hhv, hhv', expand h _ h_pos, expand h' _ h'pos]
    refine add_le_add h_le (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hsd)
    refine mul_le_mul (sum_le_sum fun j _ => le_max_left _ _) h_le h_pos.le ?_
    exact sum_nonneg fun j _ => le_trans (hb j).le (le_max_left _ _)
  have hv0 : 0 < hv := by
    rw [hhv]
    have h1 : 0 ≤ ∑ j, b j := sum_nonneg fun j _ => (hb j).le
    have h2 : 0 ≤ 1 / (((q:ℝ)+1) * h) := by positivity
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hsd (add_nonneg h1 h2))
  have hv'0 : 0 < hv' := by
    have h1 : 0 ≤ ∑ j, max (b j) (1/(2+s)) :=
      sum_nonneg fun j _ => le_trans (hb j).le (le_max_left _ _)
    have h2 : 0 ≤ 1 / (((q:ℝ)+1) * h') := by positivity
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hsd (add_nonneg h1 h2))
  have hvup : hv' ≤ B * Xb := by
    have hbsum : s * ∑ j, max (b j) (1/(2+s)) = (m : ℝ) * sg s + KK s * ∑ j, xe s (b j) := by
      rw [mul_sum]
      simp only [max_eq_xe hs]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hisum : s * (1 / (((q:ℝ)+1) * h')) ≤ tt s (yy s q) := by
      have e : tt s (yy s q) = s * (1 / (((q:ℝ)+1) * yy s q)) := by
        have hq : (q:ℝ)+1 ≠ 0 := by positivity
        have h2 : (2:ℝ) + s ≠ 0 := by linarith
        have e0 : (1 + s) * (2 - yy s q) - yy s q = s / ((q:ℝ)+1) := by
          unfold yy sg; field_simp; ring
        unfold tt
        rw [div_sub_one hy0.ne', e0]; field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) hs.le
      exact mul_le_mul_of_nonneg_left h'low (by positivity)
    have hxb : KK s / ((m:ℝ)+2) * ∑ j, xe s (b j) ≤ B * ∑ j, xe s (b j) := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · have : ∑ j, xe s (b j) = 0 := by
          have : IsEmpty (Fin m) := by rw [h0]; infer_instance
          simp
        rw [this, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (le_trans ?_ hB1) hSb
        have hm : (1:ℝ) ≤ m := by exact_mod_cast h0
        rw [div_le_one hd0]; unfold KK; linarith
    have h1 : hv' ≤ B + KK s / ((m:ℝ)+2) * ∑ j, xe s (b j) := by
      have e1 : hv' = 1 + (s * ∑ j, max (b j) (1/(2+s))
          + s * (1 / (((q:ℝ)+1) * h'))) / ((m:ℝ)+2) := by
        rw [hhv']; ring
      have e2 : B + KK s / ((m:ℝ)+2) * ∑ j, xe s (b j)
          = 1 + ((m:ℝ) * sg s + KK s * ∑ j, xe s (b j) + tt s (yy s q)) / ((m:ℝ)+2) := by
        rw [hB]; ring
      rw [e1, e2, hbsum]
      have := div_le_div_of_nonneg_right
        (add_le_add_right hisum ((m:ℝ) * sg s + KK s * ∑ j, xe s (b j))) hd0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hXb1 (le_trans zero_le_one hB1)
    nlinarith
  have hXb0 : 1 ≤ Xb := le_trans (by linarith) hXb1
  have hX0 : 0 ≤ X := prod_nonneg fun j _ => by
    have := xe_nonneg hs (c j); linarith
  have es : s = 2 * sg s / (1 - sg s) := by
    have h2 : (2:ℝ) + s ≠ 0 := by linarith
    have : 1 - sg s ≠ 0 := by linarith
    rw [eq_div_iff this]; unfold sg; field_simp; ring
  have eP : PP s = 1 / (1 - sg s) := by
    have h2 : (2:ℝ) + s ≠ 0 := by linarith
    have : 1 - sg s ≠ 0 := by linarith
    rw [eq_div_iff this]; unfold PP sg; field_simp; ring
  have h1t : 1 - sg s ≠ 0 := by linarith
  have eN1 : B * yy s q = PP s * u1 s m q := by
    have hy : yy s q ≠ 0 := hy0.ne'
    rw [eP, hB]; unfold tt u1
    set t := sg s with ht
    set y := yy s q with hy'
    rw [es]
    have := hd0.ne'
    field_simp
    ring
  have eN2 : (2 * B + s / ((m:ℝ)+2)) * yy s q / KK s = PP s * u2 s m q := by
    have e : (2 * B + s / ((m:ℝ)+2)) * yy s q
        = 2 * (B * yy s q) + s / ((m:ℝ)+2) * yy s q := by ring
    have eS : s = 2 * sg s * PP s := by
      rw [eP, mul_one_div]; exact es
    have e' : s / ((m:ℝ)+2) * yy s q = PP s * (2 * sg s * yy s q / ((m:ℝ)+2)) := by
      calc s / ((m:ℝ)+2) * yy s q = 2 * sg s * PP s / ((m:ℝ)+2) * yy s q := by rw [← eS]
        _ = _ := by ring
    rw [e, eN1, e']; unfold u2 KK; ring
  have hsa : s * a = s / ((m:ℝ)+2) / hv := by
    rw [ha]; field_simp
  have eL : hv * h * (1 + xe s a)
      = max (hv * h) ((2 * (hv * h) + s / ((m:ℝ)+2) * h) / KK s) := by
    rw [one_add_xe hs, mul_max_of_nonneg _ _ (mul_nonneg hv0.le h_pos.le), mul_one, hsa]
    congr 1
    have := hv0.ne'
    have := hK.ne'
    field_simp
  have hXP : 0 ≤ Xb * X := mul_nonneg (le_trans zero_le_one hXb0) hX0
  have U1 : hv * h ≤ B * yy s q * (Xb * X) := by
    refine le_trans hmono (le_trans (mul_le_mul hvup h'up h'pos.le
      (mul_nonneg (le_trans zero_le_one hB1) (le_trans zero_le_one hXb0))) (le_of_eq ?_))
    ring
  have U2 : (2 * (hv * h) + s / ((m:ℝ)+2) * h) / KK s
      ≤ (2 * B + s / ((m:ℝ)+2)) * yy s q / KK s * (Xb * X) := by
    have a1 : 2 * (hv * h) + s / ((m:ℝ)+2) * h ≤ (2 * hv' + s / ((m:ℝ)+2)) * h' := by
      have := mul_le_mul_of_nonneg_left h_le hsd
      nlinarith
    have a2 : 2 * hv' + s / ((m:ℝ)+2) ≤ (2 * B + s / ((m:ℝ)+2)) * Xb := by
      have := mul_le_mul_of_nonneg_left hXb0 hsd
      nlinarith
    have a3 := le_trans a1 (mul_le_mul a2 h'up h'pos.le
      (mul_nonneg (add_nonneg (by linarith) hsd) (le_trans zero_le_one hXb0)))
    refine le_trans (div_le_div_of_nonneg_right a3 hK.le) (le_of_eq ?_)
    ring
  have hP : 0 ≤ PP s := by unfold PP; linarith
  rw [eL]
  have e : PP s * max (u1 s m q) (u2 s m q) * Xb * X
      = PP s * max (u1 s m q) (u2 s m q) * (Xb * X) := by ring
  rw [e]
  refine max_le (le_trans U1 (mul_le_mul_of_nonneg_right ?_ hXP))
    (le_trans U2 (mul_le_mul_of_nonneg_right ?_ hXP))
  · rw [eN1]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hP
  · rw [eN2]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hP

lemma Rr_eq {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    Rr s i j = yy s i * yy s j + s * (1/((i:ℝ)+1)) * (1/((j:ℝ)+1)) := by
  have h2 : (2:ℝ) + s ≠ 0 := by linarith
  have hi : (i:ℝ)+1 ≠ 0 := by positivity
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  have hP : PP s ≠ 0 := by unfold PP; positivity
  unfold Rr yy sg
  rw [div_eq_iff (pow_ne_zero 2 hP)]
  unfold PP
  field_simp
  ring

lemma Rr_pos {s : ℝ} (hs : 0 < s) (i j : ℕ) : 0 < Rr s i j := by
  rw [Rr_eq hs]
  have h1 := (yy_bounds hs i).1
  have h2 := (yy_bounds hs j).1
  have : 0 < yy s i * yy s j := mul_pos (by linarith) (by linarith)
  have : 0 ≤ s * (1/((i:ℝ)+1)) * (1/((j:ℝ)+1)) := by positivity
  linarith

lemma root_coef {s : ℝ} (hs : 0 < s) (i j : ℕ) (hi : 0 < i) :
    KK s / ((i:ℝ)+1) * yy s j ≤ Rr s i j := by
  have hy := (yy_bounds hs j).1
  have ht := sg_pos hs
  have h1 : KK s / ((i:ℝ)+1) ≤ yy s i := by
    have hq : (1:ℝ) ≤ i := by exact_mod_cast hi
    rw [div_le_iff₀ (by positivity)]
    have e : yy s i * ((i:ℝ)+1) = (i:ℝ) + 1 + i * sg s := by
      unfold yy; field_simp
    rw [e]; unfold KK
    have := mul_le_mul_of_nonneg_right hq ht.le
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one hy)
  rw [Rr_eq hs]
  have : 0 ≤ s * (1/((i:ℝ)+1)) * (1/((j:ℝ)+1)) := by positivity
  linarith

lemma Rr_comm (s : ℝ) (i j : ℕ) : Rr s i j = Rr s j i := by
  unfold Rr; ring

set_option maxHeartbeats 1000000 in

theorem root (s : ℝ) (hs : 0 < s) (i j : ℕ) (α : Fin i → ℝ) (β : Fin j → ℝ)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (ha hb : ℝ)
    (ehb : hb = 1 + s / ((j:ℝ)+1) * ∑ k, β k)
    (eha : ha = 1 + s / ((i:ℝ)+1) * (∑ k, α k + 1 / (((j:ℝ)+1) * hb))) :
    ha * hb ≤ Rr s i j * (∏ k, (1 + xe s (α k))) * ∏ k, (1 + xe s (β k)) := by
  have hK := KK_pos hs
  have hi0 : (0:ℝ) < (i:ℝ)+1 := by positivity
  have hsd : 0 ≤ s / ((i:ℝ)+1) := div_nonneg hs.le hi0.le
  set hb' : ℝ := 1 + s / ((j:ℝ)+1) * ∑ k, max (β k) (1/(2+s)) with hhb'
  have h_le : hb ≤ hb' := by
    rw [ehb, hhb']
    have : 0 ≤ s/((j:ℝ)+1) := by positivity
    have := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun k (_ : k ∈ univ) => le_max_left (β k) (1/(2+s))) this
    linarith
  have h_pos : 0 < hb := by
    rw [ehb]
    have : 0 ≤ ∑ k, β k := sum_nonneg fun k _ => (hβ k).le
    positivity
  have h'pos : 0 < hb' := lt_of_lt_of_le h_pos h_le
  set S : ℝ := ∑ k, xe s (α k) with hS
  set T : ℝ := ∑ k, xe s (β k) with hT
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => xe_nonneg hs _
  have hT0 : 0 ≤ T := sum_nonneg fun k _ => xe_nonneg hs _
  have h'eq : hb' = yy s j + KK s / ((j:ℝ)+1) * T := raised hs j β
  have expand : ∀ (f γ : ℝ), 0 < f →
      (1 + s / ((i:ℝ)+1) * (γ + 1 / (((j:ℝ)+1) * f))) * f
        = f + s / ((i:ℝ)+1) * (γ * f + 1 / ((j:ℝ)+1)) := by
    intro f γ hf
    have := hf.ne'
    have : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have hmono : ha * hb ≤ (1 + s / ((i:ℝ)+1) * (∑ k, max (α k) (1/(2+s))
      + 1 / (((j:ℝ)+1) * hb'))) * hb' := by
    rw [eha, expand hb _ h_pos, expand hb' _ h'pos]
    refine add_le_add h_le (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hsd)
    refine mul_le_mul (sum_le_sum fun k _ => le_max_left _ _) h_le h_pos.le ?_
    exact sum_nonneg fun k _ => le_trans (hα k).le (le_max_left _ _)
  have eU : (1 + s / ((i:ℝ)+1) * (∑ k, max (α k) (1/(2+s))
      + 1 / (((j:ℝ)+1) * hb'))) * hb'
      = (yy s i + KK s / ((i:ℝ)+1) * S) * (yy s j + KK s / ((j:ℝ)+1) * T)
        + s * (1/((i:ℝ)+1)) * (1/((j:ℝ)+1)) := by
    rw [expand hb' _ h'pos, ← h'eq, hS, ← raised hs i α]
    ring
  have c1 : (KK s / ((i:ℝ)+1) * yy s j) * S ≤ Rr s i j * S := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have : S = 0 := by
        have : IsEmpty (Fin i) := by rw [h0]; infer_instance
        simp [hS]
      rw [this, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (root_coef hs i j h0) hS0
  have c2 : (KK s / ((j:ℝ)+1) * yy s i) * T ≤ Rr s i j * T := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · have : T = 0 := by
        have : IsEmpty (Fin j) := by rw [h0]; infer_instance
        simp [hT]
      rw [this, mul_zero, mul_zero]
    · rw [Rr_comm]; exact mul_le_mul_of_nonneg_right (root_coef hs j i h0) hT0
  have c3 : (KK s / ((i:ℝ)+1) * (KK s / ((j:ℝ)+1))) * (S * T) ≤ Rr s i j * (S * T) := by
    have hST : 0 ≤ S * T := mul_nonneg hS0 hT0
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have : S = 0 := by
        have : IsEmpty (Fin i) := by rw [h0]; infer_instance
        simp [hS]
      rw [this, zero_mul, mul_zero, mul_zero]
    rcases Nat.eq_zero_or_pos j with h1 | h1
    · have : T = 0 := by
        have : IsEmpty (Fin j) := by rw [h1]; infer_instance
        simp [hT]
      rw [this, mul_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ hST
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (root_coef hs i j h0)
    have hq : (1:ℝ) ≤ j := by exact_mod_cast h1
    have ht := sg_pos hs
    have ht1 := sg_lt hs
    rw [div_le_iff₀ (by positivity)]
    have e : yy s j * ((j:ℝ)+1) = (j:ℝ) + 1 + j * sg s := by
      unfold yy; field_simp
    rw [e]; unfold KK
    have := mul_le_mul_of_nonneg_right hq ht.le
    linarith
  have key : ha * hb ≤ Rr s i j * ((1 + S) * (1 + T)) := by
    refine le_trans hmono ?_
    rw [eU]
    have e := Rr_eq hs i j
    nlinarith
  have hPa : 1 + S ≤ ∏ k, (1 + xe s (α k)) := one_add_sum_le_prod _ _ fun k _ => xe_nonneg hs _
  have hPb : 1 + T ≤ ∏ k, (1 + xe s (β k)) := one_add_sum_le_prod _ _ fun k _ => xe_nonneg hs _
  rw [mul_assoc]
  refine le_trans key (mul_le_mul_of_nonneg_left ?_ (Rr_pos hs i j).le)
  exact mul_le_mul hPa hPb (by linarith) (le_trans (by linarith) hPa)

theorem root_eq (s : ℝ) (hs : 0 < s) (i j : ℕ) (α : Fin i → ℝ) (β : Fin j → ℝ)
    (hα : ∀ k, α k = 1/(2+s)) (hβ : ∀ k, β k = 1/(2+s)) (ha hb : ℝ)
    (ehb : hb = 1 + s / ((j:ℝ)+1) * ∑ k, β k)
    (eha : ha = 1 + s / ((i:ℝ)+1) * (∑ k, α k + 1 / (((j:ℝ)+1) * hb))) :
    ha * hb = Rr s i j * (∏ k, (1 + xe s (α k))) * ∏ k, (1 + xe s (β k)) := by
  have h2 : (2:ℝ) + s ≠ 0 := by linarith
  have hi : (i:ℝ)+1 ≠ 0 := by positivity
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  have p1 : ∏ k, (1 + xe s (α k)) = 1 := prod_eq_one fun k _ => by rw [hα, xe_eq_zero, add_zero]
  have p2 : ∏ k, (1 + xe s (β k)) = 1 := prod_eq_one fun k _ => by rw [hβ, xe_eq_zero, add_zero]
  have s1 : ∑ k, α k = (i:ℝ) * (1/(2+s)) := by
    rw [sum_congr rfl fun k _ => hα k]; simp
  have s2 : ∑ k, β k = (j:ℝ) * (1/(2+s)) := by
    rw [sum_congr rfl fun k _ => hβ k]; simp
  have eb : hb = yy s j := by
    rw [ehb, s2]; unfold yy sg; field_simp
  have hy : yy s j ≠ 0 := by
    have := (yy_bounds hs j).1
    exact (lt_of_lt_of_le zero_lt_one this).ne'
  rw [p1, p2, mul_one, mul_one, Rr_eq hs, eha, s1, eb]
  have e : yy s i = 1 + s / ((i:ℝ)+1) * ((i:ℝ) * (1/(2+s))) := by
    unfold yy sg; field_simp
  rw [e]
  field_simp
  ring

end Ev

end

section

namespace Ev

theorem node_holds : INode := fun s hs m q b c hb hc h hv a hh hhv ha =>
  node s hs m q b c hb hc h hv a hh hhv ha

theorem root_holds : IRoot := fun s hs i j b c hb hc hb' ha ehb eha =>
  root s hs i j b c hb hc ha hb' ehb eha

end Ev

end

section

namespace Ev.Cert

noncomputable def pC01_0 (v t : ℝ) : ℝ :=
  (24/125 : ℝ) * v^0 * t^0 +
  (324/125 : ℝ) * v^0 * t^1 +
  (-134/25 : ℝ) * v^0 * t^2 +
  (176/125 : ℝ) * v^0 * t^3 +
  (269/125 : ℝ) * v^0 * t^4 +
  (-44/125 : ℝ) * v^0 * t^5

noncomputable def pC01_0_0_c0 (t : ℝ) : ℝ :=
  (24/125 : ℝ) * t^0 + (324/125 : ℝ) * t^1 + (-134/25 : ℝ) * t^2 + (176/125 : ℝ) * t^3 + (269/125 : ℝ) * t^4 + (-44/125 : ℝ) * t^5

theorem pC01_0_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC01_0_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC01_0_0_c0 t =
      (24/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (444/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (866/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (14/5 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (27/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (79/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC01_0_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (444/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (866/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (27/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (79/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem pC01_0_0 (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC01_0 v t := by
  have u1 : 0 ≤ v - (0 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC01_0 v t =
      (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^0 * pC01_0_0_c0 t := by
    unfold pC01_0 pC01_0_0_c0; ring
  rw [e]
  exact (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 0)) (pC01_0_0_c0_nn t h3 h4))

theorem pC01_0_pos (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC01_0 v t := by
  exact pC01_0_0 v t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def pC0_0 (v t : ℝ) : ℝ :=
  (54/125 : ℝ) * v^0 * t^0 +
  (1062/125 : ℝ) * v^0 * t^1 +
  (-4389/250 : ℝ) * v^0 * t^2 +
  (568/125 : ℝ) * v^0 * t^3 +
  (924/125 : ℝ) * v^0 * t^4 +
  (-144/125 : ℝ) * v^0 * t^5

noncomputable def pC0_0_0_c0 (t : ℝ) : ℝ :=
  (54/125 : ℝ) * t^0 + (1062/125 : ℝ) * t^1 + (-4389/250 : ℝ) * t^2 + (568/125 : ℝ) * t^3 + (924/125 : ℝ) * t^4 + (-144/125 : ℝ) * t^5

theorem pC0_0_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC0_0_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC0_0_0_c0 t =
      (1728/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^5 +
      (25632/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^4 +
      (67692/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^3 +
      (68836/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^2 +
      (30332/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^1 +
      (1028/25 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^0 := by
    unfold pC0_0_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1728/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25632/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (67692/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (68836/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (30332/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1028/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem pC0_0_0 (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) :
    0 ≤ pC0_0 v t := by
  have u1 : 0 ≤ v - (0 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC0_0 v t =
      (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^0 * pC0_0_0_c0 t := by
    unfold pC0_0 pC0_0_0_c0; ring
  rw [e]
  exact (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 0)) (pC0_0_0_c0_nn t h3 h4))

noncomputable def pC0_0_1_c0 (t : ℝ) : ℝ :=
  (54/125 : ℝ) * t^0 + (1062/125 : ℝ) * t^1 + (-4389/250 : ℝ) * t^2 + (568/125 : ℝ) * t^3 + (924/125 : ℝ) * t^4 + (-144/125 : ℝ) * t^5

theorem pC0_0_1_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC0_0_1_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC0_0_1_c0 t =
      (1028/25 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (21068/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (6356/25 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (28556/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (21472/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (8624/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC0_0_1_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1028/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21068/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6356/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (28556/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21472/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8624/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem pC0_0_1 (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC0_0 v t := by
  have u1 : 0 ≤ v - (0 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC0_0 v t =
      (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^0 * pC0_0_1_c0 t := by
    unfold pC0_0 pC0_0_1_c0; ring
  rw [e]
  exact (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 0)) (pC0_0_1_c0_nn t h3 h4))

theorem pC0_0_pos (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC0_0 v t := by
  rcases le_total t (1/2 : ℝ) with h | h
  ·
    exact pC0_0_0 v t (by linarith) (by linarith) (by linarith) (by linarith)
  ·
    exact pC0_0_1 v t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def pC1_0 (v t : ℝ) : ℝ :=
  (351/125 : ℝ) * v^0 * t^0 +
  (-36/25 : ℝ) * v^0 * t^1 +
  (-78/125 : ℝ) * v^0 * t^2 +
  (83/25 : ℝ) * v^0 * t^3 +
  (9/25 : ℝ) * v^1 * t^0 +
  (-12/125 : ℝ) * v^1 * t^1 +
  (1294/125 : ℝ) * v^1 * t^2 +
  (1522/125 : ℝ) * v^1 * t^3 +
  (58/25 : ℝ) * v^1 * t^4 +
  (77/25 : ℝ) * v^2 * t^1 +
  (-308/25 : ℝ) * v^2 * t^2 +
  (256/25 : ℝ) * v^2 * t^3 +
  (104/25 : ℝ) * v^2 * t^4 +
  (-1 : ℝ) * v^2 * t^5

noncomputable def pC1_0_0_c0 (t : ℝ) : ℝ :=
  (351/125 : ℝ) * t^0 + (-36/25 : ℝ) * t^1 + (-78/125 : ℝ) * t^2 + (83/25 : ℝ) * t^3

theorem pC1_0_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_0_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_0_0_c0 t =
      (351/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (63/5 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (2712/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (2611/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (1631/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (508/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_0_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (351/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (63/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2712/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2611/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1631/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (508/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def pC1_0_0_c1 (t : ℝ) : ℝ :=
  (747/125 : ℝ) * t^0 + (-372/125 : ℝ) * t^1 + (1138/125 : ℝ) * t^2 + (2352/125 : ℝ) * t^3 + (58/25 : ℝ) * t^4

theorem pC1_0_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_0_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_0_0_c1 t =
      (747/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (3363/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (1424/25 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (11004/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (2131/25 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (831/25 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_0_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (747/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3363/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1424/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11004/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2131/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (831/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def pC1_0_0_c2 (t : ℝ) : ℝ :=
  (396/125 : ℝ) * t^0 + (193/125 : ℝ) * t^1 + (-324/125 : ℝ) * t^2 + (3217/125 : ℝ) * t^3 + (162/25 : ℝ) * t^4 + (-1 : ℝ) * t^5

theorem pC1_0_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_0_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_0_0_c2 t =
      (396/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (2173/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (4408/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (7363/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (9024/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (4167/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_0_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (396/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2173/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4408/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7363/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9024/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4167/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem pC1_0_0 (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC1_0 v t := by
  have u1 : 0 ≤ v - (0 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC1_0 v t =
      (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^2 * pC1_0_0_c0 t +
      (v - (0 : ℝ))^1 * ((1 : ℝ) - v)^1 * pC1_0_0_c1 t +
      (v - (0 : ℝ))^2 * ((1 : ℝ) - v)^0 * pC1_0_0_c2 t := by
    unfold pC1_0 pC1_0_0_c0 pC1_0_0_c1 pC1_0_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 2)) (pC1_0_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 1)) (pC1_0_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 0)) (pC1_0_0_c2_nn t h3 h4)))

theorem pC1_0_pos (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC1_0 v t := by
  exact pC1_0_0 v t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def pC1_1 (v t : ℝ) : ℝ :=
  (5904/125 : ℝ) * v^0 * t^0 +
  (2653/125 : ℝ) * v^0 * t^1 +
  (-4679/125 : ℝ) * v^0 * t^2 +
  (-386/125 : ℝ) * v^0 * t^3 +
  (216/25 : ℝ) * v^0 * t^4 +
  (36/25 : ℝ) * v^1 * t^0 +
  (-4888/125 : ℝ) * v^1 * t^1 +
  (-4891/125 : ℝ) * v^1 * t^2 +
  (3102/125 : ℝ) * v^1 * t^3 +
  (4124/125 : ℝ) * v^1 * t^4 +
  (216/25 : ℝ) * v^1 * t^5 +
  (308/25 : ℝ) * v^2 * t^1 +
  (-164/5 : ℝ) * v^2 * t^2 +
  (-104/25 : ℝ) * v^2 * t^3 +
  (164/5 : ℝ) * v^2 * t^4 +
  (308/25 : ℝ) * v^2 * t^5

noncomputable def pC1_1_0_c0 (t : ℝ) : ℝ :=
  (5904/125 : ℝ) * t^0 + (2653/125 : ℝ) * t^1 + (-4679/125 : ℝ) * t^2 + (-386/125 : ℝ) * t^3 + (216/25 : ℝ) * t^4

theorem pC1_1_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_1_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_1_0_c0 t =
      (5904/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (32173/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (64973/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (12107/25 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (26403/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (4572/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_1_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5904/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32173/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (64973/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12107/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (26403/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4572/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def pC1_1_0_c1 (t : ℝ) : ℝ :=
  (11988/125 : ℝ) * t^0 + (418/125 : ℝ) * t^1 + (-14249/125 : ℝ) * t^2 + (466/25 : ℝ) * t^3 + (6284/125 : ℝ) * t^4 + (216/25 : ℝ) * t^5

theorem pC1_1_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_1_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_1_0_c1 t =
      (11988/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (60358/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (107303/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (81971/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (29809/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (7851/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_1_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11988/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (60358/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (107303/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (81971/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29809/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7851/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

noncomputable def pC1_1_0_c2 (t : ℝ) : ℝ :=
  (6084/125 : ℝ) * t^0 + (-139/25 : ℝ) * t^1 + (-2734/25 : ℝ) * t^2 + (2196/125 : ℝ) * t^3 + (9304/125 : ℝ) * t^4 + (524/25 : ℝ) * t^5

theorem pC1_1_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC1_1_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC1_1_0_c2 t =
      (6084/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^5 +
      (1189/5 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^4 +
      (8878/25 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^3 +
      (17856/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^2 +
      (326/125 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^1 +
      (5839/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^0 := by
    unfold pC1_1_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6084/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 5))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1189/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8878/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (17856/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (326/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5839/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 0)))

theorem pC1_1_0 (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC1_1 v t := by
  have u1 : 0 ≤ v - (0 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC1_1 v t =
      (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^2 * pC1_1_0_c0 t +
      (v - (0 : ℝ))^1 * ((1 : ℝ) - v)^1 * pC1_1_0_c1 t +
      (v - (0 : ℝ))^2 * ((1 : ℝ) - v)^0 * pC1_1_0_c2 t := by
    unfold pC1_1 pC1_1_0_c0 pC1_1_0_c1 pC1_1_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 2)) (pC1_1_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 1)) (pC1_1_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 0)) (pC1_1_0_c2_nn t h3 h4)))

theorem pC1_1_pos (v t : ℝ) (h1 : (0 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC1_1 v t := by
  exact pC1_1_0 v t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def pC2_0 (v t : ℝ) : ℝ :=
  (9/125 : ℝ) * v^0 * t^0 +
  (-111/25 : ℝ) * v^0 * t^1 +
  (111/50 : ℝ) * v^0 * t^2 +
  (-4263/50 : ℝ) * v^0 * t^3 +
  (2508/25 : ℝ) * v^0 * t^4 +
  (8943/50 : ℝ) * v^0 * t^5 +
  (-4878/25 : ℝ) * v^0 * t^6 +
  (6 : ℝ) * v^1 * t^0 +
  (48/25 : ℝ) * v^1 * t^1 +
  (-1326/125 : ℝ) * v^1 * t^2 +
  (6143/25 : ℝ) * v^1 * t^3 +
  (-6973/25 : ℝ) * v^1 * t^4 +
  (-25241/50 : ℝ) * v^1 * t^5 +
  (13646/25 : ℝ) * v^1 * t^6 +
  (-2981/25 : ℝ) * v^1 * t^7 +
  (3252/25 : ℝ) * v^1 * t^8 +
  (9/50 : ℝ) * v^2 * t^1 +
  (-377/50 : ℝ) * v^2 * t^2 +
  (-1853/25 : ℝ) * v^2 * t^3 +
  (-1378/25 : ℝ) * v^2 * t^4 +
  (26399/50 : ℝ) * v^2 * t^5 +
  (-9542/25 : ℝ) * v^2 * t^6 +
  (9361/25 : ℝ) * v^2 * t^7 +
  (-10212/25 : ℝ) * v^2 * t^8 +
  (-3/25 : ℝ) * v^3 * t^3 +
  (59/25 : ℝ) * v^3 * t^4 +
  (1264/25 : ℝ) * v^3 * t^5 +
  (1036/25 : ℝ) * v^3 * t^6 +
  (-11497/25 : ℝ) * v^3 * t^7 +
  (9444/25 : ℝ) * v^3 * t^8

noncomputable def pC2_0_0_c0 (t : ℝ) : ℝ :=
  (24576/125 : ℝ) * t^0 + (-5496/25 : ℝ) * t^1 + (-39752/125 : ℝ) * t^2 + (30488/25 : ℝ) * t^3 + (-3368 : ℝ) * t^4 + (103624/25 : ℝ) * t^5 + (-19904/25 : ℝ) * t^6 + (-37592/25 : ℝ) * t^7 + (16224/25 : ℝ) * t^8

theorem pC2_0_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_0_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_0_0_c0 t =
      (6291456/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (46814208/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (29798912/25 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (268068608/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (2374272 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (204310336/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (84534208/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (153232 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (1824048/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_0_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6291456/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (46814208/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29798912/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (268068608/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2374272 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (204310336/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (84534208/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (153232 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1824048/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_0_c1 (t : ℝ) : ℝ :=
  (85728/125 : ℝ) * t^0 + (-15648/25 : ℝ) * t^1 + (-155552/125 : ℝ) * t^2 + (160068/25 : ℝ) * t^3 + (-385508/25 : ℝ) * t^4 + (335304/25 : ℝ) * t^5 + (18384/25 : ℝ) * t^6 + (-29732/5 : ℝ) * t^7 + (10128/5 : ℝ) * t^8

theorem pC2_0_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_0_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_0_0_c1 t =
      (21946368/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (165556224/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (534439936/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (39382656/5 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (45344576/5 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (825533248/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (366528384/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (89913016/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (74344 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_0_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21946368/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (165556224/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (534439936/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (39382656/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (45344576/5 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (825533248/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (366528384/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (89913016/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (74344 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_0_c2 (t : ℝ) : ℝ :=
  (97728/125 : ℝ) * t^0 + (-2958/5 : ℝ) * t^1 + (-195618/125 : ℝ) * t^2 + (221242/25 : ℝ) * t^3 + (-523574/25 : ℝ) * t^4 + (420118/25 : ℝ) * t^5 + (64528/25 : ℝ) * t^6 + (-216082/25 : ℝ) * t^7 + (68424/25 : ℝ) * t^8

theorem pC2_0_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_0_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_0_0_c2 t =
      (25018368/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (190681344/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (621735552/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (1162532416/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (273460832/25 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (1022589808/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (468319824/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (119054812/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (12822596/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_0_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25018368/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (190681344/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (621735552/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1162532416/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (273460832/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1022589808/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (468319824/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (119054812/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12822596/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_0_c3 (t : ℝ) : ℝ :=
  (36576/125 : ℝ) * t^0 + (-4638/25 : ℝ) * t^1 + (-79818/125 : ℝ) * t^2 + (91659/25 : ℝ) * t^3 + (-222207/25 : ℝ) * t^4 + (189702/25 : ℝ) * t^5 + (27276/25 : ℝ) * t^6 + (-116511/25 : ℝ) * t^7 + (43452/25 : ℝ) * t^8

theorem pC2_0_0_c3_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_0_0_c3 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_0_0_c3 t =
      (9363456/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^8 +
      (71939328/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^7 +
      (236290176/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^6 +
      (446034144/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^5 +
      (106095216/25 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^4 +
      (401431536/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^3 +
      (186521568/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^2 +
      (48390426/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^1 +
      (5361414/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_0_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9363456/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (71939328/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (236290176/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (446034144/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (106095216/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (401431536/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (186521568/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (48390426/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5361414/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem pC2_0_0 (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (3/4 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) :
    0 ≤ pC2_0 v t := by
  have u1 : 0 ≤ v - (1/2 : ℝ) := by linarith
  have u2 : 0 ≤ (3/4 : ℝ) - v := by linarith
  have e : pC2_0 v t =
      (v - (1/2 : ℝ))^0 * ((3/4 : ℝ) - v)^3 * pC2_0_0_c0 t +
      (v - (1/2 : ℝ))^1 * ((3/4 : ℝ) - v)^2 * pC2_0_0_c1 t +
      (v - (1/2 : ℝ))^2 * ((3/4 : ℝ) - v)^1 * pC2_0_0_c2 t +
      (v - (1/2 : ℝ))^3 * ((3/4 : ℝ) - v)^0 * pC2_0_0_c3 t := by
    unfold pC2_0 pC2_0_0_c0 pC2_0_0_c1 pC2_0_0_c2 pC2_0_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_0_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_0_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_0_0_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_0_0_c3_nn t h3 h4)))

noncomputable def pC2_0_1_c0 (t : ℝ) : ℝ :=
  (196608/125 : ℝ) * t^0 + (-43968/25 : ℝ) * t^1 + (-318016/125 : ℝ) * t^2 + (243904/25 : ℝ) * t^3 + (-26944 : ℝ) * t^4 + (828992/25 : ℝ) * t^5 + (-159232/25 : ℝ) * t^6 + (-300736/25 : ℝ) * t^7 + (129792/25 : ℝ) * t^8

theorem pC2_0_1_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_1_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_1_c0 t =
      (14592384/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (80246144/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (165372672/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (146701312/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (8875008/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (13737984/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (31903744/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (16023552/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1114112/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_1_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14592384/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (80246144/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (165372672/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (146701312/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8875008/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (13737984/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (31903744/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16023552/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1114112/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_1_c1 (t : ℝ) : ℝ :=
  (637824/125 : ℝ) * t^0 + (-128544/25 : ℝ) * t^1 + (-1099232/125 : ℝ) * t^2 + (1006128/25 : ℝ) * t^3 + (-2552432/25 : ℝ) * t^4 + (2584704/25 : ℝ) * t^5 + (-165312/25 : ℝ) * t^6 + (-1045744/25 : ℝ) * t^7 + (397248/25 : ℝ) * t^8

theorem pC2_0_1_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_1_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_1_c1 t =
      (59060576/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (355469152/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (842307648/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (953564032/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (95312896/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (57916416/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (5650432/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (19468288/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (4820992/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_1_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (59060576/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (355469152/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (842307648/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (953564032/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (95312896/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (57916416/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5650432/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (19468288/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4820992/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_1_c2 (t : ℝ) : ℝ :=
  (685824/125 : ℝ) * t^0 + (-125148/25 : ℝ) * t^1 + (-1251956/125 : ℝ) * t^2 + (1265684/25 : ℝ) * t^3 + (-618876/5 : ℝ) * t^4 + (2803196/25 : ℝ) * t^5 + (83168/25 : ℝ) * t^6 + (-1252356/25 : ℝ) * t^7 + (436752/25 : ℝ) * t^8

theorem pC2_0_1_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_1_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_1_c2 t =
      (14752296/25 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (467497992/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (238728912/25 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (1525871808/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (195278912/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (53873664/25 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (31067392/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (586752/5 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (4722688/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_1_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14752296/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (467497992/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (238728912/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1525871808/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (195278912/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (53873664/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (31067392/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (586752/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4722688/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_1_c3 (t : ℝ) : ℝ :=
  (244608/125 : ℝ) * t^0 + (-40572/25 : ℝ) * t^1 + (-94148/25 : ℝ) * t^2 + (503457/25 : ℝ) * t^3 + (-1215489/25 : ℝ) * t^4 + (1048748/25 : ℝ) * t^5 + (90284/25 : ℝ) * t^6 + (-103769/5 : ℝ) * t^7 + (35748/5 : ℝ) * t^8

theorem pC2_0_1_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_1_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_1_c3 t =
      (29301058/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (192304674/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (516450924/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (716827528/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (107504448/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (214901568/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (49561344/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (9311744/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1403648/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29301058/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (192304674/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (516450924/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (716827528/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (107504448/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (214901568/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (49561344/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9311744/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1403648/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem pC2_0_1 (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (5/8 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_0 v t := by
  have u1 : 0 ≤ v - (1/2 : ℝ) := by linarith
  have u2 : 0 ≤ (5/8 : ℝ) - v := by linarith
  have e : pC2_0 v t =
      (v - (1/2 : ℝ))^0 * ((5/8 : ℝ) - v)^3 * pC2_0_1_c0 t +
      (v - (1/2 : ℝ))^1 * ((5/8 : ℝ) - v)^2 * pC2_0_1_c1 t +
      (v - (1/2 : ℝ))^2 * ((5/8 : ℝ) - v)^1 * pC2_0_1_c2 t +
      (v - (1/2 : ℝ))^3 * ((5/8 : ℝ) - v)^0 * pC2_0_1_c3 t := by
    unfold pC2_0 pC2_0_1_c0 pC2_0_1_c1 pC2_0_1_c2 pC2_0_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_0_1_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_0_1_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_0_1_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_0_1_c3_nn t h3 h4)))

noncomputable def pC2_0_2_c0 (t : ℝ) : ℝ :=
  (244608/125 : ℝ) * t^0 + (-40572/25 : ℝ) * t^1 + (-94148/25 : ℝ) * t^2 + (503457/25 : ℝ) * t^3 + (-1215489/25 : ℝ) * t^4 + (1048748/25 : ℝ) * t^5 + (90284/25 : ℝ) * t^6 + (-103769/5 : ℝ) * t^7 + (35748/5 : ℝ) * t^8

theorem pC2_0_2_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_2_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_2_c0 t =
      (29301058/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (192304674/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (516450924/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (716827528/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (107504448/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (214901568/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (49561344/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (9311744/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1403648/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_2_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (29301058/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (192304674/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (516450924/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (716827528/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (107504448/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (214901568/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (49561344/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9311744/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1403648/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_2_c1 (t : ℝ) : ℝ :=
  (781824/125 : ℝ) * t^0 + (-118284/25 : ℝ) * t^1 + (-1572484/125 : ℝ) * t^2 + (1755058/25 : ℝ) * t^3 + (-4198554/25 : ℝ) * t^4 + (3489292/25 : ℝ) * t^5 + (458536/25 : ℝ) * t^6 + (-1860714/25 : ℝ) * t^7 + (635688/25 : ℝ) * t^8

theorem pC2_0_2_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_2_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_2_c1 t =
      (102044868/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (686330052/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (1905060984/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (555018672/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (449747776/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (1020041088/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (266300672/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (41201664/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (147968/5 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_2_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (102044868/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (686330052/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1905060984/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (555018672/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (449747776/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1020041088/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (266300672/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (41201664/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (147968/5 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_2_c2 (t : ℝ) : ℝ :=
  (829824/125 : ℝ) * t^0 + (-114816/25 : ℝ) * t^1 + (-1740288/125 : ℝ) * t^2 + (1984876/25 : ℝ) * t^3 + (-952156/5 : ℝ) * t^4 + (3956896/25 : ℝ) * t^5 + (585424/25 : ℝ) * t^6 + (-452492/5 : ℝ) * t^7 + (159024/5 : ℝ) * t^8

theorem pC2_0_2_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_2_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_2_c2 t =
      (115627352/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (793133272/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (2265140496/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (3452007136/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (604250624/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (1559261952/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (476116992/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (72534016/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (2774016/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_2_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (115627352/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (793133272/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2265140496/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3452007136/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (604250624/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1559261952/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (476116992/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (72534016/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2774016/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_2_c3 (t : ℝ) : ℝ :=
  (292608/125 : ℝ) * t^0 + (-37104/25 : ℝ) * t^1 + (-638544/125 : ℝ) * t^2 + (733272/25 : ℝ) * t^3 + (-1777656/25 : ℝ) * t^4 + (1517616/25 : ℝ) * t^5 + (218208/25 : ℝ) * t^6 + (-932088/25 : ℝ) * t^7 + (347616/25 : ℝ) * t^8

theorem pC2_0_2_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_2_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_2_c3 t =
      (42891312/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (299137584/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (876271776/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (1391559744/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (52134144/5 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (743834112/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (251618304/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (38731776/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (866304/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (42891312/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (299137584/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (876271776/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1391559744/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (52134144/5 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (743834112/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (251618304/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (38731776/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (866304/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem pC2_0_2 (v t : ℝ) (h1 : (5/8 : ℝ) ≤ v) (h2 : v ≤ (3/4 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_0 v t := by
  have u1 : 0 ≤ v - (5/8 : ℝ) := by linarith
  have u2 : 0 ≤ (3/4 : ℝ) - v := by linarith
  have e : pC2_0 v t =
      (v - (5/8 : ℝ))^0 * ((3/4 : ℝ) - v)^3 * pC2_0_2_c0 t +
      (v - (5/8 : ℝ))^1 * ((3/4 : ℝ) - v)^2 * pC2_0_2_c1 t +
      (v - (5/8 : ℝ))^2 * ((3/4 : ℝ) - v)^1 * pC2_0_2_c2 t +
      (v - (5/8 : ℝ))^3 * ((3/4 : ℝ) - v)^0 * pC2_0_2_c3 t := by
    unfold pC2_0 pC2_0_2_c0 pC2_0_2_c1 pC2_0_2_c2 pC2_0_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_0_2_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_0_2_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_0_2_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_0_2_c3_nn t h3 h4)))

noncomputable def pC2_0_3_c0 (t : ℝ) : ℝ :=
  (36576/125 : ℝ) * t^0 + (-4638/25 : ℝ) * t^1 + (-79818/125 : ℝ) * t^2 + (91659/25 : ℝ) * t^3 + (-222207/25 : ℝ) * t^4 + (189702/25 : ℝ) * t^5 + (27276/25 : ℝ) * t^6 + (-116511/25 : ℝ) * t^7 + (43452/25 : ℝ) * t^8

theorem pC2_0_3_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_3_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_3_c0 t =
      (36576/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (269418/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (156396/25 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (1540653/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (346368/25 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (727566/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (238518/125 : ℝ) * (t - (0 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (6888/25 : ℝ) * (t - (0 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (423/125 : ℝ) * (t - (0 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_3_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36576/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (269418/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (156396/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1540653/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (346368/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (727566/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (238518/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6888/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (423/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_3_c1 (t : ℝ) : ℝ :=
  (121728/125 : ℝ) * t^0 + (-13038/25 : ℝ) * t^1 + (-56658/25 : ℝ) * t^2 + (328712/25 : ℝ) * t^3 + (-809668/25 : ℝ) * t^4 + (718094/25 : ℝ) * t^5 + (99128/25 : ℝ) * t^6 + (-482984/25 : ℝ) * t^7 + (192288/25 : ℝ) * t^8

theorem pC2_0_3_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_3_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_3_c1 t =
      (121728/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (908634/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (2668764/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (5391598/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (1231884/25 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (2702028/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (1202654/125 : ℝ) * (t - (0 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (189964/125 : ℝ) * (t - (0 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (1098/125 : ℝ) * (t - (0 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_3_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (121728/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (908634/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2668764/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5391598/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1231884/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2702028/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1202654/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (189964/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1098/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_3_c2 (t : ℝ) : ℝ :=
  (133728/125 : ℝ) * t^0 + (-12144/25 : ℝ) * t^1 + (-330896/125 : ℝ) * t^2 + (375008/25 : ℝ) * t^3 + (-957696/25 : ℝ) * t^4 + (931256/25 : ℝ) * t^5 + (87584/25 : ℝ) * t^6 + (-682464/25 : ℝ) * t^7 + (298368/25 : ℝ) * t^8

theorem pC2_0_3_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_3_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_3_c2 t =
      (133728/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (1009104/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (2988448/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (6103312/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (1371808/25 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (2998408/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (1932104/125 : ℝ) * (t - (0 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (313048/125 : ℝ) * (t - (0 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (2392/125 : ℝ) * (t - (0 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_3_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (133728/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1009104/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2988448/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6103312/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1371808/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2998408/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1932104/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (313048/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2392/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

noncomputable def pC2_0_3_c3 (t : ℝ) : ℝ :=
  (48576/125 : ℝ) * t^0 + (-3744/25 : ℝ) * t^1 + (-127424/125 : ℝ) * t^2 + (137952/25 : ℝ) * t^3 + (-370176/25 : ℝ) * t^4 + (404128/25 : ℝ) * t^5 + (16768/25 : ℝ) * t^6 + (-327488/25 : ℝ) * t^7 + (158976/25 : ℝ) * t^8

theorem pC2_0_3_c3_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_0_3_c3 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_0_3_c3 t =
      (48576/125 : ℝ) * (t - (0 : ℝ))^0 * ((1 : ℝ) - t)^8 +
      (369888/125 : ℝ) * (t - (0 : ℝ))^1 * ((1 : ℝ) - t)^7 +
      (1101664/125 : ℝ) * (t - (0 : ℝ))^2 * ((1 : ℝ) - t)^6 +
      (2252352/125 : ℝ) * (t - (0 : ℝ))^3 * ((1 : ℝ) - t)^5 +
      (486336/25 : ℝ) * (t - (0 : ℝ))^4 * ((1 : ℝ) - t)^4 +
      (1031296/125 : ℝ) * (t - (0 : ℝ))^5 * ((1 : ℝ) - t)^3 +
      (993728/125 : ℝ) * (t - (0 : ℝ))^6 * ((1 : ℝ) - t)^2 +
      (130464/125 : ℝ) * (t - (0 : ℝ))^7 * ((1 : ℝ) - t)^1 +
      (3232/125 : ℝ) * (t - (0 : ℝ))^8 * ((1 : ℝ) - t)^0 := by
    unfold pC2_0_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (48576/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 8))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (369888/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1101664/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2252352/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (486336/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1031296/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (993728/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (130464/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3232/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 0)))

theorem pC2_0_3 (v t : ℝ) (h1 : (3/4 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_0 v t := by
  have u1 : 0 ≤ v - (3/4 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC2_0 v t =
      (v - (3/4 : ℝ))^0 * ((1 : ℝ) - v)^3 * pC2_0_3_c0 t +
      (v - (3/4 : ℝ))^1 * ((1 : ℝ) - v)^2 * pC2_0_3_c1 t +
      (v - (3/4 : ℝ))^2 * ((1 : ℝ) - v)^1 * pC2_0_3_c2 t +
      (v - (3/4 : ℝ))^3 * ((1 : ℝ) - v)^0 * pC2_0_3_c3 t := by
    unfold pC2_0 pC2_0_3_c0 pC2_0_3_c1 pC2_0_3_c2 pC2_0_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_0_3_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_0_3_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_0_3_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_0_3_c3_nn t h3 h4)))

theorem pC2_0_pos (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC2_0 v t := by
  rcases le_total v (3/4 : ℝ) with h | h
  ·
    rcases le_total t (1/2 : ℝ) with h | h
    ·
      exact pC2_0_0 v t (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total v (5/8 : ℝ) with h | h
      ·
        exact pC2_0_1 v t (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        exact pC2_0_2 v t (by linarith) (by linarith) (by linarith) (by linarith)
  ·
    exact pC2_0_3 v t (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def pC2_1 (v t : ℝ) : ℝ :=
  (9/125 : ℝ) * v^0 * t^0 +
  (39/25 : ℝ) * v^0 * t^1 +
  (543/250 : ℝ) * v^0 * t^2 +
  (-833/10 : ℝ) * v^0 * t^3 +
  (2471/25 : ℝ) * v^0 * t^4 +
  (2357/10 : ℝ) * v^0 * t^5 +
  (-262 : ℝ) * v^0 * t^6 +
  (-2981/25 : ℝ) * v^0 * t^7 +
  (3252/25 : ℝ) * v^0 * t^8 +
  (-504/125 : ℝ) * v^1 * t^1 +
  (-238/25 : ℝ) * v^1 * t^2 +
  (30864/125 : ℝ) * v^1 * t^3 +
  (-8157/25 : ℝ) * v^1 * t^4 +
  (-6581/10 : ℝ) * v^1 * t^5 +
  (24344/25 : ℝ) * v^1 * t^6 +
  (4437/25 : ℝ) * v^1 * t^7 +
  (-13193/25 : ℝ) * v^1 * t^8 +
  (3252/25 : ℝ) * v^1 * t^9 +
  (159/50 : ℝ) * v^2 * t^1 +
  (-313/50 : ℝ) * v^2 * t^2 +
  (-85 : ℝ) * v^2 * t^3 +
  (2619/25 : ℝ) * v^2 * t^4 +
  (28073/50 : ℝ) * v^2 * t^5 +
  (-26537/25 : ℝ) * v^2 * t^6 +
  (3339/25 : ℝ) * v^2 * t^7 +
  (3761/5 : ℝ) * v^2 * t^8 +
  (-10212/25 : ℝ) * v^2 * t^9 +
  (3/25 : ℝ) * v^3 * t^2 +
  (-59/25 : ℝ) * v^3 * t^3 +
  (-1267/25 : ℝ) * v^3 * t^4 +
  (-977/25 : ℝ) * v^3 * t^5 +
  (12761/25 : ℝ) * v^3 * t^6 +
  (-8408/25 : ℝ) * v^3 * t^7 +
  (-11497/25 : ℝ) * v^3 * t^8 +
  (9444/25 : ℝ) * v^3 * t^9

noncomputable def pC2_1_0_c0 (t : ℝ) : ℝ :=
  (72/125 : ℝ) * t^0 + (339/125 : ℝ) * t^1 + (-4138/125 : ℝ) * t^2 + (18611/125 : ℝ) * t^3 + (-8889/25 : ℝ) * t^4 + (8426/25 : ℝ) * t^5 + (4663/25 : ℝ) * t^6 + (-1566/5 : ℝ) * t^7 + (-643/25 : ℝ) * t^8 + (2028/25 : ℝ) * t^9

theorem pC2_1_0_c0_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_1_0_c0 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_1_0_c0 t =
      (36864/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^9 +
      (83712/25 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^8 +
      (1491712/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^7 +
      (3009984/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^6 +
      (4106208/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^5 +
      (3610944/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^4 +
      (380152/25 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^3 +
      (725712/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^2 +
      (290074/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^1 +
      (70558/125 : ℝ) * (t - (0 : ℝ))^9 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_1_0_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36864/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (83712/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1491712/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3009984/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4106208/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3610944/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (380152/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (725712/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (290074/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (70558/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_0_c1 (t : ℝ) : ℝ :=
  (216/125 : ℝ) * t^0 + (591/125 : ℝ) * t^1 + (-20259/125 : ℝ) * t^2 + (135904/125 : ℝ) * t^3 + (-10524/5 : ℝ) * t^4 + (12683/25 : ℝ) * t^5 + (1740 : ℝ) * t^6 + (-3522/5 : ℝ) * t^7 + (-13972/25 : ℝ) * t^8 + (6576/25 : ℝ) * t^9

theorem pC2_1_0_c1_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_1_0_c1 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_1_0_c1 t =
      (110592/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^9 +
      (1146624/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^8 +
      (2598528/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^7 +
      (4071808/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^6 +
      (11718912/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^5 +
      (23151472/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^4 +
      (22565664/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^3 +
      (10992888/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^2 +
      (2579208/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^1 +
      (242992/125 : ℝ) * (t - (0 : ℝ))^9 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_1_0_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (110592/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1146624/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2598528/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4071808/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11718912/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (23151472/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22565664/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10992888/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2579208/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (242992/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_0_c2 (t : ℝ) : ℝ :=
  (216/125 : ℝ) * t^0 + (192/25 : ℝ) * t^1 + (-29624/125 : ℝ) * t^2 + (38768/25 : ℝ) * t^3 + (-77136/25 : ℝ) * t^4 + (5046/5 : ℝ) * t^5 + (11644/5 : ℝ) * t^6 + (-30276/25 : ℝ) * t^7 + (-22896/25 : ℝ) * t^8 + (14976/25 : ℝ) * t^9

theorem pC2_1_0_c2_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_1_0_c2 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_1_0_c2 t =
      (110592/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^9 +
      (1241088/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^8 +
      (431104/25 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^7 +
      (2033664/125 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^6 +
      (2032128/25 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^5 +
      (24818272/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^4 +
      (25436768/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^3 +
      (2478672/25 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^2 +
      (2764064/125 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^1 +
      (43216/25 : ℝ) * (t - (0 : ℝ))^9 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_1_0_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (110592/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1241088/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (431104/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2033664/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2032128/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24818272/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25436768/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2478672/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2764064/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (43216/25 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_0_c3 (t : ℝ) : ℝ :=
  (72/125 : ℝ) * t^0 + (708/125 : ℝ) * t^1 + (-13488/125 : ℝ) * t^2 + (76252/125 : ℝ) * t^3 + (-34672/25 : ℝ) * t^4 + (19996/25 : ℝ) * t^5 + (32144/25 : ℝ) * t^6 + (-28904/25 : ℝ) * t^7 + (-21064/25 : ℝ) * t^8 + (19872/25 : ℝ) * t^9

theorem pC2_1_0_c3_nn (t : ℝ) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) : 0 ≤ pC2_1_0_c3 t := by
  have u3 : 0 ≤ t - (0 : ℝ) := by linarith
  have u4 : 0 ≤ (1/2 : ℝ) - t := by linarith
  have e : pC2_1_0_c3 t =
      (36864/125 : ℝ) * (t - (0 : ℝ))^0 * ((1/2 : ℝ) - t)^9 +
      (513024/125 : ℝ) * (t - (0 : ℝ))^1 * ((1/2 : ℝ) - t)^8 +
      (1050624/125 : ℝ) * (t - (0 : ℝ))^2 * ((1/2 : ℝ) - t)^7 +
      (38656/5 : ℝ) * (t - (0 : ℝ))^3 * ((1/2 : ℝ) - t)^6 +
      (2272256/125 : ℝ) * (t - (0 : ℝ))^4 * ((1/2 : ℝ) - t)^5 +
      (3969984/125 : ℝ) * (t - (0 : ℝ))^5 * ((1/2 : ℝ) - t)^4 +
      (2632064/125 : ℝ) * (t - (0 : ℝ))^6 * ((1/2 : ℝ) - t)^3 +
      (750304/125 : ℝ) * (t - (0 : ℝ))^7 * ((1/2 : ℝ) - t)^2 +
      (25776/25 : ℝ) * (t - (0 : ℝ))^8 * ((1/2 : ℝ) - t)^1 +
      (20336/125 : ℝ) * (t - (0 : ℝ))^9 * ((1/2 : ℝ) - t)^0 := by
    unfold pC2_1_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36864/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (513024/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1050624/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (38656/5 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2272256/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3969984/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2632064/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (750304/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25776/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20336/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_0 (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (0 : ℝ) ≤ t) (h4 : t ≤ (1/2 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (1/2 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (1/2 : ℝ))^0 * ((1 : ℝ) - v)^3 * pC2_1_0_c0 t +
      (v - (1/2 : ℝ))^1 * ((1 : ℝ) - v)^2 * pC2_1_0_c1 t +
      (v - (1/2 : ℝ))^2 * ((1 : ℝ) - v)^1 * pC2_1_0_c2 t +
      (v - (1/2 : ℝ))^3 * ((1 : ℝ) - v)^0 * pC2_1_0_c3 t := by
    unfold pC2_1 pC2_1_0_c0 pC2_1_0_c1 pC2_1_0_c2 pC2_1_0_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_0_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_0_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_0_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_0_c3_nn t h3 h4)))

noncomputable def pC2_1_1_c0 (t : ℝ) : ℝ :=
  (576/125 : ℝ) * t^0 + (2712/125 : ℝ) * t^1 + (-33104/125 : ℝ) * t^2 + (148888/125 : ℝ) * t^3 + (-71112/25 : ℝ) * t^4 + (67408/25 : ℝ) * t^5 + (37304/25 : ℝ) * t^6 + (-12528/5 : ℝ) * t^7 + (-5144/25 : ℝ) * t^8 + (16224/25 : ℝ) * t^9

theorem pC2_1_1_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_1_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_1_c0 t =
      (564464/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (1567952/25 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (9991808/25 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (185487168/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (432427264/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (646111744/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (24442368/5 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (69935104/25 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (110010368/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (14987264/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_1_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (564464/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1567952/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9991808/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (185487168/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (432427264/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (646111744/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (24442368/5 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (69935104/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (110010368/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14987264/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_1_c1 (t : ℝ) : ℝ :=
  (1728/125 : ℝ) * t^0 + (6432/125 : ℝ) * t^1 + (-130692/125 : ℝ) * t^2 + (766948/125 : ℝ) * t^3 + (-317148/25 : ℝ) * t^4 + (151844/25 : ℝ) * t^5 + (229956/25 : ℝ) * t^6 + (-6576 : ℝ) * t^7 + (-63604/25 : ℝ) * t^8 + (10128/5 : ℝ) * t^9

theorem pC2_1_1_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_1_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_1_c1 t =
      (1818664/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (18938232/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (93804192/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (301247136/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (689252032/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (1108749184/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (1181687552/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (772209152/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (275726336/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (41398272/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_1_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1818664/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (18938232/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (93804192/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (301247136/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (689252032/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1108749184/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1181687552/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (772209152/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (275726336/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (41398272/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_1_c2 (t : ℝ) : ℝ :=
  (1728/125 : ℝ) * t^0 + (6318/125 : ℝ) * t^1 + (-165112/125 : ℝ) * t^2 + (1042962/125 : ℝ) * t^3 + (-418086/25 : ℝ) * t^4 + (151748/25 : ℝ) * t^5 + (318418/25 : ℝ) * t^6 + (-177972/25 : ℝ) * t^7 + (-105538/25 : ℝ) * t^8 + (68424/25 : ℝ) * t^9

theorem pC2_1_1_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_1_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_1_c2 t =
      (1827476/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (15309164/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (54902624/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (129533488/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (280803392/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (539044736/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (708036224/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (545273344/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (219532288/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (36283392/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_1_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1827476/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15309164/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (54902624/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (129533488/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (280803392/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (539044736/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (708036224/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (545273344/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (219532288/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36283392/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_1_c3 (t : ℝ) : ℝ :=
  (576/125 : ℝ) * t^0 + (2598/125 : ℝ) * t^1 + (-67509/125 : ℝ) * t^2 + (424607/125 : ℝ) * t^3 + (-173317/25 : ℝ) * t^4 + (13267/5 : ℝ) * t^5 + (138527/25 : ℝ) * t^6 + (-16924/5 : ℝ) * t^7 + (-2343 : ℝ) * t^8 + (43452/25 : ℝ) * t^9

theorem pC2_1_1_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_1_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_1_c3 t =
      (549966/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (4137162/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (11861752/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (3948856/25 : ℝ) * (t - (1/2 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (40811984/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (100337056/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (153979712/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (126370432/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (10608128/25 : ℝ) * (t - (1/2 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (9872384/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (549966/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4137162/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (11861752/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3948856/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (40811984/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (100337056/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (153979712/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (126370432/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10608128/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9872384/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_1 (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (3/4 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (1/2 : ℝ) := by linarith
  have u2 : 0 ≤ (3/4 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (1/2 : ℝ))^0 * ((3/4 : ℝ) - v)^3 * pC2_1_1_c0 t +
      (v - (1/2 : ℝ))^1 * ((3/4 : ℝ) - v)^2 * pC2_1_1_c1 t +
      (v - (1/2 : ℝ))^2 * ((3/4 : ℝ) - v)^1 * pC2_1_1_c2 t +
      (v - (1/2 : ℝ))^3 * ((3/4 : ℝ) - v)^0 * pC2_1_1_c3 t := by
    unfold pC2_1 pC2_1_1_c0 pC2_1_1_c1 pC2_1_1_c2 pC2_1_1_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_1_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_1_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_1_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_1_c3_nn t h3 h4)))

noncomputable def pC2_1_2_c0 (t : ℝ) : ℝ :=
  (576/125 : ℝ) * t^0 + (2598/125 : ℝ) * t^1 + (-67509/125 : ℝ) * t^2 + (424607/125 : ℝ) * t^3 + (-173317/25 : ℝ) * t^4 + (13267/5 : ℝ) * t^5 + (138527/25 : ℝ) * t^6 + (-16924/5 : ℝ) * t^7 + (-2343 : ℝ) * t^8 + (43452/25 : ℝ) * t^9

theorem pC2_1_2_c0_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ pC2_1_2_c0 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : pC2_1_2_c0 t =
      (281582592/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^9 +
      (2326235136/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^8 +
      (8289001472/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^7 +
      (16948110336/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^6 +
      (22699239808/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^5 +
      (21993912832/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^4 +
      (16410983296/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^3 +
      (9117408192/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^2 +
      (3225347436/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^1 +
      (520705368/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((3/4 : ℝ) - t)^0 := by
    unfold pC2_1_2_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (281582592/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2326235136/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8289001472/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16948110336/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22699239808/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (21993912832/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (16410983296/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (9117408192/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3225347436/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (520705368/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_2_c1 (t : ℝ) : ℝ :=
  (1728/125 : ℝ) * t^0 + (1854/25 : ℝ) * t^1 + (-239942/125 : ℝ) * t^2 + (300936/25 : ℝ) * t^3 + (-621816/25 : ℝ) * t^4 + (246262/25 : ℝ) * t^5 + (512744/25 : ℝ) * t^6 + (-329748/25 : ℝ) * t^7 + (-245912/25 : ℝ) * t^8 + (192288/25 : ℝ) * t^9

theorem pC2_1_2_c1_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ pC2_1_2_c1 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : pC2_1_2_c1 t =
      (150765568/25 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^9 +
      (5827760128/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^8 +
      (18608879616/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^7 +
      (31543610368/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^6 +
      (6128466432/25 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^5 +
      (145684224 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^4 +
      (8903244928/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^3 +
      (5496099136/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^2 +
      (2762437728/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^1 +
      (118737216/25 : ℝ) * (t - (1/2 : ℝ))^9 * ((3/4 : ℝ) - t)^0 := by
    unfold pC2_1_2_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (150765568/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5827760128/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (18608879616/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (31543610368/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (6128466432/25 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (145684224 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8903244928/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5496099136/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2762437728/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (118737216/25 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_2_c2 (t : ℝ) : ℝ :=
  (1728/125 : ℝ) * t^0 + (12336/125 : ℝ) * t^1 + (-280352/125 : ℝ) * t^2 + (1690384/125 : ℝ) * t^3 + (-724608/25 : ℝ) * t^4 + (340872/25 : ℝ) * t^5 + (618608/25 : ℝ) * t^6 + (-467952/25 : ℝ) * t^7 + (-344352/25 : ℝ) * t^8 + (298368/25 : ℝ) * t^9

theorem pC2_1_2_c2_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ pC2_1_2_c2 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : pC2_1_2_c2 t =
      (567476224/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^9 +
      (4434608128/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^8 +
      (14747590656/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^7 +
      (27815661568/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^6 +
      (34380548096/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^5 +
      (31502214144/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^4 +
      (22926002688/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^3 +
      (12361997056/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^2 +
      (4102482048/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^1 +
      (611110656/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((3/4 : ℝ) - t)^0 := by
    unfold pC2_1_2_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (567476224/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4434608128/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (14747590656/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (27815661568/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (34380548096/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (31502214144/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22926002688/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12361997056/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4102482048/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (611110656/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_2_c3 (t : ℝ) : ℝ :=
  (576/125 : ℝ) * t^0 + (5664/125 : ℝ) * t^1 + (-107904/125 : ℝ) * t^2 + (610016/125 : ℝ) * t^3 + (-277376/25 : ℝ) * t^4 + (159968/25 : ℝ) * t^5 + (257152/25 : ℝ) * t^6 + (-231232/25 : ℝ) * t^7 + (-168512/25 : ℝ) * t^8 + (158976/25 : ℝ) * t^9

theorem pC2_1_2_c3_nn (t : ℝ) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) : 0 ≤ pC2_1_2_c3 t := by
  have u3 : 0 ≤ t - (1/2 : ℝ) := by linarith
  have u4 : 0 ≤ (3/4 : ℝ) - t := by linarith
  have e : pC2_1_2_c3 t =
      (83296256/125 : ℝ) * (t - (1/2 : ℝ))^0 * ((3/4 : ℝ) - t)^9 +
      (860553216/125 : ℝ) * (t - (1/2 : ℝ))^1 * ((3/4 : ℝ) - t)^8 +
      (4347953152/125 : ℝ) * (t - (1/2 : ℝ))^2 * ((3/4 : ℝ) - t)^7 +
      (13705527296/125 : ℝ) * (t - (1/2 : ℝ))^3 * ((3/4 : ℝ) - t)^6 +
      (28437233664/125 : ℝ) * (t - (1/2 : ℝ))^4 * ((3/4 : ℝ) - t)^5 +
      (38769176576/125 : ℝ) * (t - (1/2 : ℝ))^5 * ((3/4 : ℝ) - t)^4 +
      (33810651136/125 : ℝ) * (t - (1/2 : ℝ))^6 * ((3/4 : ℝ) - t)^3 +
      (17858552832/125 : ℝ) * (t - (1/2 : ℝ))^7 * ((3/4 : ℝ) - t)^2 +
      (5118878976/125 : ℝ) * (t - (1/2 : ℝ))^8 * ((3/4 : ℝ) - t)^1 +
      (604998144/125 : ℝ) * (t - (1/2 : ℝ))^9 * ((3/4 : ℝ) - t)^0 := by
    unfold pC2_1_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (83296256/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (860553216/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4347953152/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (13705527296/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (28437233664/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (38769176576/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (33810651136/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (17858552832/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5118878976/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (604998144/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_2 (v t : ℝ) (h1 : (3/4 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (1/2 : ℝ) ≤ t) (h4 : t ≤ (3/4 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (3/4 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (3/4 : ℝ))^0 * ((1 : ℝ) - v)^3 * pC2_1_2_c0 t +
      (v - (3/4 : ℝ))^1 * ((1 : ℝ) - v)^2 * pC2_1_2_c1 t +
      (v - (3/4 : ℝ))^2 * ((1 : ℝ) - v)^1 * pC2_1_2_c2 t +
      (v - (3/4 : ℝ))^3 * ((1 : ℝ) - v)^0 * pC2_1_2_c3 t := by
    unfold pC2_1 pC2_1_2_c0 pC2_1_2_c1 pC2_1_2_c2 pC2_1_2_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_2_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_2_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_2_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_2_c3_nn t h3 h4)))

noncomputable def pC2_1_3_c0 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (20784/125 : ℝ) * t^1 + (-540072/125 : ℝ) * t^2 + (3396856/125 : ℝ) * t^3 + (-1386536/25 : ℝ) * t^4 + (106136/5 : ℝ) * t^5 + (1108216/25 : ℝ) * t^6 + (-135392/5 : ℝ) * t^7 + (-18744 : ℝ) * t^8 + (347616/25 : ℝ) * t^9

theorem pC2_1_3_c0_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_3_c0 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_3_c0 t =
      (4165642944/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (49178793504/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (259947377664/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (799262606848/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (1565686175744/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (2020400799744/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (1716731346944/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (927847809024/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (290595012608/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (40437284864/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_3_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4165642944/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (49178793504/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (259947377664/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (799262606848/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1565686175744/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2020400799744/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1716731346944/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (927847809024/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (290595012608/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (40437284864/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_3_c1 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (68256/125 : ℝ) * t^1 + (-1769876/125 : ℝ) * t^2 + (11114004/125 : ℝ) * t^3 + (-4567068/25 : ℝ) * t^4 + (1781068/25 : ℝ) * t^5 + (148532 : ℝ) * t^6 + (-2334432/25 : ℝ) * t^7 + (-1686548/25 : ℝ) * t^8 + (1290576/25 : ℝ) * t^9

theorem pC2_1_3_c1_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_3_c1 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_3_c1 t =
      (8623208736/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (105463837104/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (577072630528/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (1829318563072/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (3677901069312/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (4854553317376/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (4213058453504/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (2328155455488/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (748488753152/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (107659395072/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_3_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8623208736/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (105463837104/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (577072630528/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1829318563072/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3677901069312/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4854553317376/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4213058453504/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2328155455488/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (748488753152/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (107659395072/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_3_c2 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (15468/25 : ℝ) * t^1 + (-1925526/125 : ℝ) * t^2 + (2389426/25 : ℝ) * t^3 + (-4976382/25 : ℝ) * t^4 + (2064802/25 : ℝ) * t^5 + (4119354/25 : ℝ) * t^6 + (-2762616/25 : ℝ) * t^7 + (-2023802/25 : ℝ) * t^8 + (65064 : ℝ) * t^9

theorem pC2_1_3_c2_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_3_c2 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_3_c2 t =
      (1344239568/25 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (82374761496/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (451556534784/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (286506452608/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (2881406556672/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (762114095104/25 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (3327711584256/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (1865393209344/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (123177009152/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (92418342912/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_3_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1344239568/25 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (82374761496/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (451556534784/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (286506452608/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2881406556672/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (762114095104/25 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3327711584256/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1865393209344/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (123177009152/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (92418342912/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_3_c3 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (29868/125 : ℝ) * t^1 + (-695707/125 : ℝ) * t^2 + (4229687/125 : ℝ) * t^3 + (-1797117/25 : ℝ) * t^4 + (813437/25 : ℝ) * t^5 + (1527031/25 : ℝ) * t^6 + (-1113552/25 : ℝ) * t^7 + (-817351/25 : ℝ) * t^8 + (693084/25 : ℝ) * t^9

theorem pC2_1_3_c3_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_3_c3 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_3_c3 t =
      (2330500248/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (26739858276/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (27415950784/25 : ℝ) * (t - (3/4 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (408297712576/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (776517060864/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (981415328768/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (832681619456/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (92951199744/25 : ℝ) * (t - (3/4 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (157792731136/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (25196232704/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2330500248/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (26739858276/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (27415950784/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (408297712576/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (776517060864/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (981415328768/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (832681619456/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (92951199744/25 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (157792731136/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (25196232704/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_3 (v t : ℝ) (h1 : (3/4 : ℝ) ≤ v) (h2 : v ≤ (7/8 : ℝ)) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (3/4 : ℝ) := by linarith
  have u2 : 0 ≤ (7/8 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (3/4 : ℝ))^0 * ((7/8 : ℝ) - v)^3 * pC2_1_3_c0 t +
      (v - (3/4 : ℝ))^1 * ((7/8 : ℝ) - v)^2 * pC2_1_3_c1 t +
      (v - (3/4 : ℝ))^2 * ((7/8 : ℝ) - v)^1 * pC2_1_3_c2 t +
      (v - (3/4 : ℝ))^3 * ((7/8 : ℝ) - v)^0 * pC2_1_3_c3 t := by
    unfold pC2_1 pC2_1_3_c0 pC2_1_3_c1 pC2_1_3_c2 pC2_1_3_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_3_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_3_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_3_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_3_c3_nn t h3 h4)))

noncomputable def pC2_1_4_c0 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (29868/125 : ℝ) * t^1 + (-695707/125 : ℝ) * t^2 + (4229687/125 : ℝ) * t^3 + (-1797117/25 : ℝ) * t^4 + (813437/25 : ℝ) * t^5 + (1527031/25 : ℝ) * t^6 + (-1113552/25 : ℝ) * t^7 + (-817351/25 : ℝ) * t^8 + (693084/25 : ℝ) * t^9

theorem pC2_1_4_c0_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ pC2_1_4_c0 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : pC2_1_4_c0 t =
      (1193216126976/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^9 +
      (12214876290048/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^8 +
      (55666768519168/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^7 +
      (147989378724864/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^6 +
      (252673704427008/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^5 +
      (287227053111936/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^4 +
      (217443626129408/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^3 +
      (105808871999808/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^2 +
      (30075668255344/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^1 +
      (3812806796668/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((7/8 : ℝ) - t)^0 := by
    unfold pC2_1_4_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1193216126976/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12214876290048/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (55666768519168/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (147989378724864/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (252673704427008/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (287227053111936/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (217443626129408/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (105808871999808/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (30075668255344/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3812806796668/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_4_c1 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (101868/125 : ℝ) * t^1 + (-2248716/125 : ℝ) * t^2 + (13430992/125 : ℝ) * t^3 + (-1161264/5 : ℝ) * t^4 + (563164/5 : ℝ) * t^5 + (5042832/25 : ℝ) * t^6 + (-3918696/25 : ℝ) * t^7 + (-2880304/25 : ℝ) * t^8 + (2531904/25 : ℝ) * t^9

theorem pC2_1_4_c1_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ pC2_1_4_c1 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : pC2_1_4_c1 t =
      (3718043467776/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^9 +
      (36715678973952/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^8 +
      (160878339244032/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^7 +
      (82041629548544/25 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^6 +
      (670629588578304/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^5 +
      (729391596199936/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^4 +
      (528527754427392/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^3 +
      (246672655990272/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^2 +
      (13508922267648/25 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^1 +
      (8310270808384/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((7/8 : ℝ) - t)^0 := by
    unfold pC2_1_4_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3718043467776/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (36715678973952/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (160878339244032/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (82041629548544/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (670629588578304/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (729391596199936/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (528527754427392/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (246672655990272/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (13508922267648/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8310270808384/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_4_c2 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (117312/125 : ℝ) * t^1 + (-2416256/125 : ℝ) * t^2 + (14081728/125 : ℝ) * t^3 + (-6226944/25 : ℝ) * t^4 + (3283104/25 : ℝ) * t^5 + (5560256/25 : ℝ) * t^6 + (-4646592/25 : ℝ) * t^7 + (-3399552/25 : ℝ) * t^8 + (3101184/25 : ℝ) * t^9

theorem pC2_1_4_c2_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ pC2_1_4_c2 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : pC2_1_4_c2 t =
      (4968663220224/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^9 +
      (1886032625664/5 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^8 +
      (39421629300736/25 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^7 +
      (475914539040768/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^6 +
      (730908680945664/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^5 +
      (740447700680704/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^4 +
      (99076733083648/25 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^3 +
      (8470628487168/5 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^2 +
      (52847292305408/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^1 +
      (5937696356864/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((7/8 : ℝ) - t)^0 := by
    unfold pC2_1_4_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (4968663220224/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1886032625664/5 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (39421629300736/25 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (475914539040768/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (730908680945664/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (740447700680704/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (99076733083648/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8470628487168/5 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (52847292305408/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5937696356864/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_4_c3 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (45312/125 : ℝ) * t^1 + (-863232/125 : ℝ) * t^2 + (4880128/125 : ℝ) * t^3 + (-2219008/25 : ℝ) * t^4 + (1279744/25 : ℝ) * t^5 + (2057216/25 : ℝ) * t^6 + (-1849856/25 : ℝ) * t^7 + (-1348096/25 : ℝ) * t^8 + (1271808/25 : ℝ) * t^9

theorem pC2_1_4_c3_nn (t : ℝ) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) : 0 ≤ pC2_1_4_c3 t := by
  have u3 : 0 ≤ t - (3/4 : ℝ) := by linarith
  have u4 : 0 ≤ (7/8 : ℝ) - t := by linarith
  have e : pC2_1_4_c3 t =
      (2478072397824/125 : ℝ) * (t - (3/4 : ℝ))^0 * ((7/8 : ℝ) - t)^9 +
      (22970513227776/125 : ℝ) * (t - (3/4 : ℝ))^1 * ((7/8 : ℝ) - t)^8 +
      (93209452609536/125 : ℝ) * (t - (3/4 : ℝ))^2 * ((7/8 : ℝ) - t)^7 +
      (216779390451712/125 : ℝ) * (t - (3/4 : ℝ))^3 * ((7/8 : ℝ) - t)^6 +
      (317519356755968/125 : ℝ) * (t - (3/4 : ℝ))^4 * ((7/8 : ℝ) - t)^5 +
      (302692392566784/125 : ℝ) * (t - (3/4 : ℝ))^5 * ((7/8 : ℝ) - t)^4 +
      (187065057345536/125 : ℝ) * (t - (3/4 : ℝ))^6 * ((7/8 : ℝ) - t)^3 +
      (71983329181696/125 : ℝ) * (t - (3/4 : ℝ))^7 * ((7/8 : ℝ) - t)^2 +
      (15616190963712/125 : ℝ) * (t - (3/4 : ℝ))^8 * ((7/8 : ℝ) - t)^1 +
      (1462511003648/125 : ℝ) * (t - (3/4 : ℝ))^9 * ((7/8 : ℝ) - t)^0 := by
    unfold pC2_1_4_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (2478072397824/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (22970513227776/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (93209452609536/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (216779390451712/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (317519356755968/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (302692392566784/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (187065057345536/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (71983329181696/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (15616190963712/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1462511003648/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_4 (v t : ℝ) (h1 : (7/8 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (3/4 : ℝ) ≤ t) (h4 : t ≤ (7/8 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (7/8 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (7/8 : ℝ))^0 * ((1 : ℝ) - v)^3 * pC2_1_4_c0 t +
      (v - (7/8 : ℝ))^1 * ((1 : ℝ) - v)^2 * pC2_1_4_c1 t +
      (v - (7/8 : ℝ))^2 * ((1 : ℝ) - v)^1 * pC2_1_4_c2 t +
      (v - (7/8 : ℝ))^3 * ((1 : ℝ) - v)^0 * pC2_1_4_c3 t := by
    unfold pC2_1 pC2_1_4_c0 pC2_1_4_c1 pC2_1_4_c2 pC2_1_4_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_4_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_4_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_4_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_4_c3_nn t h3 h4)))

noncomputable def pC2_1_5_c0 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (29868/125 : ℝ) * t^1 + (-695707/125 : ℝ) * t^2 + (4229687/125 : ℝ) * t^3 + (-1797117/25 : ℝ) * t^4 + (813437/25 : ℝ) * t^5 + (1527031/25 : ℝ) * t^6 + (-1113552/25 : ℝ) * t^7 + (-817351/25 : ℝ) * t^8 + (693084/25 : ℝ) * t^9

theorem pC2_1_5_c0_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_5_c0 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_5_c0 t =
      (3812806796668/125 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (7710970816936/25 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (173642358634496/125 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (457611904630272/125 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (778567911231488/125 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (887951977054208/125 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (135944366456832/25 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (337172764819456/125 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (98447059320832/125 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (12900471144448/125 : ℝ) * (t - (7/8 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_5_c0; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3812806796668/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (7710970816936/25 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (173642358634496/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (457611904630272/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (778567911231488/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (887951977054208/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (135944366456832/25 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (337172764819456/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (98447059320832/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (12900471144448/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_5_c1 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (101868/125 : ℝ) * t^1 + (-2248716/125 : ℝ) * t^2 + (13430992/125 : ℝ) * t^3 + (-1161264/5 : ℝ) * t^4 + (563164/5 : ℝ) * t^5 + (5042832/25 : ℝ) * t^6 + (-3918696/25 : ℝ) * t^7 + (-2880304/25 : ℝ) * t^8 + (2531904/25 : ℝ) * t^9

theorem pC2_1_5_c1_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_5_c1 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_5_c1 t =
      (8310270808384/125 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (82040263212672/125 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (362637870985728/125 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (944394942787584/125 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (1601081716424704/125 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (1837011985629184/125 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (1429154281029632/125 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (727736247123968/125 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (220083922141184/125 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (30084635295744/125 : ℝ) * (t - (7/8 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_5_c1; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (8310270808384/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (82040263212672/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (362637870985728/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (944394942787584/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1601081716424704/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1837011985629184/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1429154281029632/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (727736247123968/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (220083922141184/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (30084635295744/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_5_c2 (t : ℝ) : ℝ :=
  (13824/125 : ℝ) * t^0 + (117312/125 : ℝ) * t^1 + (-2416256/125 : ℝ) * t^2 + (14081728/125 : ℝ) * t^3 + (-6226944/25 : ℝ) * t^4 + (3283104/25 : ℝ) * t^5 + (5560256/25 : ℝ) * t^6 + (-4646592/25 : ℝ) * t^7 + (-3399552/25 : ℝ) * t^8 + (3101184/25 : ℝ) * t^9

theorem pC2_1_5_c2_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_5_c2 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_5_c2 t =
      (5937696356864/125 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (54031242118144/125 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (221237310681088/125 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (540571518697472/125 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (878972441329664/125 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (996772139761664/125 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (792673275346944/125 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (425422684684288/125 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (138631343767552/125 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (20654497726464/125 : ℝ) * (t - (7/8 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_5_c2; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (5937696356864/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (54031242118144/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (221237310681088/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (540571518697472/125 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (878972441329664/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (996772139761664/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (792673275346944/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (425422684684288/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (138631343767552/125 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (20654497726464/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

noncomputable def pC2_1_5_c3 (t : ℝ) : ℝ :=
  (4608/125 : ℝ) * t^0 + (45312/125 : ℝ) * t^1 + (-863232/125 : ℝ) * t^2 + (4880128/125 : ℝ) * t^3 + (-2219008/25 : ℝ) * t^4 + (1279744/25 : ℝ) * t^5 + (2057216/25 : ℝ) * t^6 + (-1849856/25 : ℝ) * t^7 + (-1348096/25 : ℝ) * t^8 + (1271808/25 : ℝ) * t^9

theorem pC2_1_5_c3_nn (t : ℝ) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) : 0 ≤ pC2_1_5_c3 t := by
  have u3 : 0 ≤ t - (7/8 : ℝ) := by linarith
  have u4 : 0 ≤ (1 : ℝ) - t := by linarith
  have e : pC2_1_5_c3 t =
      (1462511003648/125 : ℝ) * (t - (7/8 : ℝ))^0 * ((1 : ℝ) - t)^9 +
      (10709007101952/125 : ℝ) * (t - (7/8 : ℝ))^1 * ((1 : ℝ) - t)^8 +
      (32725858287616/125 : ℝ) * (t - (7/8 : ℝ))^2 * ((1 : ℝ) - t)^7 +
      (10899111542784/25 : ℝ) * (t - (7/8 : ℝ))^3 * ((1 : ℝ) - t)^6 +
      (56879987294208/125 : ℝ) * (t - (7/8 : ℝ))^4 * ((1 : ℝ) - t)^5 +
      (47543786405888/125 : ℝ) * (t - (7/8 : ℝ))^5 * ((1 : ℝ) - t)^4 +
      (42820354179072/125 : ℝ) * (t - (7/8 : ℝ))^6 * ((1 : ℝ) - t)^3 +
      (34613678309376/125 : ℝ) * (t - (7/8 : ℝ))^7 * ((1 : ℝ) - t)^2 +
      (3388729196544/25 : ℝ) * (t - (7/8 : ℝ))^8 * ((1 : ℝ) - t)^1 +
      (3470333575168/125 : ℝ) * (t - (7/8 : ℝ))^9 * ((1 : ℝ) - t)^0 := by
    unfold pC2_1_5_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (1462511003648/125 : ℝ)) (pow_nonneg u3 0)) (pow_nonneg u4 9))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10709007101952/125 : ℝ)) (pow_nonneg u3 1)) (pow_nonneg u4 8)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (32725858287616/125 : ℝ)) (pow_nonneg u3 2)) (pow_nonneg u4 7)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (10899111542784/25 : ℝ)) (pow_nonneg u3 3)) (pow_nonneg u4 6)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (56879987294208/125 : ℝ)) (pow_nonneg u3 4)) (pow_nonneg u4 5)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (47543786405888/125 : ℝ)) (pow_nonneg u3 5)) (pow_nonneg u4 4)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (42820354179072/125 : ℝ)) (pow_nonneg u3 6)) (pow_nonneg u4 3)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (34613678309376/125 : ℝ)) (pow_nonneg u3 7)) (pow_nonneg u4 2)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3388729196544/25 : ℝ)) (pow_nonneg u3 8)) (pow_nonneg u4 1)))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ (3470333575168/125 : ℝ)) (pow_nonneg u3 9)) (pow_nonneg u4 0)))

theorem pC2_1_5 (v t : ℝ) (h1 : (7/8 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : (7/8 : ℝ) ≤ t) (h4 : t ≤ (1 : ℝ)) :
    0 ≤ pC2_1 v t := by
  have u1 : 0 ≤ v - (7/8 : ℝ) := by linarith
  have u2 : 0 ≤ (1 : ℝ) - v := by linarith
  have e : pC2_1 v t =
      (v - (7/8 : ℝ))^0 * ((1 : ℝ) - v)^3 * pC2_1_5_c0 t +
      (v - (7/8 : ℝ))^1 * ((1 : ℝ) - v)^2 * pC2_1_5_c1 t +
      (v - (7/8 : ℝ))^2 * ((1 : ℝ) - v)^1 * pC2_1_5_c2 t +
      (v - (7/8 : ℝ))^3 * ((1 : ℝ) - v)^0 * pC2_1_5_c3 t := by
    unfold pC2_1 pC2_1_5_c0 pC2_1_5_c1 pC2_1_5_c2 pC2_1_5_c3; ring
  rw [e]
  exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u1 0) (pow_nonneg u2 3)) (pC2_1_5_c0_nn t h3 h4))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 1) (pow_nonneg u2 2)) (pC2_1_5_c1_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 2) (pow_nonneg u2 1)) (pC2_1_5_c2_nn t h3 h4)))
      (mul_nonneg (mul_nonneg (pow_nonneg u1 3) (pow_nonneg u2 0)) (pC2_1_5_c3_nn t h3 h4)))

theorem pC2_1_pos (v t : ℝ) (h1 : (1/2 : ℝ) ≤ v) (h2 : v ≤ (1 : ℝ)) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    0 ≤ pC2_1 v t := by
  rcases le_total t (1/2 : ℝ) with h | h
  ·
    exact pC2_1_0 v t (by linarith) (by linarith) (by linarith) (by linarith)
  ·
    rcases le_total v (3/4 : ℝ) with h | h
    ·
      exact pC2_1_1 v t (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      rcases le_total t (3/4 : ℝ) with h | h
      ·
        exact pC2_1_2 v t (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        rcases le_total v (7/8 : ℝ) with h | h
        ·
          exact pC2_1_3 v t (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          rcases le_total t (7/8 : ℝ) with h | h
          ·
            exact pC2_1_4 v t (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact pC2_1_5 v t (by linarith) (by linarith) (by linarith) (by linarith)

end Ev.Cert

end

section

namespace Ev
open Ran Ran.Loc Finset

lemma log_le_pade {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x * (x + 6) / (4 * x + 6) := by
  set f : ℝ → ℝ := fun x => x * (x + 6) / (4 * x + 6) - Real.log (1 + x) with hf
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt f (4 * x^3 / ((4 * x + 6)^2 * (1 + x))) x := by
    intro x hx
    have h1 : (1:ℝ) + x ≠ 0 := by linarith
    have h2 : (4:ℝ) * x + 6 ≠ 0 := by linarith
    have a : HasDerivAt (fun x : ℝ => x * (x + 6)) (2 * x + 6) x := by
      refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const 6)).congr_deriv ?_
      simp only [id]; ring
    have b : HasDerivAt (fun x : ℝ => 4 * x + 6) 4 x := by
      refine (((hasDerivAt_id x).const_mul 4).add_const 6).congr_deriv ?_
      ring
    have c : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    refine ((a.div b h2).sub c).congr_deriv ?_
    rw [div_sub_div _ _ (pow_ne_zero 2 h2) h1, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h2) h1)
      (mul_ne_zero (pow_ne_zero 2 h2) h1)]
    ring
  have f0 : f 0 = 0 := by simp [hf]
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  have den : ∀ y : ℝ, -1 < y → 0 < (4 * y + 6)^2 * (1 + y) := by
    intro y hy
    have : (0:ℝ) < 4 * y + 6 := by linarith
    have : (0:ℝ) < 1 + y := by linarith
    positivity
  rcases le_total 0 x with h | h
  · have m : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 4 * x^3 / ((4 * x + 6)^2 * (1 + x)))
        (convex_Ici 0) ?_ ?_ ?_
      · intro y hy
        exact (hd y (by have := Set.mem_Ici.1 hy; linarith)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        exact (hd y (by have := Set.mem_Ioi.1 hy; linarith)).hasDerivWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy' : 0 < y := hy
        have := den y (by linarith)
        positivity
    have := m (Set.self_mem_Ici) (Set.mem_Ici.2 h) h
    linarith
  · have m : AntitoneOn f (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 4 * x^3 / ((4 * x + 6)^2 * (1 + x)))
        (convex_Ioc _ _) ?_ ?_ ?_
      · intro y hy
        exact (hd y hy.1).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        exact (hd y hy.1).hasDerivWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        have h2 : y^3 ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy.2.le
          nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (den y hy.1).le
    have := m ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h
    linarith

lemma le_exp_ratio {N D z : ℝ} (hN : 0 < N) (hD : 0 < D)
    (h : 0 ≤ z * (4 * N + 2 * D) * D - (N - D) * (N + 5 * D)) : N / D ≤ Real.exp z := by
  have hu : 0 < N / D := div_pos hN hD
  have h1 := log_le_pade (x := N / D - 1) (by linarith)
  rw [show (1:ℝ) + (N / D - 1) = N / D by ring] at h1
  have hden : (0:ℝ) < 4 * (N / D - 1) + 6 := by linarith
  have h2 : (N / D - 1) * (N / D - 1 + 6) / (4 * (N / D - 1) + 6) ≤ z := by
    rw [div_le_iff₀ hden]
    have e : z * (4 * (N / D - 1) + 6) - (N / D - 1) * (N / D - 1 + 6)
        = (z * (4 * N + 2 * D) * D - (N - D) * (N + 5 * D)) / D^2 := by
      have := hD.ne'
      field_simp
      ring
    have : 0 ≤ (z * (4 * N + 2 * D) * D - (N - D) * (N + 5 * D)) / D^2 := div_nonneg h (sq_nonneg D)
    linarith
  calc N / D = Real.exp (Real.log (N / D)) := (Real.exp_log hu).symm
    _ ≤ Real.exp z := Real.exp_le_exp.2 (le_trans h1 h2)

lemma le_exp_cert {N D T β t p u : ℝ} (hu : u ≤ N / D) (hN : 0 < N) (hD : 0 < D) (ht : 0 ≤ t)
    (hp : 0 ≤ p)
    (e : t * (T - β) * (4 * N + 2 * D) * D - (N - D) * (N + 5 * D) = t * p) :
    u ≤ Real.exp (t * (T - β)) :=
  le_trans hu (le_exp_ratio hN hD (by rw [e]; exact mul_nonneg ht hp))

noncomputable def Tc (m q : ℕ) (t : ℝ) : ℝ := ∑ k : Fin 6, coef m q k * bk k t

lemma Tc_eq (m q : ℕ) (t : ℝ) : Tc m q t = coef m q 0 * bk 0 t + coef m q 1 * bk 1 t
    + coef m q 2 * bk 2 t + coef m q 3 * bk 3 t + coef m q 4 * bk 4 t + coef m q 5 * bk 5 t := by
  unfold Tc; rw [Fin.sum_univ_six]; rfl

set_option maxHeartbeats 1000000 in

lemma u_le_t (s : ℝ) (hs : 0 < s) (m q : ℕ) :
    max (u1 s m q) (u2 s m q) ≤ Real.exp (sg s * (Tc m q (sg s) - beta m q)) := by
  have ht0 := sg_pos hs
  have ht1 := sg_lt hs
  set t := sg s with ht
  have ht2 : t^2 < 1 := by nlinarith
  set k : ℝ := (q:ℝ) / ((q:ℝ) + 1) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; linarith
  have ey : yy s q = 1 + k * t := rfl
  have h2t : (0:ℝ) < 2 + t := by linarith
  have eu2 : u2 s m q = (2 * u1 s m q + 2 * t * (1 + k * t) / ((m:ℝ) + 2)) / (2 + t) := rfl
  have eu1 : u1 s m q
      = ((m:ℝ) * (1 - t^2) * (1 + k * t) + 2 * (1 + t) - 2 * t * (1 + k * t)) / ((m:ℝ) + 2) := rfl
  by_cases hm0 : m = 0
  · subst hm0
    have a1 : u1 s 0 q = 1 - k * t^2 := by rw [eu1]; push_cast; ring
    have a2 : u2 s 0 q = 1 - k * t^2 / (2 + t) := by
      rw [eu2, a1]; push_cast; field_simp; ring
    by_cases hq0 : q = 0
    · subst hq0
      have k0 : k = 0 := by rw [hk]; simp
      have b0 : beta 0 0 = 0 := by simp [beta]
      have c0 : Tc 0 0 t = 0 := by
        have : coef 0 0 = 0 := by simp [coef]
        unfold Tc; rw [this]; simp
      rw [a1, a2, k0, b0, c0]; simp
    by_cases hq1 : q = 1
    · subst hq1
      have k1 : k = 1/2 := by rw [hk]; norm_num
      have hb : beta 0 1 = 94/1000 := by simp [beta]
      have hc : coef 0 1 = ![-12/125, 11/1000, 0, 0, 0, 0] := by simp [coef]
      have A : u2 s 0 1 ≤ (4 + 2 * t - t^2) / (4 + 2 * t) := by
        rw [a2, k1]; apply le_of_eq
        have : (4:ℝ) + 2 * t ≠ 0 := by linarith
        field_simp; ring
      have B : u1 s 0 1 ≤ u2 s 0 1 := by
        rw [a1, a2, k1]
        have : 1/2 * t^2 / (2 + t) ≤ 1/2 * t^2 := by
          rw [div_le_iff₀ h2t]
          nlinarith [mul_nonneg (sq_nonneg t) ht0.le, sq_nonneg t]
        linarith
      rw [max_eq_right B, hb]
      refine le_exp_cert A (by nlinarith) (by linarith) ht0.le
        (Cert.pC01_0_pos 0 t le_rfl (by norm_num) ht0.le ht1.le) ?_
      rw [Tc_eq, hc]; unfold bk Cert.pC01_0; simp; ring
    · have hq2 : (2:ℝ) ≤ q := by
        have : 2 ≤ q := by omega
        exact_mod_cast this
      have k23 : 2/3 ≤ k := by
        rw [hk, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hb : beta 0 q = 128/1000 := by simp [beta, hq0, hq1]
      have hc : coef 0 q = ![-13/100, 3/250, 0, 0, 0, 0] := by simp [coef, hq0, hq1]
      have A : u2 s 0 q ≤ (6 + 3 * t - 2 * t^2) / (6 + 3 * t) := by
        have e : (6 + 3 * t - 2 * t^2) / (6 + 3 * t) = 1 - 2/3 * t^2 / (2 + t) := by
          have : (6:ℝ) + 3 * t ≠ 0 := by linarith
          field_simp; ring
        rw [a2, e]
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k23 (sq_nonneg t)) h2t.le
        linarith
      have B : u1 s 0 q ≤ u2 s 0 q := by
        rw [a1, a2]
        have h0 : 0 ≤ k * t^2 := mul_nonneg hk0 (sq_nonneg t)
        have : k * t^2 / (2 + t) ≤ k * t^2 := by
          rw [div_le_iff₀ h2t]
          nlinarith [mul_nonneg h0 ht0.le]
        linarith
      rw [max_eq_right B, hb]
      refine le_exp_cert A (by nlinarith) (by linarith) ht0.le
        (Cert.pC0_0_pos 0 t le_rfl (by norm_num) ht0.le ht1.le) ?_
      rw [Tc_eq, hc]; unfold bk Cert.pC0_0; simp; ring
  by_cases hm1 : m = 1
  · subst hm1
    have hb : beta 1 q = 128/1000 := by simp [beta]
    have hc : coef 1 q = ![-9/50 - 17/50 * k, 0, 0, 0, 0, 0] := by simp [coef, hk]
    set N1 : ℝ := (1 - t^2) * (1 + k * t) + 2 + 2 * t - 2 * t * (1 + k * t) with hN1
    have hN : 0 < N1 := by
      have e : N1 = (1 - t^2) * (1 + k * t) + 2 * (1 - k * t^2) := by rw [hN1]; ring
      have : 0 < (1 - t^2) * (1 + k * t) := mul_pos (by linarith) (by positivity)
      have : k * t^2 ≤ 1 * t^2 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg t)
      rw [e]; linarith
    have a1 : u1 s 1 q = N1 / 3 := by rw [eu1, hN1]; push_cast; ring
    have a2 : u2 s 1 q = (2 * N1 + 2 * t * (1 + k * t)) / (3 * (2 + t)) := by
      rw [eu2, a1]; push_cast; field_simp; ring
    have hN' : 0 < 2 * N1 + 2 * t * (1 + k * t) := by
      have : 0 ≤ 2 * t * (1 + k * t) := by positivity
      linarith
    rw [hb]
    refine max_le ?_ ?_
    · refine le_exp_cert a1.le hN (by norm_num) ht0.le
        (Cert.pC1_0_pos k t hk0 hk1 ht0.le ht1.le) ?_
      rw [Tc_eq, hc, hN1]; unfold bk Cert.pC1_0; simp; ring
    · refine le_exp_cert a2.le hN' (by positivity) ht0.le
        (Cert.pC1_1_pos k t hk0 hk1 ht0.le ht1.le) ?_
      rw [Tc_eq, hc, hN1]; unfold bk Cert.pC1_1; simp; ring
  · have hm2 : (2:ℝ) ≤ m := by
      have : 2 ≤ m := by omega
      exact_mod_cast this
    set nu : ℝ := (m:ℝ) / ((m:ℝ) + 2) with hnu
    have hn1 : 1/2 ≤ nu := by
      rw [hnu, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hn2 : nu ≤ 1 := by rw [hnu, div_le_one (by positivity)]; linarith
    have hn0 : 0 ≤ nu := by linarith
    have hb : beta m q = 88/1000 := by simp [beta, hm0, hm1]
    have hc : coef m q = coefC2 nu := by simp [coef, hm0, hm1, hnu]
    set A : ℝ := 1 - nu * t^2 with hA
    set B : ℝ := (1 - t^2) * (1 + nu * t) with hB
    have hA0 : 0 < A := by
      have := mul_le_mul_of_nonneg_right hn2 (sq_nonneg t)
      rw [hA]; linarith
    have hB0 : 0 < B := mul_pos (by linarith) (by positivity)
    have UA : A ≤ Real.exp (t * (Tc m q t - beta m q)) := by
      rw [hb]
      refine le_exp_cert (N := A) (D := 1) (by rw [div_one]) hA0 one_pos ht0.le
        (Cert.pC2_0_pos nu t hn1 hn2 ht0.le ht1.le) ?_
      rw [Tc_eq, hc, hA]; unfold bk coefC2 Cert.pC2_0; simp; ring
    have UB : B ≤ Real.exp (t * (Tc m q t - beta m q)) := by
      rw [hb]
      refine le_exp_cert (N := B) (D := 1) (by rw [div_one]) hB0 one_pos ht0.le
        (Cert.pC2_1_pos nu t hn1 hn2 ht0.le ht1.le) ?_
      rw [Tc_eq, hc, hB]; unfold bk coefC2 Cert.pC2_1; simp; ring
    refine le_trans ?_ (max_le UA UB)
    have hAM : A ≤ max A B := le_max_left _ _
    have hBM : B ≤ max A B := le_max_right _ _
    set M := max A B with hM
    have hd : (m:ℝ) + 2 ≠ 0 := by positivity
    have e1 : u1 s m q = (1 - k) * A + k * B := by
      rw [eu1, hA, hB, hnu]; field_simp; ring
    have h1 : u1 s m q ≤ M := by
      rw [e1]
      have p := mul_le_mul_of_nonneg_left hAM (sub_nonneg.2 hk1)
      have r := mul_le_mul_of_nonneg_left hBM hk0
      linarith
    set C : ℝ := (2 * A + t * (1 - nu)) / (2 + t) with hC
    set D : ℝ := (2 * B + t * (1 + t) * (1 - nu)) / (2 + t) with hD
    have e2 : u2 s m q = (1 - k) * C + k * D := by
      rw [eu2, e1, hC, hD]
      have e : 2 * t * (1 + k * t) / ((m:ℝ) + 2) = t * (1 + k * t) * (1 - nu) := by
        rw [hnu]; field_simp; ring
      rw [e]; field_simp; ring
    have hCM : C ≤ M := by
      refine le_trans ?_ hAM
      rw [hC, div_le_iff₀ h2t, hA]
      have : nu * t^2 ≤ 1 * t^2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg t)
      have h3 : t * (nu * t^2) ≤ t * nu := by
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        have := mul_le_mul_of_nonneg_left ht2.le hn0
        linarith
      nlinarith
    have hDM : D ≤ M := by
      rw [hD, div_le_iff₀ h2t]
      rcases le_total (nu * (1 + t - t^2)) t with h | h
      · have e : A * (2 + t) - (2 * B + t * (1 + t) * (1 - nu)) = t * (t - nu * (1 + t - t^2)) := by
          rw [hA, hB]; ring
        have := mul_nonneg ht0.le (sub_nonneg.2 h)
        have := mul_le_mul_of_nonneg_right hAM h2t.le
        linarith
      · have e : B * (2 + t) - (2 * B + t * (1 + t) * (1 - nu))
            = (1 + t) * t * (nu * (1 + t - t^2) - t) := by
          rw [hB]; ring
        have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + t) ht0.le) (sub_nonneg.2 h)
        have := mul_le_mul_of_nonneg_right hBM h2t.le
        linarith
    have h2 : u2 s m q ≤ M := by
      rw [e2]
      have p := mul_le_mul_of_nonneg_left hCM (sub_nonneg.2 hk1)
      have r := mul_le_mul_of_nonneg_left hDM hk0
      linarith
    exact max_le h1 h2

lemma term_deriv (k : ℕ) (X : ℝ) :
    HasDerivAt (fun X : ℝ => X * (1 / (1 + 2 * X^2)) ^ (k+1))
      (1 / (1 + 2 * X^2) * bk k (1 / (1 + 2 * X^2))) X := by
  have h0 : (1:ℝ) + 2 * X^2 ≠ 0 := by positivity
  have hS : HasDerivAt (fun X : ℝ => 1 / (1 + 2 * X^2)) (-(4 * X) / (1 + 2 * X^2)^2) X := by
    have hD : HasDerivAt (fun X : ℝ => 1 + 2 * X^2) (4 * X) X := by
      refine (((hasDerivAt_pow 2 X).const_mul 2).const_add 1).congr_deriv ?_
      norm_num; ring
    simp only [one_div]
    exact hD.inv h0
  refine ((hasDerivAt_id X).mul (hS.pow (k+1))).congr_deriv ?_
  simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
  unfold bk
  set S : ℝ := 1 / (1 + 2 * X^2) with hSdef
  have e1 : -(4 * X) / (1 + 2 * X^2)^2 = -(4 * X) * S^2 := by
    rw [hSdef]; field_simp
  have e2 : 2 * X^2 * S = 1 - S := by
    rw [hSdef]; field_simp; ring
  rw [e1]
  push_cast
  rw [pow_succ S k]
  linear_combination (-(2 * ((k:ℝ) + 1) * S^k * S)) * e2

lemma GG_deriv (m q : ℕ) (X : ℝ) : HasDerivAt (GG m q)
    (1 / (1 + 2 * X^2) * (Tc m q (1 / (1 + 2 * X^2)) - beta m q)) X := by
  have h1 : HasDerivAt (fun X : ℝ => ∑ k : Fin 6, coef m q k * (X * (1 / (1 + 2 * X^2)) ^ ((k:ℕ) + 1)))
      (∑ k : Fin 6, coef m q k * (1 / (1 + 2 * X^2) * bk k (1 / (1 + 2 * X^2)))) X :=
    HasDerivAt.fun_sum fun k _ => (term_deriv k X).const_mul _
  have h2 : HasDerivAt (fun X : ℝ => beta m q * Real.arctan (Real.sqrt 2 * X) / Real.sqrt 2)
      (beta m q * (1 / (1 + 2 * X^2))) X := by
    have hr : Real.sqrt 2 ≠ 0 := by positivity
    have a := (((hasDerivAt_id X).const_mul (Real.sqrt 2)).arctan.const_mul (beta m q)).div_const (Real.sqrt 2)
    refine a.congr_deriv ?_
    have e : (Real.sqrt 2 * X)^2 = 2 * X^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp only [id]
    rw [e]
    field_simp
  refine (h1.sub h2).congr_deriv ?_
  unfold Tc
  rw [mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · ring

lemma GG_zero (m q : ℕ) : GG m q 0 = 0 := by simp [GG]

lemma GG_lim (m q : ℕ) : Filter.Tendsto (GG m q) Filter.atTop
    (nhds (-(beta m q) * Real.pi / (2 * Real.sqrt 2))) := by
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
  have hterm : ∀ k : ℕ, Filter.Tendsto (fun X : ℝ => X * (1 / (1 + 2 * X^2)) ^ (k+1))
      Filter.atTop (nhds 0) := by
    intro k
    have h := hXS.mul (hS.pow k)
    rw [zero_mul] at h
    refine h.congr fun X => ?_
    rw [pow_succ]; ring
  have h1 : Filter.Tendsto (fun X : ℝ => ∑ k : Fin 6, coef m q k * (X * (1 / (1 + 2 * X^2)) ^ ((k:ℕ) + 1)))
      Filter.atTop (nhds (∑ k : Fin 6, coef m q k * 0)) :=
    tendsto_finsetSum _ fun k _ => (hterm k).const_mul _
  have ha : Filter.Tendsto (fun X : ℝ => Real.arctan (Real.sqrt 2 * X)) Filter.atTop (nhds (Real.pi / 2)) := by
    have h := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hr : (0:ℝ) < Real.sqrt 2 := by positivity
    exact h.comp (Filter.tendsto_id.const_mul_atTop hr)
  have h2 := (ha.const_mul (beta m q)).div_const (Real.sqrt 2)
  have h := h1.sub h2
  have e : (∑ k : Fin 6, coef m q k * 0) - beta m q * (Real.pi / 2) / Real.sqrt 2
      = -(beta m q) * Real.pi / (2 * Real.sqrt 2) := by
    simp only [mul_zero, sum_const_zero]; ring
  rw [e] at h
  exact h

theorem cert_holds : ICert := by
  intro m q
  refine ⟨GG m q, fun X => 1 / (1 + 2 * X^2) * (Tc m q (1 / (1 + 2 * X^2)) - beta m q),
    GG_zero m q, ?_, fun X _ => GG_deriv m q X, GG_lim m q, ?_⟩
  · exact fun X _ => (GG_deriv m q X).continuousAt.continuousWithinAt
  · intro X hX
    have hX2 : 0 < 1 / X^2 := by positivity
    have e : sg (1 / X^2) = 1 / (1 + 2 * X^2) := by
      have := hX.ne'
      have : (1:ℝ) + 2 * X^2 ≠ 0 := by positivity
      have : (2:ℝ) + 1 / X^2 ≠ 0 := by positivity
      have : X^2 * 2 + 1 ≠ 0 := by positivity
      unfold sg; field_simp; ring
    have h := u_le_t (1 / X^2) hX2 m q
    rw [e] at h
    exact h

end Ev

end

section

namespace EvFin
open Finset

noncomputable def H (i j : ℕ) : ℝ :=
  Real.sqrt (1 - (1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1)) / 2 + 1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1))
    + Real.sqrt (1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1))))

noncomputable def W (i j : ℕ) : ℝ :=
  if i + j ≤ 1 then 0
  else if i = 1 ∧ j = 1 then 332 / 10000
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2)
    then 452 / 10000
  else 311 / 10000

noncomputable def tt (i j : ℕ) : ℝ := Real.sqrt (1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)))

lemma tt_nonneg (i j : ℕ) : 0 ≤ tt i j := Real.sqrt_nonneg _

lemma tt_sq (i j : ℕ) : tt i j ^ 2 = 1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)) :=
  Real.sq_sqrt (by positivity)

lemma H_eq (i j : ℕ) : H i j = Real.sqrt (1 + tt i j - ((i : ℝ) + j) / (2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)))) := by
  unfold H tt
  have e : 1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1)) = 1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
    rw [div_mul_div_comm, one_mul]
  rw [e]
  congr 1
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma H_comm (i j : ℕ) : H i j = H j i := by
  unfold H
  rw [add_comm (1 / ((i : ℝ) + 1)), mul_comm (1 / ((i : ℝ) + 1))]

lemma W_comm (i j : ℕ) : W i j = W j i := by
  unfold W
  exact if_congr (by omega) rfl (if_congr (by omega) rfl (if_congr (by omega) rfl rfl))

lemma W_nonneg (i j : ℕ) : 0 ≤ W i j := by
  unfold W
  split_ifs <;> norm_num

lemma W_ge {i j : ℕ} (h : 2 ≤ i + j) : 311 / 10000 ≤ W i j := by
  unfold W
  split_ifs with h1 <;> first | omega | norm_num

lemma H_le (i j : ℕ) {u c : ℝ} (hu : 0 ≤ u) (h1 : 1 ≤ u ^ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1))) (hc : 0 ≤ 1 + c)
    (h2 : 1 + u - ((i : ℝ) + j) / (2 * (((i : ℝ) + 1) * ((j : ℝ) + 1))) ≤ (1 + c) ^ 2) : H i j ≤ 1 + c := by
  have hP : (0 : ℝ) < ((i : ℝ) + 1) * ((j : ℝ) + 1) := by positivity
  have ht : tt i j ≤ u := by
    unfold tt
    rw [Real.sqrt_le_left hu, div_le_iff₀ hP]
    exact h1
  rw [H_eq, Real.sqrt_le_left hc]
  linarith

lemma le_H (i j : ℕ) {l c : ℝ} (hl : 0 ≤ l) (h1 : l ^ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ≤ 1) (hc : 0 ≤ 1 + c)
    (h2 : (1 + c) ^ 2 ≤ 1 + l - ((i : ℝ) + j) / (2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)))) : 1 + c ≤ H i j := by
  have hP : (0 : ℝ) < ((i : ℝ) + 1) * ((j : ℝ) + 1) := by positivity
  have ht : l ≤ tt i j := by
    unfold tt
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hP]
    exact h1
  rw [H_eq]
  apply Real.le_sqrt_of_sq_le
  linarith

theorem E1 (i j : ℕ) : H i j ≤ H ((i + j + 1) / 2) ((i + j) / 2) ∧ 1 ≤ H ((i + j + 1) / 2) ((i + j) / 2) := by
  set p := (i + j + 1) / 2 with hp
  set q := (i + j) / 2 with hq
  have hpq : p + q = i + j := by omega
  have hs : (p : ℝ) + q = i + j := by exact_mod_cast hpq
  set n : ℝ := (i : ℝ) + j with hn
  have hn0 : 0 ≤ n := by positivity
  have e1 : ∀ a b : ℕ, (a : ℝ) + b = n → H a b = Real.sqrt (1 + tt a b - n * tt a b ^ 2 / 2) := by
    intro a b hab
    rw [H_eq, hab, tt_sq, mul_one_div, div_div, mul_comm _ (2 : ℝ)]
  have hPle : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≤ ((p : ℝ) + 1) * ((q : ℝ) + 1) := by
    have h1 : p = q ∨ p = q + 1 := by omega
    have h2 : (i : ℤ) * j ≤ p * q := by
      have h3 : (i : ℤ) + j = p + q := by exact_mod_cast hpq.symm
      have h4 : (p : ℤ) = q ∨ (p : ℤ) = q + 1 := by exact_mod_cast h1
      have h5 : 0 ≤ ((i : ℤ) - q) * ((i : ℤ) - q - 1) := by
        rcases le_or_gt ((i : ℤ) - q) 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg h.le (by omega)
      have h6 : (j : ℤ) = p + q - i := by omega
      rcases h4 with h4 | h4
      · rw [h6, h4]
        nlinarith [mul_self_nonneg ((i : ℤ) - q)]
      · rw [h6, h4]
        nlinarith
    have h7 : (i : ℝ) * j ≤ p * q := by exact_mod_cast h2
    nlinarith
  have htt : tt p q ≤ tt i j := by
    unfold tt
    exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) hPle)
  have ht0 := tt_nonneg p q
  have htsq := tt_sq p q
  have hPpos : (0 : ℝ) < ((p : ℝ) + 1) * ((q : ℝ) + 1) := by positivity
  have htP : tt p q ^ 2 * (((p : ℝ) + 1) * ((q : ℝ) + 1)) = 1 := by
    rw [htsq]
    field_simp
  have hPge : (n + 1) * (n + 3) ≤ 4 * (((p : ℝ) + 1) * ((q : ℝ) + 1)) := by
    have h1 : p = q ∨ p = q + 1 := by omega
    rcases h1 with h | h
    · have : (p : ℝ) = q := by exact_mod_cast h
      rw [← hs, this]
      nlinarith
    · have : (p : ℝ) = q + 1 := by exact_mod_cast h
      rw [← hs, this]
      nlinarith
  have hnt : n * tt p q ≤ 2 := by
    have h1 : n ^ 2 ≤ 4 * (((p : ℝ) + 1) * ((q : ℝ) + 1)) := by nlinarith
    have h2 : (n * tt p q) ^ 2 ≤ 2 ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (tt p q))
      nlinarith
    exact le_of_sq_le_sq h2 (by norm_num)
  constructor
  · rw [e1 i j rfl, e1 p q hs]
    apply Real.sqrt_le_sqrt
    rcases eq_or_lt_of_le htt with h | h
    · rw [h]
    · have hne : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≠ ((p : ℝ) + 1) * ((q : ℝ) + 1) := by
        intro e
        unfold tt at h
        rw [e] at h
        exact lt_irrefl _ h
      have hn2 : 2 ≤ n := by
        by_contra hc
        have h3 : i + j < 2 := by
          have : ((i + j : ℕ) : ℝ) < 2 := by push_cast; rw [← hn]; linarith
          exact_mod_cast this
        have h4 : (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by omega
        rcases h4 with ⟨a, b⟩ | ⟨a, b⟩
        · exact hne (by rw [a, b])
        · exact hne (by rw [a, b]; ring)
      have htge : 2 ≤ (n + 2) * tt i j := by
        have h1 : 4 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ≤ (n + 2) ^ 2 := by
          rw [hn]
          nlinarith [sq_nonneg ((i : ℝ) - j)]
        have h2 : tt i j ^ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) = 1 := by
          rw [tt_sq]
          field_simp
        have h3 : (2 : ℝ) ^ 2 ≤ ((n + 2) * tt i j) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (tt i j))
          nlinarith
        exact le_of_sq_le_sq h3 (mul_nonneg (by linarith) (tt_nonneg _ _))
      have htge2 : 2 ≤ (n + 2) * tt p q := by
        have h1 : 4 * (((p : ℝ) + 1) * ((q : ℝ) + 1)) ≤ (n + 2) ^ 2 := by
          rw [← hs]
          nlinarith [sq_nonneg ((p : ℝ) - q)]
        have h3 : (2 : ℝ) ^ 2 ≤ ((n + 2) * tt p q) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (tt p q))
          nlinarith
        exact le_of_sq_le_sq h3 (mul_nonneg (by linarith) ht0)
      have hsum : 2 ≤ n * (tt i j + tt p q) := by
        have : 4 ≤ (n + 2) * (tt i j + tt p q) := by nlinarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 htt)]
  · rw [e1 p q hs]
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hnt ht0]

def ti : Fin 8 → ℕ := ![0, 0, 1, 1, 1, 1, 2, 2]
def tj : Fin 8 → ℕ := ![2, 3, 1, 2, 3, 4, 2, 3]
noncomputable def hu : Fin 8 → ℝ :=
  ![11537 / 100000, 6067 / 100000, 11804 / 100000, 7623 / 100000, 5051 / 100000, 3259 / 100000,
    5410 / 100000, 3940 / 100000]
noncomputable def wv : Fin 8 → ℝ :=
  ![452 / 10000, 311 / 10000, 332 / 10000, 452 / 10000, 311 / 10000, 311 / 10000, 452 / 10000, 311 / 10000]

lemma wv0 : wv 0 = 452 / 10000 := rfl
lemma wv2 : wv 2 = 332 / 10000 := rfl
lemma wv3 : wv 3 = 452 / 10000 := rfl
lemma hu2 : hu 2 = 11804 / 100000 := rfl
lemma hu3 : hu 3 = 7623 / 100000 := rfl

lemma H_hu (k : Fin 8) : H (ti k) (tj k) ≤ 1 + hu k := by
  fin_cases k
  · exact H_le 0 2 (u := 577351 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 0 3 (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 1 1 (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 1 2 (u := 408249 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 1 3 (u := 353554 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 1 4 (u := 316228 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 2 2 (u := 333334 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])
  · exact H_le 2 3 (u := 288676 / 1000000) (by norm_num) (by norm_num) (by norm_num [hu]) (by norm_num [hu])

lemma W_wv (k : Fin 8) : W (ti k) (tj k) = wv k := by
  fin_cases k <;> norm_num [W, ti, tj, wv]

lemma small_le (i j : ℕ) {u : ℝ} (hu : 0 ≤ u) (h1 : 1 ≤ u ^ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)))
    (h2 : 1 + u - ((i : ℝ) + j) / (2 * (((i : ℝ) + 1) * ((j : ℝ) + 1))) ≤ (1 + 311 / 10000) ^ 2) :
    H i j ≤ 1 + 311 / 10000 :=
  H_le i j hu h1 (by norm_num) h2

lemma classify_le (i j : ℕ) (hij : i ≤ j) (h2 : 2 ≤ i + j) :
    H i j ≤ 1 + 311 / 10000 ∨ ∃ k : Fin 8, i = ti k ∧ j = tj k := by
  by_cases hP : 16 ≤ (i + 1) * (j + 1)
  · left
    have hPr : (16 : ℝ) ≤ ((i : ℝ) + 1) * ((j : ℝ) + 1) := by exact_mod_cast hP
    have hPpos : (0 : ℝ) < ((i : ℝ) + 1) * ((j : ℝ) + 1) := by positivity
    have ht := tt_nonneg i j
    have htsq : tt i j ^ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) = 1 := by
      rw [tt_sq]
      field_simp
    have ht2 : tt i j * ((i : ℝ) + j + 2) ≥ 2 := by
      have h1 : 4 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ≤ ((i : ℝ) + j + 2) ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) - j)]
      have h3 : (2 : ℝ) ^ 2 ≤ (tt i j * ((i : ℝ) + j + 2)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (tt i j))
        nlinarith
      exact le_of_sq_le_sq h3 (mul_nonneg ht (by positivity))
    have hinv : 1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hPr
    have e : ((i : ℝ) + j) / (2 * (((i : ℝ) + 1) * ((j : ℝ) + 1))) = ((i : ℝ) + j) * tt i j ^ 2 / 2 := by
      rw [tt_sq, mul_one_div, div_div, mul_comm _ (2 : ℝ)]
    rw [H_eq, Real.sqrt_le_left (by norm_num), e]
    have h4 : tt i j - ((i : ℝ) + j) * tt i j ^ 2 / 2 ≤ tt i j ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht2 ht]
    have h5 : tt i j ^ 2 ≤ 1 / 16 := by rw [tt_sq]; exact hinv
    nlinarith
  · have hi : i ≤ 3 := by
      by_contra hc
      exact hP (le_trans (by norm_num : 16 ≤ 5 * 5) (Nat.mul_le_mul (by omega) (by omega)))
    have hj : j ≤ 14 := by
      by_contra hc
      exact hP (le_trans (by omega : 16 ≤ j + 1) (Nat.le_mul_of_pos_left _ (by omega)))
    interval_cases i <;> interval_cases j <;> (try omega) <;>
      first
      | exact Or.inr ⟨0, rfl, rfl⟩
      | exact Or.inr ⟨1, rfl, rfl⟩
      | exact Or.inr ⟨2, rfl, rfl⟩
      | exact Or.inr ⟨3, rfl, rfl⟩
      | exact Or.inr ⟨4, rfl, rfl⟩
      | exact Or.inr ⟨5, rfl, rfl⟩
      | exact Or.inr ⟨6, rfl, rfl⟩
      | exact Or.inr ⟨7, rfl, rfl⟩
      | exact Or.inl (small_le 0 4 (u := 44722 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 5 (u := 40825 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 6 (u := 37797 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 7 (u := 35356 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 8 (u := 33334 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 9 (u := 31623 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 10 (u := 30152 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 11 (u := 28868 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 12 (u := 27736 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 13 (u := 26727 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 0 14 (u := 25820 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 1 5 (u := 28868 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 1 6 (u := 26727 / 100000) (by norm_num) (by norm_num) (by norm_num))
      | exact Or.inl (small_le 2 4 (u := 25820 / 100000) (by norm_num) (by norm_num) (by norm_num))

lemma classify (i j : ℕ) (h2 : 2 ≤ i + j) :
    H i j ≤ 1 + 311 / 10000 ∨
      ∃ k : Fin 8, H i j = H (ti k) (tj k) ∧ W i j = W (ti k) (tj k) ∧ i + j = ti k + tj k ∧
        (k = 2 → i = 1 ∧ j = 1) := by
  rcases le_total i j with h | h
  · rcases classify_le i j h h2 with h' | ⟨k, a, b⟩
    · exact Or.inl h'
    · refine Or.inr ⟨k, by rw [a, b], by rw [a, b], by omega, ?_⟩
      rintro rfl
      exact ⟨a, b⟩
  · rcases classify_le j i h (by omega) with h' | ⟨k, a, b⟩
    · exact Or.inl (H_comm i j ▸ h')
    · refine Or.inr ⟨k, by rw [H_comm, a, b], by rw [W_comm, a, b], by omega, ?_⟩
      rintro rfl
      exact ⟨b, a⟩

noncomputable def bal (N : ℕ) : ℝ := H (N / 2) ((N - 1) / 2)

lemma E1_bal (i j N : ℕ) (h : i + j + 1 = N) : H i j ≤ bal N ∧ 1 ≤ bal N := by
  have := E1 i j
  unfold bal
  rw [show N / 2 = (i + j + 1) / 2 by omega, show (N - 1) / 2 = (i + j) / 2 by omega]
  exact this

lemma one_le_bal (N : ℕ) (hN : 1 ≤ N) : 1 ≤ bal N := (E1_bal (N - 1) 0 N (by omega)).2

lemma bal4 : 1 + 7621 / 100000 ≤ bal 4 :=
  le_H 2 1 (l := 408248 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal5 : 1 + 5409 / 100000 ≤ bal 5 :=
  le_H 2 2 (l := 333333 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal6 : 1 + 3939 / 100000 ≤ bal 6 :=
  le_H 3 2 (l := 288675 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal7 : 1 + 3077 / 100000 ≤ bal 7 :=
  le_H 3 3 (l := 25 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal8 : 1 + 2401 / 100000 ≤ bal 8 :=
  le_H 4 3 (l := 223606 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal9 : 1 + 1980 / 100000 ≤ bal 9 :=
  le_H 4 4 (l := 2 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma bal10 : 1 + 1615 / 100000 ≤ bal 10 :=
  le_H 5 4 (l := 182574 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def bl (N : ℕ) : ℝ :=
  match N with
  | 4 => 7621 / 100000
  | 5 => 5409 / 100000
  | 6 => 3939 / 100000
  | 7 => 3077 / 100000
  | 8 => 2401 / 100000
  | 9 => 1980 / 100000
  | 10 => 1615 / 100000
  | _ => 0

lemma bl_le (N : ℕ) (h1 : 4 ≤ N) (h2 : N ≤ 10) : 1 + bl N ≤ bal N := by
  interval_cases N
  exacts [bal4, bal5, bal6, bal7, bal8, bal9, bal10]

lemma pair (k l : Fin 8) (h : ¬ (k = 2 ∧ l = 2)) :
    hu k - wv l ≤ bl (ti k + tj k + (ti l + tj l)) ∨ hu l - wv k ≤ bl (ti k + tj k + (ti l + tj l)) := by
  fin_cases k <;> fin_cases l <;> first
    | exact absurd ⟨rfl, rfl⟩ h
    | (left; norm_num [hu, wv, bl, ti, tj]; done)
    | (right; norm_num [hu, wv, bl, ti, tj]; done)

lemma ti_tj (k : Fin 8) : 2 ≤ ti k + tj k ∧ ti k + tj k ≤ 5 := by
  fin_cases k <;> decide

theorem E4 {α : Type*} [DecidableEq α] (s : Finset α) (i j : α → ℕ) (hs : 2 ≤ s.card)
    (h1 : ∀ v ∈ s, 1 ≤ i v + j v) (hsum : ∑ v ∈ s, (i v + j v) + 2 = 2 * s.card) :
    (∃ r ∈ s, H (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ H (s.card / 2) ((s.card - 1) / 2)) ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ i a = 1 ∧ j a = 1 ∧ i b = 1 ∧ j b = 1 ∧
      ∀ v ∈ s, v ≠ a → v ≠ b → i v + j v = 1) := by
  change (∃ r ∈ s, H (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ bal s.card) ∨ _
  set Z := s.filter (fun v => 2 ≤ i v + j v) with hZ
  have hZs : Z ⊆ s := filter_subset _ _
  have hZ2 : ∀ v ∈ Z, 2 ≤ i v + j v := fun v hv => (mem_filter.1 hv).2
  have hleaf : ∀ v ∈ s, v ∉ Z → i v + j v = 1 := by
    intro v hv hvZ
    have h2 : ¬ 2 ≤ i v + j v := fun h => hvZ (mem_filter.2 ⟨hv, h⟩)
    have := h1 v hv
    omega
  have hcount : s.card + Z.card = ∑ v ∈ Z, (i v + j v) + 2 := by
    have h2 := sum_sdiff (f := fun v => i v + j v) hZs
    have h3 : ∑ v ∈ s \ Z, (i v + j v) = (s \ Z).card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun v hv => hleaf v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
    have h4 := card_sdiff_add_card_eq_card hZs
    omega
  have hW : ∀ r, ∑ v ∈ s.erase r, W (i v) (j v) = ∑ v ∈ Z.erase r, W (i v) (j v) := by
    intro r
    symm
    refine sum_subset (erase_subset_erase r hZs) fun v hv hvZ => ?_
    rw [mem_erase] at hv hvZ
    have := hleaf v hv.2 (fun h => hvZ ⟨hv.1, h⟩)
    simp [W, this]
  have hbal := one_le_bal s.card (by omega)
  have root : ∀ r ∈ s, H (i r) (j r) - ∑ v ∈ Z.erase r, W (i v) (j v) ≤ bal s.card →
      ∃ r ∈ s, H (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ bal s.card :=
    fun r hr h => ⟨r, hr, by rw [hW]; exact h⟩
  rcases Nat.lt_or_ge Z.card 2 with hz | hz
  · left
    rcases Nat.eq_zero_or_pos Z.card with hz0 | hz1
    · rw [card_eq_zero] at hz0
      obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < s.card)
      have hr1 := hleaf r hr (by simp [hz0])
      rw [hz0] at hcount
      simp at hcount
      refine root r hr ?_
      rw [hz0]
      simp only [erase_empty, sum_empty, sub_zero]
      exact (E1_bal _ _ _ (by omega)).1
    · obtain ⟨r, hr⟩ := card_eq_one.1 (by omega : Z.card = 1)
      have hrZ : r ∈ Z := by simp [hr]
      rw [hr] at hcount
      simp at hcount
      refine root r (hZs hrZ) ?_
      rw [hr]
      simp only [erase_singleton, sum_empty, sub_zero]
      exact (E1_bal _ _ _ (by omega)).1

  have sumge : ∀ r ∈ Z, ∀ c : ℝ, (∀ v ∈ Z, v ≠ r → c ≤ W (i v) (j v)) →
      ((Z.card : ℝ) - 1) * c ≤ ∑ v ∈ Z.erase r, W (i v) (j v) := by
    intro r hr c hc
    have := card_nsmul_le_sum (Z.erase r) (fun v => W (i v) (j v)) c
      (fun v hv => hc v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    rwa [card_erase_of_mem hr, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
  have done_of : ∀ r ∈ Z, H (i r) (j r) ≤ 1 + ((Z.card : ℝ) - 1) * (311 / 10000) →
      ∃ r ∈ s, H (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ bal s.card := by
    intro r hr h
    have := sumge r hr (311 / 10000) (fun v hv _ => W_ge (hZ2 v hv))
    exact root r (hZs hr) (by linarith)
  have hzr : (2 : ℝ) ≤ Z.card := by exact_mod_cast hz
  by_cases hS : ∃ r ∈ Z, H (i r) (j r) ≤ 1 + 311 / 10000
  · obtain ⟨r, hr, h⟩ := hS
    refine Or.inl (done_of r hr (h.trans ?_))
    nlinarith
  have htype : ∀ v ∈ Z, ∃ k : Fin 8, H (i v) (j v) = H (ti k) (tj k) ∧ W (i v) (j v) = W (ti k) (tj k) ∧
      i v + j v = ti k + tj k ∧ (k = 2 → i v = 1 ∧ j v = 1) := fun v hv =>
    (classify _ _ (hZ2 v hv)).resolve_left fun h => hS ⟨v, hv, h⟩
  have hHu : ∀ v ∈ Z, ∀ k, H (i v) (j v) = H (ti k) (tj k) → H (i v) (j v) ≤ 1 + hu k :=
    fun v _ k h => h ▸ H_hu k
  rcases Nat.lt_or_ge Z.card 3 with hz3 | hz3
  ·
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (by omega : Z.card = 2)
    have ha : a ∈ Z := by simp [he]
    have hb : b ∈ Z := by simp [he]
    obtain ⟨k, hHa, hWa, hna, h11a⟩ := htype a ha
    obtain ⟨l, hHb, hWb, hnb, h11b⟩ := htype b hb
    by_cases hkl : k = 2 ∧ l = 2
    · right
      refine ⟨a, hZs ha, b, hZs hb, hab, (h11a hkl.1).1, (h11a hkl.1).2, (h11b hkl.2).1, (h11b hkl.2).2,
        fun v hv h2 h3 => hleaf v hv ?_⟩
      simp [he, h2, h3]
    left
    have hN : s.card = ti k + tj k + (ti l + tj l) := by
      rw [he] at hcount
      rw [sum_pair hab, card_pair hab] at hcount
      omega
    have hk := ti_tj k
    have hl := ti_tj l
    have hb' := bl_le s.card (by omega) (by omega)
    have ea : Z.erase a = {b} := by
      rw [he, erase_insert (by simpa using hab)]
    have eb : Z.erase b = {a} := by
      rw [he, pair_comm, erase_insert (by simpa using hab.symm)]
    rcases pair k l hkl with h | h
    · refine root a (hZs ha) ?_
      rw [ea, sum_singleton, hWb, W_wv]
      have := hHu a ha k hHa
      rw [← hN] at h
      linarith
    · refine root b (hZs hb) ?_
      rw [eb, sum_singleton, hWa, W_wv]
      have := hHu b hb l hHb
      rw [← hN] at h
      linarith
  left
  by_cases hlow : ∃ r ∈ Z, H (i r) (j r) ≤ 1 + ((Z.card : ℝ) - 1) * (311 / 10000)
  · obtain ⟨r, hr, h⟩ := hlow
    exact done_of r hr h

  have hbig : ∀ v ∈ Z, ∀ k, H (i v) (j v) = H (ti k) (tj k) →
      ((Z.card : ℝ) - 1) * (311 / 10000) < hu k := by
    intro v hv k h
    have h2 := hHu v hv k h
    have h3 : ¬ H (i v) (j v) ≤ 1 + ((Z.card : ℝ) - 1) * (311 / 10000) := fun h => hlow ⟨v, hv, h⟩
    linarith [not_le.1 h3]
  have hz4 : Z.card ≤ 4 := by
    by_contra hc
    have hc' : (5 : ℝ) ≤ Z.card := by exact_mod_cast (by omega : 5 ≤ Z.card)
    obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨k, hH, -⟩ := htype r hr
    have h2 := hbig r hr k hH
    have h3 : hu k ≤ 11804 / 100000 := by fin_cases k <;> norm_num [hu]
    linarith
  have htype3 : ∀ v ∈ Z, ∃ k : Fin 8, (k = 0 ∨ k = 2 ∨ k = 3) ∧ H (i v) (j v) = H (ti k) (tj k) ∧
      W (i v) (j v) = wv k ∧ i v + j v = ti k + tj k := by
    intro v hv
    obtain ⟨k, hH, hWk, hn, -⟩ := htype v hv
    refine ⟨k, ?_, hH, by rw [hWk, W_wv], hn⟩
    have h2 := hbig v hv k hH
    have hc' : (3 : ℝ) ≤ Z.card := by exact_mod_cast hz3
    have h3 : (622 : ℝ) / 10000 < hu k := by linarith
    fin_cases k <;> first | decide | (norm_num [hu] at h3)
  have hmin : ∀ v ∈ Z, 332 / 10000 ≤ W (i v) (j v) ∧ 2 ≤ i v + j v ∧ i v + j v ≤ 3 := by
    intro v hv
    obtain ⟨k, hk, -, hWk, hn⟩ := htype3 v hv
    rw [hWk, hn]
    rcases hk with rfl | rfl | rfl <;> refine ⟨by simp only [wv0, wv2, wv3]; norm_num, by decide, by decide⟩
  have hsum2 : 2 * Z.card ≤ ∑ v ∈ Z, (i v + j v) := by
    have := card_nsmul_le_sum Z (fun v => i v + j v) 2 (fun v hv => (hmin v hv).2.1)
    rwa [smul_eq_mul, mul_comm] at this
  have hsum3 : ∑ v ∈ Z, (i v + j v) ≤ 3 * Z.card := by
    have := sum_le_card_nsmul Z (fun v => i v + j v) 3 (fun v hv => (hmin v hv).2.2)
    rwa [smul_eq_mul, mul_comm] at this
  have fin : ∀ r ∈ Z, ∀ k, H (i r) (j r) = H (ti k) (tj k) → ∀ b : ℝ, 1 + b ≤ bal s.card →
      hu k - ((Z.card : ℝ) - 1) * (332 / 10000) ≤ b →
      ∃ r ∈ s, H (i r) (j r) - ∑ v ∈ s.erase r, W (i v) (j v) ≤ bal s.card := by
    intro r hr k hH b hb h
    have h2 := sumge r hr (332 / 10000) (fun v hv _ => (hmin v hv).1)
    have h3 := hHu r hr k hH
    exact root r (hZs hr) (by linarith)
  by_cases h12 : ∃ r ∈ Z, i r + j r = 3
  · obtain ⟨r, hr, h3⟩ := h12
    have hH : H (i r) (j r) = H (ti 3) (tj 3) := by
      obtain ⟨k, hk, hH, -, hn⟩ := htype3 r hr
      rcases hk with rfl | rfl | rfl
      · have e : ti 0 + tj 0 = 2 := by decide
        omega
      · have e : ti 2 + tj 2 = 2 := by decide
        omega
      · exact hH
    have hsum4 : 2 * Z.card + 1 ≤ ∑ v ∈ Z, (i v + j v) := by
      have h4 := sum_erase_add Z (fun v => i v + j v) hr
      have h5 := card_nsmul_le_sum (Z.erase r) (fun v => i v + j v) 2
        (fun v hv => (hmin v (mem_of_mem_erase hv)).2.1)
      rw [card_erase_of_mem hr, smul_eq_mul] at h5
      omega
    have hc4 : Z.card = 3 := by
      rcases Nat.lt_or_ge Z.card 4 with h | h
      · omega
      have h2 := hbig r hr 3 hH
      have h' : (4 : ℝ) ≤ Z.card := by exact_mod_cast h
      rw [hu3] at h2
      linarith
    have hb : 1 + 2401 / 100000 ≤ bal s.card := by
      have h2 : s.card = 6 ∨ s.card = 7 ∨ s.card = 8 := by omega
      rcases h2 with h | h | h <;> rw [h]
      · exact le_trans (by norm_num) bal6
      · exact le_trans (by norm_num) bal7
      · exact bal8
    refine fin r hr 3 hH _ hb ?_
    rw [hc4, hu3]
    norm_num
  · have h02 : ∀ v ∈ Z, i v + j v = 2 ∧ ∃ k : Fin 8, H (i v) (j v) = H (ti k) (tj k) ∧ hu k ≤ 11804 / 100000 := by
      intro v hv
      obtain ⟨k, hk, hH, -, hn⟩ := htype3 v hv
      rcases hk with rfl | rfl | rfl
      · exact ⟨hn, 0, hH, by norm_num [hu]⟩
      · exact ⟨hn, 2, hH, le_of_eq hu2⟩
      · exact absurd ⟨v, hv, hn⟩ h12
    have hS2 : ∑ v ∈ Z, (i v + j v) = 2 * Z.card := by
      rw [sum_congr rfl (fun v hv => (h02 v hv).1), sum_const, smul_eq_mul, mul_comm]
    obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < Z.card)
    obtain ⟨-, k, hH, hk⟩ := h02 r hr
    rcases Nat.lt_or_ge Z.card 4 with h | h
    · have hc3 : Z.card = 3 := by omega
      have h5 : s.card = 5 := by omega
      refine fin r hr k hH _ (h5 ▸ bal5) ?_
      rw [hc3]
      norm_num
      linarith
    · have hc4 : Z.card = 4 := by omega
      have h6 : s.card = 6 := by omega
      refine fin r hr k hH _ (h6 ▸ bal6) ?_
      rw [hc4]
      norm_num
      linarith

end EvFin

namespace Ev

theorem e1_holds : IE1 := fun i j => EvFin.E1 i j

theorem fin_holds : IFin := fun _ _ s i j hs h1 hsum => EvFin.E4 s i j hs h1 hsum

end Ev

end

section

namespace EvSun
open Ran Ev Finset

lemma main (p q n : ℕ) (hn : n = 2 * p + 2 * q + 2) :
    ∃ R : Rooted n, R.Of (OMA.S_randic_energy_trees_sun.doubleSun n p q) ∧
      ∀ s : ℝ, 0 < s → ∏ v, R.hh s v = Rr s p q * PP s ^ (p + q) := by
  let pf : ℕ → ℕ := fun v =>
    if v ≤ p then 0 else if v ≤ 2 * p then v - p else if v = 2 * p + 1 then 0
    else if v ≤ 2 * p + 1 + q then 2 * p + 1 else v - q
  let df : ℕ → ℕ := fun v =>
    if v = 0 then 0 else if v ≤ p then 1 else if v ≤ 2 * p then 2 else if v = 2 * p + 1 then 1
    else if v ≤ 2 * p + 1 + q then 2 else 3
  have pflt : ∀ v, v < n → pf v < n := by
    intro v hv
    simp only [pf]
    split_ifs <;> omega
  let R : Rooted n :=
    { r := ⟨0, by omega⟩
      par := fun v => ⟨pf v.val, pflt _ v.isLt⟩
      dep := fun v => df v.val
      hlt := by
        intro v hv
        have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
        have := v.isLt
        simp only [pf, df]
        split_ifs <;> omega }
  have rv : R.r.val = 0 := rfl
  have pv : ∀ v : Fin n, (R.par v).val = pf v.val := fun _ => rfl
  have mc : ∀ u v : Fin n, v ∈ R.ch u ↔ v.val ≠ 0 ∧ pf v.val = u.val := by
    intro u v
    rw [Rooted.mem_ch]
    simp only [ne_eq, Fin.ext_iff, rv, pv]
  have key : ∀ x y : ℕ, x < n → y < n →
      ((y ≠ 0 ∧ x = pf y) ↔ (((x = 0 ∧ 1 ≤ y ∧ y ≤ p) ∨ (1 ≤ x ∧ x ≤ p ∧ y = x + p)) ∨
        ((x = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ y ∧ y ≤ 2 * p + 1 + q) ∨
          (2 * p + 1 + 1 ≤ x ∧ x ≤ 2 * p + 1 + q ∧ y = x + q)) ∨
        (x = 0 ∧ y = 2 * p + 1))) := by
    intro x y hx hy
    rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ p) ∨ (p < y ∧ y ≤ 2 * p) ∨ y = 2 * p + 1 ∨
        (2 * p + 2 ≤ y ∧ y ≤ 2 * p + 1 + q) ∨ 2 * p + 1 + q < y by omega) with h | h | h | h | h | h
    · omega
    · have e : pf y = 0 := by simp only [pf]; rw [if_pos (by omega)]
      omega
    · have e : pf y = y - p := by simp only [pf]; rw [if_neg (by omega), if_pos (by omega)]
      omega
    · have e : pf y = 0 := by
        simp only [pf]; rw [if_neg (by omega), if_neg (by omega), if_pos h]
      omega
    · have e : pf y = 2 * p + 1 := by
        simp only [pf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
    · have e : pf y = y - q := by
        simp only [pf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
  have mcE : ∀ u v : Fin n, v ∈ R.ch u ↔ (((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ p) ∨ (1 ≤ u.val ∧ u.val ≤ p ∧ v.val = u.val + p)) ∨
      ((u.val = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ v.val ∧ v.val ≤ 2 * p + 1 + q) ∨
        (2 * p + 1 + 1 ≤ u.val ∧ u.val ≤ 2 * p + 1 + q ∧ v.val = u.val + q)) ∨
      (u.val = 0 ∧ v.val = 2 * p + 1)) := by
    intro u v
    rw [mc, eq_comm (a := pf v.val)]
    exact key u.val v.val u.isLt v.isLt
  refine ⟨R, ?_, ?_⟩
  · have adj : ∀ a b : Fin n, (OMA.S_randic_energy_trees_sun.doubleSun n p q).Adj a b ↔ a.val ≠ b.val ∧
        ((((a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ p) ∨ (1 ≤ a.val ∧ a.val ≤ p ∧ b.val = a.val + p)) ∨
          ((a.val = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ b.val ∧ b.val ≤ 2 * p + 1 + q) ∨
            (2 * p + 1 + 1 ≤ a.val ∧ a.val ≤ 2 * p + 1 + q ∧ b.val = a.val + q)) ∨
          (a.val = 0 ∧ b.val = 2 * p + 1)) ∨
         (((b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ p) ∨ (1 ≤ b.val ∧ b.val ≤ p ∧ a.val = b.val + p)) ∨
          ((b.val = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ a.val ∧ a.val ≤ 2 * p + 1 + q) ∨
            (2 * p + 1 + 1 ≤ b.val ∧ b.val ≤ 2 * p + 1 + q ∧ a.val = b.val + q)) ∨
          (b.val = 0 ∧ a.val = 2 * p + 1))) := by
      intro a b
      simp only [OMA.S_randic_energy_trees_sun.doubleSun, OMA.S_randic_energy_trees_sun.sunRel,
        SimpleGraph.fromRel_adj, Fin.val_ne_iff, zero_add]
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    have k1 := key a.val b.val ha hb
    have k2 := key b.val a.val hb ha
    have e1 : (a ≠ R.r ∧ b = R.par a) ↔ (a.val ≠ 0 ∧ b.val = pf a.val) := by
      rw [ne_eq, Fin.ext_iff, Fin.ext_iff, rv, pv]
    have e2 : (b ≠ R.r ∧ a = R.par b) ↔ (b.val ≠ 0 ∧ a.val = pf b.val) := by
      rw [ne_eq, Fin.ext_iff, Fin.ext_iff, rv, pv]
    rw [adj, e1, e2, k1, k2]
    constructor
    · exact fun h => h.2.symm
    · intro h
      refine ⟨?_, h.symm⟩
      omega
  · intro s hs
    have deg_eq : ∀ v : Fin n, R.deg v = (R.ch v).card + if v.val = 0 then 0 else 1 := by
      intro v
      unfold Rooted.deg
      congr 1
      exact if_congr (by rw [Fin.ext_iff, rv]) rfl rfl
    have leaf : ∀ v : Fin n, (p < v.val ∧ v.val ≤ 2 * p) ∨ 2 * p + 1 + q < v.val →
        R.hh s v = 1 ∧ R.deg v = 1 := by
      intro v hv
      have e : R.ch v = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro c hc
        rw [mcE] at hc
        have := c.isLt
        have := v.isLt
        omega
      constructor
      · rw [Rooted.hh_eq, e]
        simp
      · rw [deg_eq, e, if_neg (by omega)]
        simp
    have P0 : (PP s) ≠ 0 := by unfold PP; positivity
    have mid : ∀ v c : Fin n, v.val ≠ 0 → R.ch v = {c} → R.hh s c = 1 → R.deg c = 1 →
        R.hh s v = PP s ∧ R.deg v = 2 := by
      intro v c h0 e h1 d1
      have d : R.deg v = 2 := by rw [deg_eq, e, if_neg h0, card_singleton]
      refine ⟨?_, d⟩
      rw [Rooted.hh_eq, e, sum_singleton, d]
      unfold Rooted.aa PP
      rw [h1, d1]
      norm_num
    have midA : ∀ v : Fin n, 1 ≤ v.val → v.val ≤ p → R.hh s v = PP s ∧ R.deg v = 2 := by
      intro v h1 h2
      let c : Fin n := ⟨v.val + p, by omega⟩
      have e : R.ch v = {c} := by
        ext w
        rw [mcE, mem_singleton, Fin.ext_iff]
        have := w.isLt
        have cv : c.val = v.val + p := rfl
        omega
      have hc := leaf c (by simp only [c]; omega)
      exact mid v c (by omega) e hc.1 hc.2
    have midB : ∀ v : Fin n, 2 * p + 2 ≤ v.val → v.val ≤ 2 * p + 1 + q → R.hh s v = PP s ∧ R.deg v = 2 := by
      intro v h1 h2
      let c : Fin n := ⟨v.val + q, by omega⟩
      have e : R.ch v = {c} := by
        ext w
        rw [mcE, mem_singleton, Fin.ext_iff]
        have := w.isLt
        have cv : c.val = v.val + q := rfl
        omega
      have hc := leaf c (by simp only [c]; omega)
      exact mid v c (by omega) e hc.1 hc.2
    have aaA : ∀ v : Fin n, R.hh s v = PP s ∧ R.deg v = 2 → R.aa s v = 1 / (2 + s) := by
      intro v h
      unfold Rooted.aa
      rw [h.1, h.2]
      unfold PP
      push_cast
      congr 1
      ring
    let b : Fin n := ⟨2 * p + 1, by omega⟩
    let fB : Fin q → Fin n := fun i => ⟨2 * p + 2 + i.val, by omega⟩
    let fA : Fin p → Fin n := fun i => ⟨1 + i.val, by omega⟩
    have injB : Function.Injective fB := fun i j h => by
      simp only [fB, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    have injA : Function.Injective fA := fun i j h => by
      simp only [fA, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    have bv : b.val = 2 * p + 1 := rfl
    have chB : R.ch b = univ.image fB := by
      ext w
      rw [mcE, mem_image, bv]
      have := w.isLt
      constructor
      · intro h
        have h' : 2 * p + 2 ≤ w.val ∧ w.val ≤ 2 * p + 1 + q := by omega
        exact ⟨⟨w.val - (2 * p + 2), by omega⟩, mem_univ _, Fin.ext (by simp only [fB]; omega)⟩
      · rintro ⟨i, -, rfl⟩
        have := i.isLt
        have e : (fB i).val = 2 * p + 2 + i.val := rfl
        omega
    have chA : R.ch R.r = insert b (univ.image fA) := by
      ext w
      rw [mcE, mem_insert, mem_image, Fin.ext_iff, rv, bv]
      have := w.isLt
      constructor
      · intro h
        have h' : w.val = 2 * p + 1 ∨ (1 ≤ w.val ∧ w.val ≤ p) := by omega
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨⟨w.val - 1, by omega⟩, mem_univ _, Fin.ext (by simp only [fA]; omega)⟩
      · rintro (h | ⟨i, -, rfl⟩)
        · omega
        · have := i.isLt
          have e : (fA i).val = 1 + i.val := rfl
          omega
    have nb : b ∉ univ.image fA := by
      rw [mem_image]
      rintro ⟨i, -, h⟩
      simp only [fA, b, Fin.ext_iff] at h
      omega
    have dB : R.deg b = q + 1 := by
      rw [deg_eq, chB, card_image_of_injective _ injB, card_univ, Fintype.card_fin,
        if_neg (by simp [b])]
    have dA : R.deg R.r = p + 1 := by
      rw [deg_eq, chA, card_insert_of_notMem nb, card_image_of_injective _ injA, card_univ,
        Fintype.card_fin, if_pos rv, add_zero]
    have hB : R.hh s b = 1 + s / ((q : ℝ) + 1) * ((q : ℝ) * (1 / (2 + s))) := by
      rw [Rooted.hh_eq, chB, sum_image (fun i _ j _ h => injB h), dB]
      rw [sum_congr rfl (g := fun _ => 1 / (2 + s)), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · push_cast
        rfl
      · intro i _
        have := i.isLt
        exact aaA _ (midB _ (by simp only [fB]; omega) (by simp only [fB]; omega))
    have hA : R.hh s R.r = 1 + s / ((p : ℝ) + 1) *
        (1 / (((q : ℝ) + 1) * R.hh s b) + (p : ℝ) * (1 / (2 + s))) := by
      rw [Rooted.hh_eq, chA, sum_insert nb, sum_image (fun i _ j _ h => injA h), dA]
      rw [sum_congr rfl (g := fun _ => 1 / (2 + s)), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · unfold Rooted.aa
        rw [dB]
        push_cast
        rfl
      · intro i _
        have := i.isLt
        exact aaA _ (midA _ (by simp only [fA]; omega) (by simp only [fA]; omega))
    have hBpos := R.hh_pos hs b
    have root : R.hh s R.r * R.hh s b = Rr s p q := by
      have e : R.hh s R.r * R.hh s b = R.hh s b + s / ((p : ℝ) + 1) *
          (1 / ((q : ℝ) + 1) + (p : ℝ) * (1 / (2 + s)) * R.hh s b) := by
        rw [hA]
        have h1 : (q : ℝ) + 1 ≠ 0 := by positivity
        have h2 := hBpos.ne'
        field_simp
      rw [e, hB]
      unfold Rr PP
      have h1 : (p : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (q : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (2 : ℝ) + s ≠ 0 := by positivity
      have h4 : (1 : ℝ) + s / 2 ≠ 0 := by positivity
      field_simp
      ring
    let f : ℕ → ℝ := fun v => if h : v < n then R.hh s ⟨v, h⟩ else 1
    have e1 : ∏ v, R.hh s v = ∏ v ∈ range n, f v := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl fun v _ => ?_
      simp only [f, v.isLt, dif_pos]
    have fv : ∀ v (h : v < n), f v = R.hh s ⟨v, h⟩ := fun v h => dif_pos h
    have hn' : n = 1 + p + p + 1 + q + q := by omega
    have r1 : ∏ x ∈ range 1, f x = R.hh s R.r := by
      rw [prod_range_one, fv 0 (by omega)]
    have r2 : ∏ x ∈ range p, f (1 + x) = PP s ^ p := by
      rw [prod_congr rfl (g := fun _ => PP s), prod_const, card_range]
      intro x hx
      rw [mem_range] at hx
      rw [fv (1 + x) (by omega)]
      exact (midA _ (by dsimp only; omega) (by dsimp only; omega)).1
    have r3 : ∏ x ∈ range p, f (1 + p + x) = 1 := by
      refine prod_eq_one fun x hx => ?_
      rw [mem_range] at hx
      rw [fv (1 + p + x) (by omega)]
      exact (leaf _ (by dsimp only; omega)).1
    have r4 : ∏ x ∈ range 1, f (1 + p + p + x) = R.hh s b := by
      rw [prod_range_one, fv (1 + p + p + 0) (by omega)]
      congr 1
      exact Fin.ext (by simp only [b]; omega)
    have r5 : ∏ x ∈ range q, f (1 + p + p + 1 + x) = PP s ^ q := by
      rw [prod_congr rfl (g := fun _ => PP s), prod_const, card_range]
      intro x hx
      rw [mem_range] at hx
      rw [fv (1 + p + p + 1 + x) (by omega)]
      exact (midB _ (by dsimp only; omega) (by dsimp only; omega)).1
    have r6 : ∏ x ∈ range q, f (1 + p + p + 1 + q + x) = 1 := by
      refine prod_eq_one fun x hx => ?_
      rw [mem_range] at hx
      rw [fv (1 + p + p + 1 + q + x) (by omega)]
      exact (leaf _ (by dsimp only; omega)).1
    have e2 : range n = range (1 + p + p + 1 + q + q) := by rw [← hn']
    rw [e1, e2, prod_range_add, prod_range_add, prod_range_add, prod_range_add, prod_range_add,
      r1, r2, r3, r4, r5, r6, pow_add, ← root]
    ring

end EvSun

namespace Ev

theorem ds_holds : IDS := by
  intro N hN
  obtain ⟨R, hR, h⟩ := EvSun.main (N / 2) ((N - 1) / 2) (2 * N) (by omega)
  refine ⟨R, hR, fun s hs => ?_⟩
  rw [h s hs, show N / 2 + (N - 1) / 2 = N - 1 by omega]
  rfl

end Ev

end

section

namespace EvP8
open Ran Ev Finset

lemma step_alg {a b Q t : ℝ} (hb : b ≠ 0) (ha : a = 1 + t / b) : a * (b * Q) = b * Q + t * Q := by
  rw [ha]
  field_simp

lemma chain (R : Rooted 8) (hle : ∀ v, (R.ch v).card ≤ 1) :
    ∃ c : ℕ → Fin 8, c 0 = R.r ∧ (∀ j, j < 7 → R.ch (c j) = {c (j + 1)}) ∧ R.ch (c 7) = ∅ ∧
      (∀ j, j < 8 → ∀ k, k < 8 → c j = c k → j = k) ∧ (∀ j, 1 ≤ j → j < 8 → c j ≠ R.r) := by
  classical
  let nx : Fin 8 → Fin 8 := fun v => if h : (R.ch v).Nonempty then h.choose else v
  let c : ℕ → Fin 8 := fun k => nx^[k] R.r
  have csucc : ∀ k, c (k + 1) = nx (c k) := fun k => Function.iterate_succ_apply' nx k R.r
  have single : ∀ v w, w ∈ R.ch v → R.ch v = {w} ∧ nx v = w := by
    intro v w hw
    have e : R.ch v = {w} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hw, fun x hx => ?_⟩
      exact card_le_one.1 (hle v) x hx w hw
    refine ⟨e, ?_⟩
    have h : (R.ch v).Nonempty := ⟨w, hw⟩
    simp only [nx, dif_pos h]
    exact card_le_one.1 (hle v) _ h.choose_spec w hw
  have reach : ∀ d v, R.dep v = d → ∃ k, c k = v ∧ ∀ j, j < k → (R.ch (c j)).Nonempty := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv
      by_cases h : v = R.r
      · exact ⟨0, h.symm, fun j hj => by omega⟩
      obtain ⟨k, hk, hne⟩ := ih (R.dep (R.par v)) (hv ▸ R.hlt v h) (R.par v) rfl
      have hm : v ∈ R.ch (c k) := by
        rw [hk, Rooted.mem_ch]
        exact ⟨h, rfl⟩
      refine ⟨k + 1, ?_, fun j hj => ?_⟩
      · rw [csucc]
        exact (single _ _ hm).2
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hne j hj
        · exact ⟨v, hm⟩
  have mono : ∀ k, (∀ j, j < k → (R.ch (c j)).Nonempty) → ∀ i j, i < j → j ≤ k → R.dep (c i) < R.dep (c j) := by
    intro k hne i j hij hjk
    have st : ∀ m, m < k → R.dep (c m) < R.dep (c (m + 1)) := by
      intro m hm
      obtain ⟨w, hw⟩ := hne m hm
      rw [csucc, (single _ _ hw).2]
      rw [Rooted.mem_ch] at hw
      have := R.hlt w hw.1
      rwa [hw.2] at this
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact (ih h (by omega)).trans (st j (by omega))
      · subst h
        exact st i (by omega)
  have reach' : ∀ v, ∃ k, c k = v ∧ ∀ j, j < k → (R.ch (c j)).Nonempty :=
    fun v => reach _ v rfl
  choose kk hkk hne using reach'
  have inj : ∀ k, (∀ j, j < k → (R.ch (c j)).Nonempty) → ∀ i j, i ≤ k → j ≤ k → c i = c j → i = j := by
    intro k h i j hi hj e
    rcases lt_trichotomy i j with l | l | l
    · have := mono k h i j l hj
      rw [e] at this
      omega
    · exact l
    · have := mono k h j i l hi
      rw [e] at this
      omega
  have lt8 : ∀ v, kk v < 8 := by
    intro v
    by_contra h
    have hi : Function.Injective (fun i : Fin 9 => c i.val) := by
      intro a b e
      have ha := a.isLt
      have hb := b.isLt
      exact Fin.ext (inj (kk v) (hne v) _ _ (by omega) (by omega) e)
    have := Fintype.card_le_of_injective _ hi
    simp at this
  let f : Fin 8 → Fin 8 := fun v => ⟨kk v, lt8 v⟩
  have finj : Function.Injective f := by
    intro a b e
    simp only [f, Fin.mk.injEq] at e
    rw [← hkk a, ← hkk b, e]
  obtain ⟨last, hlast⟩ := Finite.surjective_of_injective finj 7
  have h7 : kk last = 7 := by simpa [f, Fin.ext_iff] using hlast
  have hne7 : ∀ j, j < 7 → (R.ch (c j)).Nonempty := fun j hj => hne last j (by omega)
  refine ⟨c, rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨w, hw⟩ := hne7 j hj
    rw [csucc, (single _ _ hw).2]
    exact (single _ _ hw).1
  · rw [eq_empty_iff_forall_notMem]
    intro w hw
    have hw' := hw
    rw [Rooted.mem_ch] at hw'
    have h1 := R.hlt w hw'.1
    rw [hw'.2] at h1
    have h2 : R.dep (c (kk w)) ≤ R.dep (c 7) := by
      have := lt8 w
      rcases Nat.lt_or_ge (kk w) 7 with h | h
      · exact (mono 7 hne7 _ _ h le_rfl).le
      · rw [show kk w = 7 by omega]
    rw [hkk w] at h2
    omega
  · intro j hj k hk e
    exact inj 7 hne7 j k (by omega) (by omega) e
  · intro j h1 hj e
    have := inj 7 hne7 j 0 (by omega) (by omega) e
    omega

end EvP8

namespace Ev
open Ran Finset

theorem p8_holds : IP8 := by
  intro T _ hT hdeg
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨R, hRr, hR⟩ := mkRooted T hT r
  refine ⟨R, hR, fun s hs => ?_⟩
  have dr : R.deg R.r = 1 := by rw [← R.degree_eq hR, hRr, hr]
  have d2 : ∀ v, R.deg v ≤ 2 := fun v => R.degree_eq hR v ▸ hdeg v
  have hle : ∀ v, (R.ch v).card ≤ 1 := by
    intro v
    by_cases h : v = R.r
    · have e : R.deg v = (R.ch v).card := by simp [Rooted.deg, h]
      rw [h] at e ⊢
      omega
    · have e : R.deg v = (R.ch v).card + 1 := by simp [Rooted.deg, h]
      have := d2 v
      omega
  obtain ⟨c, c0, chc, ch7, inj, nr⟩ := EvP8.chain R hle
  have d7 : R.deg (c 7) = 1 := by
    unfold Rooted.deg
    rw [ch7, if_neg (nr 7 (by omega) (by omega))]
    simp
  have dmid : ∀ j, 1 ≤ j → j < 7 → R.deg (c j) = 2 := by
    intro j h1 h7
    unfold Rooted.deg
    rw [chc j h7, if_neg (nr j h1 (by omega)), card_singleton]
  have d0 : R.deg (c 0) = 1 := by rw [c0]; exact dr
  have e7 : R.hh s (c 7) = 1 := by
    rw [Rooted.hh_eq, ch7]
    simp
  have rec' : ∀ j, j < 7 → R.hh s (c j)
      = 1 + s / R.deg (c j) * (1 / (R.deg (c (j + 1)) * R.hh s (c (j + 1)))) := by
    intro j hj
    rw [Rooted.hh_eq, chc j hj, sum_singleton]
    rfl
  have pos : ∀ j, R.hh s (c j) ≠ 0 := fun j => (R.hh_pos hs _).ne'
  have e6 : R.hh s (c 6) = 1 + s / 2 := by
    rw [rec' 6 (by omega), dmid 6 (by omega) (by omega), d7, e7]
    norm_num
  have mid : ∀ j, 1 ≤ j → j < 6 → R.hh s (c j) = 1 + (s / 4) / R.hh s (c (j + 1)) := by
    intro j h1 h6
    rw [rec' j (by omega), dmid j h1 (by omega), dmid (j + 1) (by omega) (by omega)]
    have := pos (j + 1)
    push_cast
    field_simp
    ring
  have top : R.hh s (c 0) = 1 + (s / 2) / R.hh s (c 1) := by
    rw [rec' 0 (by omega), d0, dmid 1 (by omega) (by omega)]
    have := pos 1
    push_cast
    field_simp
  have prod8 : ∏ v, R.hh s v = R.hh s (c 0) * (R.hh s (c 1) * (R.hh s (c 2) * (R.hh s (c 3) *
      (R.hh s (c 4) * (R.hh s (c 5) * (R.hh s (c 6) * R.hh s (c 7))))))) := by
    let f : Fin 8 → Fin 8 := fun i => c i.val
    have finj : Function.Injective f := fun a b e => Fin.ext (inj _ a.isLt _ b.isLt e)
    have hb := (Finite.injective_iff_bijective).1 finj
    rw [← Fintype.prod_bijective f hb (fun i => R.hh s (c i.val)) (fun v => R.hh s v) (fun _ => rfl),
      Fin.prod_univ_eight]
    simp only [mul_assoc]
    rfl
  set h0 := R.hh s (c 0) with hh0
  set h1 := R.hh s (c 1) with hh1
  set h2 := R.hh s (c 2) with hh2
  set h3 := R.hh s (c 3) with hh3
  set h4 := R.hh s (c 4) with hh4
  set h5 := R.hh s (c 5) with hh5
  set h6 := R.hh s (c 6) with hh6
  rw [e7, mul_one] at prod8
  have m1 : h1 = 1 + (s / 4) / h2 := mid 1 (by omega) (by omega)
  have m2 : h2 = 1 + (s / 4) / h3 := mid 2 (by omega) (by omega)
  have m3 : h3 = 1 + (s / 4) / h4 := mid 3 (by omega) (by omega)
  have m4 : h4 = 1 + (s / 4) / h5 := mid 4 (by omega) (by omega)
  have m5 : h5 = 1 + (s / 4) / h6 := mid 5 (by omega) (by omega)
  have q5 : h5 * h6 = 1 + 3 * s / 4 := by
    have := EvP8.step_alg (Q := 1) (pos 6) m5
    rw [← hh6, mul_one, mul_one] at this
    rw [this, e6]
    ring
  have q4 : h4 * (h5 * h6) = 1 + s + s ^ 2 / 8 := by
    rw [EvP8.step_alg (pos 5) m4, q5, e6]
    ring
  have q3 : h3 * (h4 * (h5 * h6)) = 1 + 5 * s / 4 + 5 * s ^ 2 / 16 := by
    rw [EvP8.step_alg (pos 4) m3, q4, q5]
    ring
  have q2 : h2 * (h3 * (h4 * (h5 * h6))) = 1 + 3 * s / 2 + 9 * s ^ 2 / 16 + s ^ 3 / 32 := by
    rw [EvP8.step_alg (pos 3) m2, q3, q4]
    ring
  have q1 : h1 * (h2 * (h3 * (h4 * (h5 * h6)))) = 1 + 7 * s / 4 + 7 * s ^ 2 / 8 + 7 * s ^ 3 / 64 := by
    rw [EvP8.step_alg (pos 2) m1, q2, q3]
    ring
  have q0 : h0 * (h1 * (h2 * (h3 * (h4 * (h5 * h6))))) =
      1 + 9 * s / 4 + 13 * s ^ 2 / 8 + 25 * s ^ 3 / 64 + s ^ 4 / 64 := by
    rw [EvP8.step_alg (pos 1) top, q1, q2]
    ring
  rw [prod8, q0]
  have e : PhiDS 4 2 1 s = (1 + s) * (1 + 3 * s / 4 + s ^ 2 / 24) * (1 + s / 2) := by
    unfold PhiDS Rr PP
    have : (1 : ℝ) + s / 2 ≠ 0 := by positivity
    norm_num
    field_simp

  rw [e]
  have h3s : 0 ≤ s ^ 3 := by positivity
  nlinarith [pow_nonneg hs.le 2, pow_nonneg hs.le 4]

end Ev

end

section

namespace Ev
open Ran Finset Filter Topology Matrix

lemma cmp {ι κ : Type} [Fintype ι] [Fintype κ] (hc : Fintype.card ι = Fintype.card κ)
    (lam : ι → ℝ) (mu : κ → ℝ) (G g : ℝ → ℝ) (l : ℝ) (G0 : G 0 = 0)
    (Gc : ContinuousOn G (Set.Ici 0)) (Gd : ∀ X : ℝ, 0 < X → HasDerivAt G (g X) X)
    (Gl : Tendsto G atTop (𝓝 l))
    (h : ∀ X : ℝ, 0 < X → ∏ i, (X ^ 2 + lam i ^ 2)
      ≤ (∏ k, (X ^ 2 + mu k ^ 2)) * Real.exp (2 * g X)) :
    Real.pi * ∑ i, |lam i| ≤ Real.pi * ∑ k, |mu k| + 2 * l := by
  set F : ℝ → ℝ := fun X => ∑ k, lh (mu k) X + 2 * G X - ∑ i, lh (lam i) X with hF
  set F' : ℝ → ℝ := fun X => ∑ k, Real.log (X ^ 2 + mu k ^ 2) + 2 * g X
    - ∑ i, Real.log (X ^ 2 + lam i ^ 2) with hF'
  have fd : ∀ X, 0 < X → HasDerivAt F (F' X) X := fun X hX =>
    ((HasDerivAt.fun_sum fun k _ => lh_deriv (mu k) hX).add ((Gd X hX).const_mul 2)).sub
      (HasDerivAt.fun_sum fun i _ => lh_deriv (lam i) hX)
  have fpos : ∀ X, 0 < X → 0 ≤ F' X := by
    intro X hX
    have hl := Real.log_le_log (prod_pos fun i _ => by positivity) (h X hX)
    rw [Real.log_mul (prod_pos fun i _ => by positivity).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_prod (fun i _ => by positivity),
      Real.log_prod (fun i _ => by positivity)] at hl
    simp only [hF']
    linarith
  have fc : ContinuousOn F (Set.Ici 0) :=
    ((continuousOn_finsetSum _ fun k _ => lh_cont (mu k)).add (continuousOn_const.mul Gc)).sub
      (continuousOn_finsetSum _ fun i _ => lh_cont (lam i))
  have f0 : F 0 = 0 := by simp [hF, lh_zero, G0]
  have flim : Tendsto F atTop (𝓝 (∑ k, Real.pi * |mu k| + 2 * l - ∑ i, Real.pi * |lam i|)) := by
    have := ((tendsto_finsetSum (univ : Finset κ) fun k _ => lk_lim (mu k)).add
      (Gl.const_mul 2)).sub (tendsto_finsetSum (univ : Finset ι) fun i _ => lk_lim (lam i))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [hF, lh_eq _ hX, sum_add_distrib, sum_const, card_univ, hc]
    ring
  have mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) fc ?_ ?_
    · rw [interior_Ici]; exact fun X hX => (fd X hX).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro X hX
      rw [(fd X hX).deriv]; exact fpos X hX
  have := ge_of_tendsto flim (b := 0) (by
    filter_upwards [eventually_ge_atTop 0] with X hX
    rw [← f0]; exact mono Set.self_mem_Ici hX hX)
  rw [← mul_sum, ← mul_sum] at this
  linarith

lemma eeq (i j : ℕ) : Real.sqrt (1/((i:ℝ)+1) * (1/((j:ℝ)+1))) ≤ ee i j := by
  have hx0 : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
  have hy0 : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
  have hx1 : 1/((i:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) i; linarith
  have hy1 : 1/((j:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) j; linarith
  unfold ee
  generalize 1/((i:ℝ)+1) = x at *
  generalize 1/((j:ℝ)+1) = y at *
  have h0 : 0 ≤ 1 - (x + y)/2 + x * y := by nlinarith [mul_pos hx0 hy0]
  have key : x * y ≤ (1 - (x + y)/2 + x * y)^2 := by
    have a : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have b : (x + y)/2 ≤ 1 - (x + y)/2 + x * y := by nlinarith
    have c : x * y ≤ ((x + y)/2)^2 := by nlinarith [sq_nonneg (x - y)]
    exact c.trans (pow_le_pow_left₀ (by positivity) b 2)
  calc Real.sqrt (x * y) ≤ Real.sqrt ((1 - (x + y)/2 + x * y)^2) := Real.sqrt_le_sqrt key
    _ = _ := Real.sqrt_sq h0

lemma mu_exists (N i j : ℕ) (h : 3 ≤ N ∨ (N = 2 ∧ i + j = 1)) :
    ∃ (κ : Type) (_ : Fintype κ) (mu : κ → ℝ), Fintype.card κ = 2 * N ∧
      ∑ k, |mu k| = baseE N i j ∧
      ∀ X : ℝ, 0 < X → ∏ k, (X ^ 2 + mu k ^ 2) = (X ^ (2 * N) * PhiDS N i j (1 / X ^ 2)) ^ 2 := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases h with h3 | ⟨rfl, hij⟩
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    have he := eeq i j
    set w : ℝ := Real.sqrt (1/((i:ℝ)+1) * (1/((j:ℝ)+1))) with hw
    have w0 : 0 ≤ w := Real.sqrt_nonneg _
    have w2 : w ^ 2 = 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) := Real.sq_sqrt (by positivity)
    set P : ℝ := Real.sqrt (ee i j + w) with hP
    set Q : ℝ := Real.sqrt (ee i j - w) with hQ
    have P2 : P ^ 2 = ee i j + w := Real.sq_sqrt (by linarith)
    have Q2 : Q ^ 2 = ee i j - w := Real.sq_sqrt (by linarith)
    have QP : Q ≤ P := Real.sqrt_le_sqrt (by linarith)
    have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
    set a : ℝ := (P + Q)/2 with ha
    set b : ℝ := (P - Q)/2 with hb
    have a0 : 0 ≤ a := by rw [ha]; linarith
    have b0 : 0 ≤ b := by rw [hb]; linarith
    have s1 : a ^ 2 + b ^ 2 = ee i j := by rw [ha, hb]; linear_combination (P2 + Q2) / 2
    have s2 : a ^ 2 * b ^ 2 = 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) / 4 := by
      have : a * b = w / 2 := by rw [ha, hb]; linear_combination (P2 - Q2) / 4
      rw [← mul_pow, this, div_pow, w2]; ring
    have c2 : (Real.sqrt 2 / 2) ^ 2 = 1/2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨Fin 6 ⊕ Fin (2 * k), inferInstance,
      Sum.elim ![1, 1, a, a, b, b] (fun _ => Real.sqrt 2 / 2), ?_, ?_, ?_⟩
    · simp; ring
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Fin.sum_univ_six, Matrix.cons_val, abs_one, abs_of_nonneg a0, abs_of_nonneg b0]
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sqrt 2 / 2)]
      have : baseE (k+3) i j = 2 + (2 * (k:ℝ)) * (Real.sqrt 2 / 2) + 2 * P := by
        unfold baseE HH; rw [← hw, ← hP]; push_cast; ring
      rw [this, ha, hb]; push_cast; ring
    · intro X hX
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin]
      simp only [Fin.prod_univ_six, Matrix.cons_val, c2]
      have eP : PP (1 / X ^ 2) = (X ^ 2 + 1/2) / X ^ 2 := by
        unfold PP; field_simp
      have ePhi : X ^ (2 * (k+3)) * PhiDS (k+3) i j (1 / X ^ 2)
          = (X ^ 2 + 1) * ((X ^ 2 + a ^ 2) * (X ^ 2 + b ^ 2)) * (X ^ 2 + 1/2) ^ k := by
        have e1 : (X ^ 2 + a ^ 2) * (X ^ 2 + b ^ 2)
            = X ^ 4 + ee i j * X ^ 2 + 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) / 4 := by
          linear_combination X ^ 2 * s1 + s2
        have P0 : PP (1 / X ^ 2) ≠ 0 := by rw [eP]; positivity
        have e2 : PhiDS (k+3) i j (1 / X ^ 2) = (1 + 1 / X ^ 2)
            * (1 + ee i j * (1 / X ^ 2) + 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) / 4 * (1 / X ^ 2) ^ 2)
            * PP (1 / X ^ 2) ^ k := by
          unfold PhiDS Rr
          rw [show k + 3 - 1 = k + 2 by omega, pow_add]
          unfold ee
          field_simp
        have e3 : X ^ (2 * (k+3)) = X ^ 6 * (X ^ 2) ^ k := by
          rw [← pow_mul, ← pow_add]; ring_nf
        have hk : (X ^ 2) ^ k * PP (1 / X ^ 2) ^ k = (X ^ 2 + 1/2) ^ k := by
          rw [← mul_pow, eP]; congr 1; field_simp
        rw [e2, e3, e1, ← hk]
        field_simp
      rw [ePhi, pow_mul']
      ring
  · have hx : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    have e34 : ee i j = 3/4 := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [ee]
    have exy : 1/((i:ℝ)+1) * (1/((j:ℝ)+1)) = 1/2 := by
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    refine ⟨Fin 4, inferInstance, ![1, 1, 1/2, 1/2], by simp, ?_, ?_⟩
    · have eH : HH i j = 1/2 + Real.sqrt 2 / 2 := by
        unfold HH
        rw [e34, exy]
        have : Real.sqrt (1/2) = Real.sqrt 2 / 2 := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
          linear_combination -hr / 4
        rw [this, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        linear_combination -hr / 4
      simp only [Fin.sum_univ_four, Matrix.cons_val, abs_one]
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      unfold baseE; rw [eH]; push_cast; ring
    · intro X hX
      simp only [Fin.prod_univ_four, Matrix.cons_val]
      have eP : PP (1 / X ^ 2) = (X ^ 2 + 1/2) / X ^ 2 := by
        unfold PP; field_simp
      have P0 : (X ^ 2 + 1/2 : ℝ) ≠ 0 := by positivity
      have e34' : (1 - (1/((i:ℝ)+1) + 1/((j:ℝ)+1))/2 + 1/((i:ℝ)+1) * (1/((j:ℝ)+1))) = 3/4 := e34
      unfold PhiDS Rr
      rw [e34', exy, eP]
      norm_num
      field_simp
      ring

lemma upper {n N i j : ℕ} (hn : n = 2 * N) (h : 3 ≤ N ∨ (N = 2 ∧ i + j = 1))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (R : Rooted n) (hR : R.Of T)
    (hA : (rm T).IsHermitian) (G g : ℝ → ℝ) (l : ℝ) (G0 : G 0 = 0)
    (Gc : ContinuousOn G (Set.Ici 0)) (Gd : ∀ X : ℝ, 0 < X → HasDerivAt G (g X) X)
    (Gl : Tendsto G atTop (𝓝 l))
    (hb : ∀ X : ℝ, 0 < X → ∏ v, R.hh (1 / X ^ 2) v ≤ PhiDS N i j (1 / X ^ 2) * Real.exp (g X)) :
    Real.pi * ∑ k, |hA.eigenvalues k| ≤ Real.pi * baseE N i j + 2 * l := by
  obtain ⟨κ, _, mu, hc, hs, hp⟩ := mu_exists N i j h
  rw [← hs]
  refine cmp (by rw [Fintype.card_fin, hc, hn]) _ mu G g l G0 Gc Gd Gl (fun X hX => ?_)
  rw [← det_eig _ hA X, elim_holds n T R hR X hX, hp X hX, ← hn]
  have hs0 : (0:ℝ) < 1 / X ^ 2 := by positivity
  have h0 : 0 ≤ ∏ v, R.hh (1 / X ^ 2) v := prod_nonneg fun v _ => (R.hh_pos hs0 v).le
  have e : Real.exp (2 * g X) = Real.exp (g X) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [e, ← mul_pow, mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hX.le _) h0)
    (mul_le_mul_of_nonneg_left (hb X hX) (pow_nonneg hX.le _)) 2

lemma lower {n N i j : ℕ} (hn : n = 2 * N) (h : 3 ≤ N ∨ (N = 2 ∧ i + j = 1))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (R : Rooted n) (hR : R.Of T)
    (hA : (rm T).IsHermitian)
    (hb : ∀ X : ℝ, 0 < X → ∏ v, R.hh (1 / X ^ 2) v = PhiDS N i j (1 / X ^ 2)) :
    baseE N i j ≤ ∑ k, |hA.eigenvalues k| := by
  obtain ⟨κ, _, mu, hc, hs, hp⟩ := mu_exists N i j h
  have := cmp (by rw [Fintype.card_fin, hc, hn]) mu hA.eigenvalues (fun _ => 0) (fun _ => 0) 0 rfl
    continuousOn_const (fun X _ => hasDerivAt_const X (0:ℝ)) tendsto_const_nhds (fun X hX => by
      rw [mul_zero, Real.exp_zero, mul_one, ← det_eig _ hA X, elim_holds n T R hR X hX, hp X hX,
        ← hn, hb X hX])
  rw [← hs]
  rw [mul_zero, add_zero] at this
  exact le_of_mul_le_mul_left this Real.pi_pos

end Ev

end

section

namespace Ev
open Ran Finset

def PM {n : ℕ} (T : SimpleGraph (Fin n)) (mate : Fin n → Fin n) : Prop :=
  (∀ v, T.Adj v (mate v)) ∧ ∀ v, mate (mate v) = v

section matched
variable {n : ℕ} {T : SimpleGraph (Fin n)} {mate : Fin n → Fin n} (h : PM T mate)
  (R : Rooted n) (hR : R.Of T)
include h hR

lemma mate_cases (v : Fin n) : (v ≠ R.r ∧ mate v = R.par v) ∨ mate v ∈ R.ch v := by
  rcases (hR v (mate v)).1 (h.1 v) with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr (R.mem_ch.2 ⟨a, b.symm⟩)

lemma isU_mate (v : Fin n) : R.isU v ↔ v ≠ R.r ∧ mate v = R.par v := by
  induction hm : R.top - R.dep v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have key : R.isU v ↔ mate v ∉ R.ch v := by
      rw [R.isU_iff]
      constructor
      · intro hu hc
        have h1 := R.mem_ch.1 hc
        refine hu _ hc ((ih _ (hm ▸ R.meas hc) _ rfl).2 ⟨h1.1, ?_⟩)
        rw [h.2, h1.2]
      · intro hn c hc hu
        have h1 := (ih _ (hm ▸ R.meas hc) c rfl).1 hu
        have h2 := R.mem_ch.1 hc
        have : mate v = c := by rw [← h2.2, ← h1.2, h.2]
        exact hn (this ▸ hc)
    rw [key]
    constructor
    · intro hn
      exact (mate_cases h R hR v).resolve_right hn
    · rintro ⟨hv, he⟩ hc
      exact R.par_notMem_ch hv (he ▸ hc)

lemma mate_mem_ch {v : Fin n} (hv : v ∈ R.mset) : mate v ∈ R.ch v :=
  (mate_cases h R hR v).resolve_left fun a => R.mem_mset.1 hv ((isU_mate h R hR v).2 a)

lemma mate_isU {v : Fin n} (hv : v ∈ R.mset) : R.isU (mate v) := by
  have h1 := R.mem_ch.1 (mate_mem_ch h R hR hv)
  exact (isU_mate h R hR _).2 ⟨h1.1, by rw [h.2, h1.2]⟩

lemma r_mem : R.r ∈ R.mset := by
  rw [R.mem_mset]
  intro hu
  exact ((isU_mate h R hR _).1 hu).1 rfl

lemma uch_eq {v : Fin n} (hv : v ∈ R.mset) : R.uch v = {mate v} := by
  ext c
  rw [mem_singleton, R.mem_uch]
  constructor
  · rintro ⟨hc, hu⟩
    have h1 := (isU_mate h R hR c).1 hu
    rw [← (R.mem_ch.1 hc).2, ← h1.2, h.2]
  · rintro rfl
    exact ⟨mate_mem_ch h R hR hv, mate_isU h R hR hv⟩

lemma prod_nodes {β : Type*} [CommMonoid β] (f : Fin n → β) :
    ∏ v, f v = ∏ v ∈ R.mset, (f v * f (mate v)) := by
  classical
  have hinj : Set.InjOn mate (R.mset : Set (Fin n)) := fun a _ b _ e => by
    rw [← h.2 a, ← h.2 b, e]
  have hd : Disjoint R.mset (R.mset.image mate) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hx'
    exact R.mem_mset.1 hx (mate_isU h R hR hw)
  have hu : (univ : Finset (Fin n)) = R.mset ∪ R.mset.image mate := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rw [mem_union, mem_image]
    by_cases hx : R.isU x
    · have h1 := (isU_mate h R hR x).1 hx
      exact Or.inr ⟨mate x, h1.2 ▸ R.par_mset h1.1 hx, h.2 x⟩
    · exact Or.inl (R.mem_mset.2 hx)
  rw [hu, prod_union hd, prod_image hinj, ← prod_mul_distrib]

lemma card_nodes : n = 2 * R.mset.card := by
  have h1 := prod_nodes h R hR (β := ℕ) (fun _ => 2)
  rw [prod_const, card_univ, Fintype.card_fin, prod_const] at h1
  have e : (2:ℕ) * 2 = 2 ^ 2 := by norm_num
  rw [e, ← pow_mul] at h1
  exact Nat.pow_right_injective le_rfl h1

lemma prod_erase {β : Type*} [CommMonoid β] (f : Fin n → β) :
    ∏ v ∈ R.mset.erase R.r, f v = ∏ v ∈ R.mset, ∏ x ∈ R.gr v, f x := by
  classical
  have grspec : ∀ v ∈ R.mset, ∀ x ∈ R.gr v, x ∈ R.mset ∧ x ≠ R.r ∧
      ((R.par x = v ∧ R.par x ∈ R.mset) ∨ (R.isU (R.par x) ∧ R.par x ≠ R.r ∧ R.par (R.par x) = v)) := by
    intro v hv x hx
    rw [Rooted.gr, mem_union, mem_biUnion] at hx
    rcases hx with hx | ⟨i, hi, hx⟩
    · rw [R.mem_mch] at hx
      have a := R.mem_ch.1 hx.1
      exact ⟨R.mem_mset.2 hx.2, a.1, Or.inl ⟨a.2, a.2.symm ▸ hv⟩⟩
    · rw [R.mem_uch] at hi
      have a := R.mem_ch.1 hx
      have b := R.mem_ch.1 hi.1
      refine ⟨R.mem_mset.2 ((R.isU_iff _).1 hi.2 x hx), a.1, Or.inr ?_⟩
      rw [a.2]
      exact ⟨hi.2, b.1, b.2⟩
  have h1 : R.mset.erase R.r = R.mset.biUnion R.gr := by
    ext x
    rw [mem_erase, mem_biUnion]
    constructor
    · rintro ⟨hxr, hx⟩
      have hxch : x ∈ R.ch (R.par x) := R.mem_ch.2 ⟨hxr, rfl⟩
      by_cases hu : R.isU (R.par x)
      · have hp := ((isU_mate h R hR _).1 hu).1
        refine ⟨R.par (R.par x), R.par_mset hp hu, ?_⟩
        rw [Rooted.gr, mem_union, mem_biUnion]
        exact Or.inr ⟨R.par x, R.mem_uch.2 ⟨R.mem_ch.2 ⟨hp, rfl⟩, hu⟩, hxch⟩
      · refine ⟨R.par x, R.mem_mset.2 hu, ?_⟩
        rw [Rooted.gr, mem_union]
        exact Or.inl (R.mem_mch.2 ⟨hxch, R.mem_mset.1 hx⟩)
    · rintro ⟨v, hv, hx⟩
      have a := grspec v hv x hx
      exact ⟨a.2.1, a.1⟩
  have h3 : (R.mset : Set (Fin n)).PairwiseDisjoint R.gr := by
    intro a ha b hb hab
    refine disjoint_left.2 fun x hx hx' => hab ?_
    rcases (grspec a ha x hx).2.2 with ⟨a1, a2⟩ | ⟨a1, _, a3⟩ <;>
      rcases (grspec b hb x hx').2.2 with ⟨b1, b2⟩ | ⟨b1, _, b3⟩
    · exact a1.symm.trans b1
    · exact absurd b1 (R.mem_mset.1 a2)
    · exact absurd a1 (R.mem_mset.1 b2)
    · exact a3.symm.trans b3
  rw [h1, prod_biUnion h3]

lemma gr_root (h2 : 2 ≤ R.mset.card) : (R.gr R.r).Nonempty := by
  classical
  have hne : (R.mset.erase R.r).Nonempty := by
    rw [← card_pos, card_erase_of_mem (r_mem h R hR)]; omega
  obtain ⟨x, hx, hmin⟩ := exists_min_image _ R.dep hne
  have hx' := mem_erase.1 hx
  have hxch : x ∈ R.ch (R.par x) := R.mem_ch.2 ⟨hx'.1, rfl⟩
  have key : ∀ v ∈ R.mset, x ∈ R.gr v → R.dep v < R.dep x → (R.gr R.r).Nonempty := by
    intro v hv hg hd
    by_cases hvr : v = R.r
    · exact ⟨x, hvr ▸ hg⟩
    exact absurd (hmin v (mem_erase.2 ⟨hvr, hv⟩)) (not_le.2 hd)
  by_cases hu : R.isU (R.par x)
  · have hp := ((isU_mate h R hR _).1 hu).1
    refine key _ (R.par_mset hp hu) ?_ ((R.hlt _ hp).trans (R.hlt _ hx'.1))
    rw [Rooted.gr, mem_union, mem_biUnion]
    exact Or.inr ⟨R.par x, R.mem_uch.2 ⟨R.mem_ch.2 ⟨hp, rfl⟩, hu⟩, hxch⟩
  · refine key _ (R.mem_mset.2 hu) ?_ (R.hlt _ hx'.1)
    rw [Rooted.gr, mem_union]
    exact Or.inl (R.mem_mch.2 ⟨hxch, R.mem_mset.1 hx'.2⟩)

lemma deg_root : R.deg R.r = (R.mch R.r).card + 1 := by
  classical
  have h1 : (R.uch R.r).card + (R.mch R.r).card = (R.ch R.r).card := by
    unfold Rooted.uch Rooted.mch
    exact card_filter_add_card_filter_not _
  rw [uch_eq h R hR (r_mem h R hR), card_singleton] at h1
  unfold Rooted.deg
  rw [if_pos rfl]
  omega

lemma deg_node {v : Fin n} (hv : v ∈ R.mset) (hvr : v ≠ R.r) : R.deg v = (R.mch v).card + 2 := by
  classical
  have h1 : (R.uch v).card + (R.mch v).card = (R.ch v).card := by
    unfold Rooted.uch Rooted.mch
    exact card_filter_add_card_filter_not _
  rw [uch_eq h R hR hv, card_singleton] at h1
  unfold Rooted.deg
  rw [if_neg hvr]
  omega

lemma deg_mate {v : Fin n} (hv : v ∈ R.mset) : R.deg (mate v) = (R.ch (mate v)).card + 1 := by
  have h1 := R.mem_ch.1 (mate_mem_ch h R hR hv)
  unfold Rooted.deg
  rw [if_neg h1.1]

lemma gr_eq {v : Fin n} (hv : v ∈ R.mset) : R.gr v = R.mch v ∪ R.ch (mate v) := by
  rw [Rooted.gr, uch_eq h R hR hv, singleton_biUnion]

lemma gr_prod {β : Type*} [CommMonoid β] (f : Fin n → β) {v : Fin n} (hv : v ∈ R.mset) :
    ∏ x ∈ R.gr v, f x = (∏ j ∈ R.mch v, f j) * ∏ k ∈ R.ch (mate v), f k := by
  rw [R.prod_gr, uch_eq h R hR hv, prod_singleton]

end matched

lemma exists_U' {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (hG : G.IsTree)
    (hno : ¬ ∃ mate, PM G mate) : ∃ R : Rooted n, R.Of G ∧ R.isU R.r := by
  classical
  obtain ⟨R, _, hR⟩ := mkRooted G hG ⟨0, hn⟩
  by_cases hr : R.isU R.r
  · exact ⟨R, hR, hr⟩
  have two : ∃ v ∈ R.mset, 1 < (R.uch v).card := by
    by_contra h
    push Not at h
    have one : ∀ v ∈ R.mset, ∃ c, R.uch v = {c} := fun v hv =>
      card_eq_one.1 (le_antisymm (h v hv) (R.uch_pos hv))
    choose! pick hpick using one
    refine hno ⟨fun v => if R.isU v then R.par v else pick v, ?_, ?_⟩
    all_goals
      have hU : ∀ v, R.isU v → v ≠ R.r := fun v hu e => hr (e ▸ hu)
      have hM : ∀ v, ¬ R.isU v → R.isU (pick v) ∧ pick v ∈ R.ch v := fun v hu => by
        have : pick v ∈ R.uch v := by
          rw [hpick v (R.mem_mset.2 hu)]; exact mem_singleton_self _
        exact ⟨(R.mem_uch.1 this).2, (R.mem_uch.1 this).1⟩
      intro v
      by_cases hu : R.isU v
    · dsimp only
      rw [if_pos hu, hR]
      exact Or.inl ⟨hU v hu, rfl⟩
    · dsimp only
      rw [if_neg hu, hR]
      have a := R.mem_ch.1 (hM v hu).2
      exact Or.inr ⟨a.1, a.2.symm⟩
    · have hp : ¬ R.isU (R.par v) := R.mem_mset.1 (R.par_mset (hU v hu) hu)
      have : v ∈ R.uch (R.par v) := R.mem_uch.2 ⟨R.mem_ch.2 ⟨hU v hu, rfl⟩, hu⟩
      rw [hpick _ (R.mem_mset.2 hp), mem_singleton] at this
      simp only [if_pos hu, if_neg hp, ← this]
    · have a := hM v hu
      simp only [if_neg hu, if_pos a.1]
      exact (R.mem_ch.1 a.2).2
  obtain ⟨v, hv, h2⟩ := two
  obtain ⟨c, hc, c', hc', hcc⟩ := one_lt_card.1 h2
  rw [R.mem_uch] at hc hc'
  obtain ⟨R', hr', hR'⟩ := mkRooted G hG c
  refine ⟨R', hR', ?_⟩
  have hcv := R.mem_ch.1 hc.1
  have hc'v := R.mem_ch.1 hc'.1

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

lemma comb_U (loc : ILoc) {n : ℕ} (hn : 3 ≤ n) (R : Rooted n) (hr : R.isU R.r) :
    ∃ (m K : ℕ) (ν : Fin m → ℝ), 2 * m + K + 1 = n ∧
      ∀ s : ℝ, 0 < s → ∏ v, R.hh s v
        ≤ gg s ^ (K + 1) * PP s ^ m * Real.exp (∑ i, ν i * sg s * qq (ν i) (sg s)) := by
  classical
  refine ⟨R.mset.card, ∑ v ∈ R.mset, ((R.uch v).card - 1),
    fun j => ((R.mch (R.mset.equivFin.symm j).1).card : ℝ) / ((R.mch (R.mset.equivFin.symm j).1).card + 2), ?_, ?_⟩
  ·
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

end Ev

end

section

namespace Ev
open Ran Finset Filter Topology

lemma sum_fin {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ k : Fin S.card, f (S.equivFin.symm k).1 = ∑ x ∈ S, f x := by
  rw [← sum_coe_sort S f]; exact Equiv.sum_comp S.equivFin.symm (fun x => f x.1)

lemma prod_fin {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ k : Fin S.card, f (S.equivFin.symm k).1 = ∏ x ∈ S, f x := by
  rw [← prod_coe_sort S f]; exact Equiv.prod_comp S.equivFin.symm (fun x => f x.1)

section bound
variable {n : ℕ} {T : SimpleGraph (Fin n)} {mate : Fin n → Fin n} (h : PM T mate)
  (R : Rooted n) (hR : R.Of T)

lemma aa_pos {s : ℝ} (hs : 0 < s) {x : Fin n} (hx : x ≠ R.r) : 0 < R.aa s x := by
  have h1 : 0 < R.deg x := by simp only [Rooted.deg, if_neg hx]; omega
  have h2 : (0 : ℝ) < R.deg x := by exact_mod_cast h1
  have h3 := R.hh_pos hs x
  unfold Rooted.aa
  positivity

include h hR in

lemma node_bound (node : INode) {s : ℝ} (hs : 0 < s) {v : Fin n} (hv : v ∈ R.mset)
    (hvr : v ≠ R.r) :
    R.hh s v * R.hh s (mate v) * (1 + xe s (R.aa s v))
      ≤ PP s * max (u1 s (R.deg v - 2) (R.deg (mate v) - 1)) (u2 s (R.deg v - 2) (R.deg (mate v) - 1))
        * ∏ x ∈ R.gr v, (1 + xe s (R.aa s x)) := by
  classical
  have hw := mate_mem_ch h R hR hv
  have dv := deg_node h R hR hv hvr
  have dw := deg_mate h R hR hv
  have em : R.deg v - 2 = (R.mch v).card := by omega
  have eq : R.deg (mate v) - 1 = (R.ch (mate v)).card := by omega
  have chsum : ∑ x ∈ R.ch v, R.aa s x = (∑ x ∈ R.mch v, R.aa s x) + R.aa s (mate v) := by
    have e : ∑ x ∈ R.uch v, R.aa s x = R.aa s (mate v) := by
      rw [uch_eq h R hR hv, sum_singleton]
    rw [← e, add_comm]
    unfold Rooted.uch Rooted.mch
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have key := node s hs (R.mch v).card (R.ch (mate v)).card
    (fun k => R.aa s ((R.mch v).equivFin.symm k).1)
    (fun k => R.aa s ((R.ch (mate v)).equivFin.symm k).1)
    (fun k => aa_pos R hs (R.mem_ch.1 (R.mem_mch.1 ((R.mch v).equivFin.symm k).2).1).1)
    (fun k => aa_pos R hs (R.mem_ch.1 ((R.ch (mate v)).equivFin.symm k).2).1)
    (R.hh s (mate v)) (R.hh s v) (R.aa s v)
    (by
      rw [sum_fin (R.ch (mate v)) (R.aa s), R.hh_eq s (mate v), dw]
      push_cast; ring)
    (by
      have e : 1 / ((((R.ch (mate v)).card : ℝ) + 1) * R.hh s (mate v)) = R.aa s (mate v) := by
        unfold Rooted.aa; rw [dw]; push_cast; ring
      rw [e, sum_fin (R.mch v) (R.aa s), R.hh_eq s v, chsum, dv]
      push_cast; ring)
    (by unfold Rooted.aa; rw [dv]; push_cast; ring)
  rw [prod_fin (R.mch v) (fun x => 1 + xe s (R.aa s x)),
    prod_fin (R.ch (mate v)) (fun x => 1 + xe s (R.aa s x))] at key
  rw [em, eq, gr_prod h R hR _ hv, ← mul_assoc]
  exact key

include h hR in
lemma root_node (root : IRoot) {s : ℝ} (hs : 0 < s) :
    R.hh s R.r * R.hh s (mate R.r)
      ≤ Rr s (R.deg R.r - 1) (R.deg (mate R.r) - 1) * ∏ x ∈ R.gr R.r, (1 + xe s (R.aa s x)) := by
  classical
  have hv := r_mem h R hR
  have dv := deg_root h R hR
  have dw := deg_mate h R hR hv
  have em : R.deg R.r - 1 = (R.mch R.r).card := by omega
  have eq : R.deg (mate R.r) - 1 = (R.ch (mate R.r)).card := by omega
  have chsum : ∑ x ∈ R.ch R.r, R.aa s x = (∑ x ∈ R.mch R.r, R.aa s x) + R.aa s (mate R.r) := by
    have e : ∑ x ∈ R.uch R.r, R.aa s x = R.aa s (mate R.r) := by
      rw [uch_eq h R hR hv, sum_singleton]
    rw [← e, add_comm]
    unfold Rooted.uch Rooted.mch
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have key := root s hs (R.mch R.r).card (R.ch (mate R.r)).card
    (fun k => R.aa s ((R.mch R.r).equivFin.symm k).1)
    (fun k => R.aa s ((R.ch (mate R.r)).equivFin.symm k).1)
    (fun k => aa_pos R hs (R.mem_ch.1 (R.mem_mch.1 ((R.mch R.r).equivFin.symm k).2).1).1)
    (fun k => aa_pos R hs (R.mem_ch.1 ((R.ch (mate R.r)).equivFin.symm k).2).1)
    (R.hh s (mate R.r)) (R.hh s R.r)
    (by
      rw [sum_fin (R.ch (mate R.r)) (R.aa s), R.hh_eq s (mate R.r), dw]
      push_cast; ring)
    (by
      have e : 1 / ((((R.ch (mate R.r)).card : ℝ) + 1) * R.hh s (mate R.r)) = R.aa s (mate R.r) := by
        unfold Rooted.aa; rw [dw]; push_cast; ring
      rw [e, sum_fin (R.mch R.r) (R.aa s), R.hh_eq s R.r, chsum, dv]
      push_cast; ring)
  rw [prod_fin (R.mch R.r) (fun x => 1 + xe s (R.aa s x)),
    prod_fin (R.ch (mate R.r)) (fun x => 1 + xe s (R.aa s x))] at key
  rw [em, eq, gr_prod h R hR _ hv, ← mul_assoc]
  exact key

include h hR in

lemma prod_bound (node : INode) (root : IRoot) {s : ℝ} (hs : 0 < s) :
    ∏ v, R.hh s v ≤ PhiDS R.mset.card (R.deg R.r - 1) (R.deg (mate R.r) - 1) s
      * ∏ v ∈ R.mset.erase R.r,
          max (u1 s (R.deg v - 2) (R.deg (mate v) - 1)) (u2 s (R.deg v - 2) (R.deg (mate v) - 1)) := by
  classical
  have hr := r_mem h R hR
  set F : Fin n → ℝ := fun x => 1 + xe s (R.aa s x) with hF
  have F0 : ∀ x, 0 < F x := fun x => by
    have := xe_nonneg hs (R.aa s x)
    simp only [hF]; positivity
  set U : Fin n → ℝ := fun v =>
    max (u1 s (R.deg v - 2) (R.deg (mate v) - 1)) (u2 s (R.deg v - 2) (R.deg (mate v) - 1)) with hU
  have hle := prod_le_prod (s := R.mset.erase R.r)
    (f := fun v => R.hh s v * R.hh s (mate v) * F v) (g := fun v => PP s * U v * ∏ x ∈ R.gr v, F x)
    (fun v _ => (mul_pos (mul_pos (R.hh_pos hs _) (R.hh_pos hs _)) (F0 v)).le)
    (fun v hv => node_bound h R hR node hs (mem_erase.1 hv).2 (mem_erase.1 hv).1)
  rw [prod_mul_distrib, prod_mul_distrib (f := fun v => PP s * U v), prod_mul_distrib (f := fun _ => PP s),
    prod_const, prod_erase h R hR F, ← mul_prod_erase R.mset (fun v => ∏ x ∈ R.gr v, F x) hr,
    card_erase_of_mem hr, ← mul_assoc] at hle
  set H := ∏ v ∈ R.mset.erase R.r, (R.hh s v * R.hh s (mate v)) with hH
  set Fr := ∏ x ∈ R.gr R.r, F x with hFr
  set Tt := ∏ v ∈ R.mset.erase R.r, ∏ x ∈ R.gr v, F x with hTt
  have T0 : 0 < Tt := prod_pos fun v _ => prod_pos fun x _ => F0 x
  have hc := le_of_mul_le_mul_right hle T0
  have H0 : 0 < H := prod_pos fun v _ => mul_pos (R.hh_pos hs _) (R.hh_pos hs _)
  have hroot := root_node h R hR root hs
  have Rr0 : 0 ≤ Rr s (R.deg R.r - 1) (R.deg (mate R.r) - 1) := by
    have Fr0 : 0 < Fr := prod_pos fun x _ => F0 x
    have := lt_of_lt_of_le (mul_pos (R.hh_pos hs R.r) (R.hh_pos hs (mate R.r))) hroot
    exact (pos_of_mul_pos_left this Fr0.le).le
  rw [prod_nodes h R hR (R.hh s), ← mul_prod_erase R.mset (fun v => R.hh s v * R.hh s (mate v)) hr, ← hH]
  refine (mul_le_mul_of_nonneg_right hroot H0.le).trans ?_
  unfold PhiDS
  rw [mul_assoc, mul_assoc, mul_comm Fr H]
  exact mul_le_mul_of_nonneg_left hc Rr0

include h in

lemma energy_root (node : INode) (root : IRoot) (cert : ICert) [DecidableRel T.Adj]
    (R : Rooted n) (hR : R.Of T) (hA : (rm T).IsHermitian) (h2 : 2 ≤ R.mset.card) :
    ∑ k, |hA.eigenvalues k| ≤ baseE R.mset.card (R.deg R.r - 1) (R.deg (mate R.r) - 1)
      - (∑ v ∈ R.mset.erase R.r, beta (R.deg v - 2) (R.deg (mate v) - 1)) / Real.sqrt 2 := by
  classical
  have hr := r_mem h R hR
  have hcond : 3 ≤ R.mset.card ∨ (R.mset.card = 2 ∧ (R.deg R.r - 1) + (R.deg (mate R.r) - 1) = 1) := by
    rcases Nat.lt_or_ge R.mset.card 3 with h3 | h3
    swap
    · exact Or.inl h3
    refine Or.inr ⟨by omega, ?_⟩
    have c1 := prod_erase h R hR (β := ℕ) (fun _ => 2)
    simp only [prod_const] at c1
    rw [prod_pow_eq_pow_sum, card_erase_of_mem hr] at c1
    have c2 := Nat.pow_right_injective le_rfl c1
    have c3 : (R.gr R.r).card ≤ ∑ v ∈ R.mset, (R.gr v).card :=
      single_le_sum (f := fun v => (R.gr v).card) (fun _ _ => Nat.zero_le _) hr
    have c4 := card_pos.2 (gr_root h R hR h2)
    have c5 := gr_prod h R hR (β := ℕ) (fun _ => 2) hr
    simp only [prod_const] at c5
    rw [← pow_add] at c5
    have c6 := Nat.pow_right_injective le_rfl c5
    have dv := deg_root h R hR
    have dw := deg_mate h R hR hr
    omega
  choose Gf gf G0 Gc Gd Gl Gb using cert
  set m : Fin n → ℕ := fun v => R.deg v - 2 with hm
  set q : Fin n → ℕ := fun v => R.deg (mate v) - 1 with hq
  set S := R.mset.erase R.r with hS
  have key := upper (n := n) (card_nodes h R hR) hcond T R hR hA
    (fun X => ∑ v ∈ S, Gf (m v) (q v) X) (fun X => ∑ v ∈ S, gf (m v) (q v) X)
    (∑ v ∈ S, -(beta (m v) (q v)) * Real.pi / (2 * Real.sqrt 2))
    (sum_eq_zero fun v _ => G0 _ _)
    (continuousOn_finsetSum _ fun v _ => Gc _ _)
    (fun X hX => HasDerivAt.fun_sum fun v _ => Gd _ _ X hX)
    (tendsto_finsetSum _ fun v _ => Gl _ _)
    (fun X hX => by
      have hs : (0:ℝ) < 1 / X ^ 2 := by positivity
      have h1 := prod_bound h R hR node root hs
      have h0 : 0 < ∏ v, R.hh (1 / X ^ 2) v := prod_pos fun v _ => R.hh_pos hs v
      have U0 : ∀ v ∈ S, 0 ≤ max (u1 (1 / X ^ 2) (m v) (q v)) (u2 (1 / X ^ 2) (m v) (q v)) := by
        intro v hv
        have hv' := mem_erase.1 hv
        have h2 := node_bound h R hR node hs hv'.2 hv'.1
        have F0 : ∀ x, 0 < 1 + xe (1 / X ^ 2) (R.aa (1 / X ^ 2) x) := fun x => by
          have := xe_nonneg hs (R.aa (1 / X ^ 2) x); positivity
        have h3 := lt_of_lt_of_le (mul_pos (mul_pos (R.hh_pos hs v) (R.hh_pos hs (mate v))) (F0 v)) h2
        have h4 := pos_of_mul_pos_left h3 (prod_nonneg fun x _ => (F0 x).le)
        have P0 : 0 ≤ PP (1 / X ^ 2) := by unfold PP; positivity
        exact (pos_of_mul_pos_right h4 P0).le
      have Phi0 : 0 ≤ PhiDS R.mset.card (R.deg R.r - 1) (R.deg (mate R.r) - 1) (1 / X ^ 2) :=
        (pos_of_mul_pos_left (lt_of_lt_of_le h0 h1) (prod_nonneg U0)).le
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ Phi0)
      rw [Real.exp_sum]
      exact prod_le_prod U0 fun v _ => Gb _ _ X hX)
  have e : ∑ v ∈ S, -(beta (m v) (q v)) * Real.pi / (2 * Real.sqrt 2)
      = -(Real.pi * ((∑ v ∈ S, beta (m v) (q v)) / Real.sqrt 2)) / 2 := by
    rw [← sum_div, ← sum_mul, sum_neg_distrib]; ring
  rw [e] at key
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  refine key.trans (le_of_eq ?_)
  ring

end bound

lemma W_comm (i j : ℕ) : W i j = W j i := by
  unfold W
  rw [add_comm j i]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma W_le (m q : ℕ) : W (m+1) q ≤ beta m q / (2 * Real.sqrt 2) := by
  have s0 : 0 < Real.sqrt 2 := by positivity
  have s1 : Real.sqrt 2 ≤ 14143/10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [le_div_iff₀ (by positivity)]
  unfold W beta
  by_cases hm : m = 0
  · subst hm
    rcases q with _ | _ | _ | q
    · norm_num
    · norm_num; linarith
    · norm_num; linarith
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega),
        if_neg (by omega)]
      linarith
  rw [if_neg hm, if_neg (show ¬ m + 1 + q ≤ 1 by omega), if_neg (show ¬ (m + 1 = 1 ∧ q = 1) by omega)]
  by_cases h1 : m = 1
  · rw [if_pos h1]
    split <;> linarith
  rw [if_neg h1, if_neg (by omega)]
  linarith

open Classical in
theorem h2_of (node : INode) (root : IRoot) (cert : ICert) (e1 : IE1) (fin : IFin) (p8 : IP8)
    (ds : IDS) : OMA.R_randic_energy_trees_sun_R1.H2 := by
  intro n hn he T hT _
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := by
    obtain ⟨t, ht⟩ := he
    exact ⟨t, by omega⟩
  have N2 : 2 ≤ N := by omega
  rw [show (2 * N - 2 + 3) / 4 = N / 2 by omega, show (2 * N - 2) / 4 = (N - 1) / 2 by omega]
  set D := OMA.S_randic_energy_trees_sun.doubleSun (2 * N) (N / 2) ((N - 1) / 2) with hD
  have hA : (rm T).IsHermitian := OMA.R_randic_energy_trees_sun_R1.rm_herm T
  have hB : (rm D).IsHermitian := OMA.R_randic_energy_trees_sun_R1.rm_herm D
  have hE : OMA.S_randic_energy_trees_sun.randicEnergy T = ((rm T).charpoly.roots.map fun x => |x|).sum := by
    unfold OMA.S_randic_energy_trees_sun.randicEnergy rm
    congr!
  have hS : OMA.S_randic_energy_trees_sun.randicEnergy D = ((rm D).charpoly.roots.map fun x => |x|).sum := by
    unfold OMA.S_randic_energy_trees_sun.randicEnergy rm
    congr!
  rw [hE, hS, OMA.R_randic_energy_trees_sun_R1.energy_eq hA,
    OMA.R_randic_energy_trees_sun_R1.energy_eq hB]
  have bal : 3 ≤ N ∨ (N = 2 ∧ N / 2 + (N - 1) / 2 = 1) := by omega
  have low : baseE N (N / 2) ((N - 1) / 2) ≤ ∑ k, |hB.eigenvalues k| := by
    obtain ⟨R, hR, hb⟩ := ds N N2
    exact lower rfl bal D R (hD ▸ hR) hB (fun X hX => hb _ (by positivity))
  refine le_trans ?_ low
  by_cases hpm : ∃ mate, PM T mate
  swap
  ·
    obtain ⟨R, hR, hr⟩ := exists_U' (by omega : 0 < 2 * N) T hT hpm
    obtain ⟨m, K, ν, hmK, hb⟩ := comb_U Ran.loc (by omega : 3 ≤ 2 * N) R hr
    have up := energy_bound hmK hA.eigenvalues ν (fun X hX => by
      rw [← det_eig _ hA X, elim_holds (2 * N) T R hR X hX]
      have hs : (0 : ℝ) < 1 / X ^ 2 := by positivity
      have h0 : 0 ≤ ∏ v, R.hh (1 / X ^ 2) v := prod_nonneg fun v _ => (R.hh_pos hs v).le
      exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hX.le _) h0)
        (mul_le_mul_of_nonneg_left (hb _ hs) (pow_nonneg hX.le _)) 2)
    refine up.trans ?_
    have H1 : 1 ≤ HH (N / 2) ((N - 1) / 2) := by
      have := (e1 (N - 1) 0).2
      rwa [show (N - 1 + 0 + 1) / 2 = N / 2 by omega, show (N - 1 + 0) / 2 = (N - 1) / 2 by omega] at this
    have K1 : 1 ≤ K := by omega
    have K1r : (1 : ℝ) ≤ K := by exact_mod_cast K1
    have em : (2 : ℝ) * m = 2 * N - K - 1 := by
      have : ((2 * m + K + 1 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by rw [hmK]
      push_cast at this
      linarith
    have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have s43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    unfold baseE
    rw [em]
    nlinarith [mul_nonneg (sub_nonneg.2 K1r) (sub_nonneg.2 s43)]
  · obtain ⟨mate, h⟩ := hpm
    obtain ⟨R0, _, hR0⟩ := mkRooted T hT ⟨0, by omega⟩
    have card0 : R0.mset.card = N := by
      have := card_nodes h R0 hR0; omega
    set i : Fin (2 * N) → ℕ := fun v => T.degree v - 1 with hi
    set j : Fin (2 * N) → ℕ := fun v => T.degree (mate v) - 1 with hj
    have dpos : ∀ v, 1 ≤ T.degree v := fun v =>
      OMA.R_randic_energy_trees_sun_R1.conn_deg (by omega) hT.connected v
    have dsum : ∑ v ∈ R0.mset, (T.degree v + T.degree (mate v)) = 4 * N - 2 := by
      have h1 := prod_nodes h R0 hR0 (β := ℕ) (fun v => 2 ^ T.degree v)
      simp only [← pow_add] at h1
      rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum] at h1
      have h2 := Nat.pow_right_injective le_rfl h1
      rw [T.sum_degrees_eq_twice_card_edges] at h2
      have h3 := hT.card_edgeFinset
      rw [Fintype.card_fin] at h3
      omega
    have esum : (∑ v ∈ R0.mset, (i v + j v)) + 2 = 2 * R0.mset.card := by
      have e : ∑ v ∈ R0.mset, (T.degree v + T.degree (mate v)) = (∑ v ∈ R0.mset, (i v + j v)) + 2 * N := by
        have : ∀ v ∈ R0.mset, T.degree v + T.degree (mate v) = (i v + j v) + 2 := fun v _ => by
          have := dpos v
          have := dpos (mate v)
          simp only [hi, hj]; omega
        rw [sum_congr rfl this, sum_add_distrib, sum_const, card0, smul_eq_mul, mul_comm N]
      omega
    have ij1 : ∀ v ∈ R0.mset, 1 ≤ i v + j v := by
      intro v _
      obtain ⟨R, rfl, hR⟩ := mkRooted T hT v
      have hc := card_nodes h R hR
      have hr := r_mem h R hR
      have h1 := card_pos.2 (gr_root h R hR (by omega))
      have c5 := gr_prod h R hR (β := ℕ) (fun _ => 2) hr
      simp only [prod_const] at c5
      rw [← pow_add] at c5
      have c6 := Nat.pow_right_injective le_rfl c5
      have dv := deg_root h R hR
      have dw := deg_mate h R hR hr
      simp only [hi, hj]
      rw [R.degree_eq hR, R.degree_eq hR]
      omega
    have pairs : ∀ x, x ∈ R0.mset ∨ mate x ∈ R0.mset := by
      intro x
      by_cases hx : R0.isU x
      · have h1 := (isU_mate h R0 hR0 x).1 hx
        exact Or.inr (h1.2 ▸ R0.par_mset h1.1 hx)
      · exact Or.inl (R0.mem_mset.2 hx)
    rcases fin (Fin (2 * N)) R0.mset i j (by omega) ij1 esum with ⟨r, hr, hf⟩ | ⟨a, ha, b, hb, hab, ia, ja, ib, jb, hrest⟩
    ·
      obtain ⟨R, rfl, hR⟩ := mkRooted T hT r
      have cardR : R.mset.card = N := by
        have := card_nodes h R hR; omega
      have up := energy_root h node root cert R hR hA (by omega)
      rw [cardR] at up
      rw [card0] at hf
      have eiR : R.deg R.r - 1 = i R.r := by simp only [hi]; rw [R.degree_eq hR]
      have ejR : R.deg (mate R.r) - 1 = j R.r := by simp only [hj]; rw [R.degree_eq hR]
      rw [eiR, ejR] at up
      set φ : Fin (2 * N) → Fin (2 * N) := fun v => if v ∈ R.mset then v else mate v with hφ
      have notboth : ∀ v ∈ R0.mset, mate v ∉ R0.mset := fun v hv hm =>
        R0.mem_mset.1 hm (mate_isU h R0 hR0 hv)
      have mateR : ∀ v, v ∉ R.mset → mate v ∈ R.mset := by
        intro v hv
        have hu : R.isU v := by rwa [R.mem_mset, not_not] at hv
        have h1 := (isU_mate h R hR v).1 hu
        exact h1.2 ▸ R.par_mset h1.1 hu
      have Wsum : ∑ v ∈ R0.mset.erase R.r, W (i v) (j v) = ∑ v ∈ R.mset.erase R.r, W (i v) (j v) := by
        refine sum_bij (fun v _ => φ v) ?_ ?_ ?_ ?_
        · intro v hv
          have hv' := mem_erase.1 hv
          simp only [hφ]
          split
          · rename_i hm
            exact mem_erase.2 ⟨hv'.1, hm⟩
          · rename_i hm
            refine mem_erase.2 ⟨fun e => ?_, mateR v hm⟩
            have : v = mate R.r := by rw [← e, h.2]
            exact notboth R.r hr (this ▸ hv'.2)
        · intro a ha b hb e
          have ha' := (mem_erase.1 ha).2
          have hb' := (mem_erase.1 hb).2
          simp only [hφ] at e
          split at e <;> split at e
          · exact e
          · rw [e] at ha'; exact absurd ha' (notboth b hb')
          · rw [← e] at hb'; exact absurd hb' (notboth a ha')
          · rw [← h.2 a, ← h.2 b, e]
        · intro w hw
          have hw' := mem_erase.1 hw
          rcases pairs w with hp | hp
          · refine ⟨w, mem_erase.2 ⟨hw'.1, hp⟩, ?_⟩
            simp only [hφ, if_pos hw'.2]
          · have hwr : mate w ≠ R.r := fun e => by
              have : w = mate R.r := by rw [← e, h.2]
              exact R.mem_mset.1 hw'.2 (this ▸ mate_isU h R hR (r_mem h R hR))
            refine ⟨mate w, mem_erase.2 ⟨hwr, hp⟩, ?_⟩
            have : mate w ∉ R.mset := fun hm => R.mem_mset.1 hm (mate_isU h R hR hw'.2)
            simp only [hφ, if_neg this, h.2]
        · intro v _
          simp only [hφ]
          split
          · rfl
          · have e1 : i (mate v) = j v := rfl
            have e2 : j (mate v) = i v := by
              show T.degree (mate (mate v)) - 1 = T.degree v - 1
              rw [h.2]
            rw [e1, e2, W_comm]
      have Wb : ∑ v ∈ R.mset.erase R.r, W (i v) (j v)
          ≤ (∑ v ∈ R.mset.erase R.r, beta (R.deg v - 2) (R.deg (mate v) - 1)) / (2 * Real.sqrt 2) := by
        rw [sum_div]
        refine sum_le_sum fun v hv => ?_
        have hv' := mem_erase.1 hv
        have dv := deg_node h R hR hv'.2 hv'.1
        have e1 : i v = (R.deg v - 2) + 1 := by
          simp only [hi]; rw [R.degree_eq hR]; omega
        have e2 : j v = R.deg (mate v) - 1 := by simp only [hj]; rw [R.degree_eq hR]
        rw [e1, e2]
        exact W_le _ _
      rw [Wsum] at hf
      have e3 : (∑ v ∈ R.mset.erase R.r, beta (R.deg v - 2) (R.deg (mate v) - 1)) / (2 * Real.sqrt 2)
          = (∑ v ∈ R.mset.erase R.r, beta (R.deg v - 2) (R.deg (mate v) - 1)) / Real.sqrt 2 / 2 := by
        ring
      rw [e3] at Wb
      refine up.trans ?_
      unfold baseE
      linarith
    ·
      have N4 : N = 4 := by
        have hb' : b ∈ R0.mset.erase a := mem_erase.2 ⟨hab.symm, hb⟩
        have h1 := add_sum_erase R0.mset (fun v => i v + j v) ha
        have h2 := add_sum_erase (R0.mset.erase a) (fun v => i v + j v) hb'
        have h3 : ∑ v ∈ (R0.mset.erase a).erase b, (i v + j v) = ∑ v ∈ (R0.mset.erase a).erase b, 1 :=
          sum_congr rfl fun v hv => by
            have hv1 := mem_erase.1 hv
            have hv2 := mem_erase.1 hv1.2
            exact hrest v hv2.2 hv2.1 hv1.1
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hb', card_erase_of_mem ha, card0] at h3
        rw [card0] at esum
        omega
      have deg2 : ∀ v, T.degree v ≤ 2 := by
        have key : ∀ v ∈ R0.mset, T.degree v ≤ 2 ∧ T.degree (mate v) ≤ 2 := by
          intro v hv
          have h1 := dpos v
          have h2 := dpos (mate v)
          have hs : (i v = 1 ∧ j v = 1) ∨ i v + j v = 1 := by
            by_cases ea : v = a
            · exact Or.inl (ea ▸ ⟨ia, ja⟩)
            by_cases eb : v = b
            · exact Or.inl (eb ▸ ⟨ib, jb⟩)
            exact Or.inr (hrest v hv ea eb)
          simp only [hi, hj] at hs
          omega
        intro v
        rcases pairs v with hp | hp
        · exact (key v hp).1
        · have := (key _ hp).2
          rwa [h.2] at this
      subst N4
      obtain ⟨R, hR, hb8⟩ := p8 T hT deg2
      have key := upper (n := 2 * 4) (N := 4) (i := 2) (j := 1) rfl (Or.inl (by norm_num)) T R hR hA
        (fun _ => 0) (fun _ => 0) 0 rfl continuousOn_const (fun X _ => hasDerivAt_const X (0:ℝ))
        tendsto_const_nhds (fun X hX => by
          rw [Real.exp_zero, mul_one]
          exact hb8 _ (by positivity))
      rw [mul_zero, add_zero] at key
      exact le_of_mul_le_mul_left key Real.pi_pos

end Ev

end

theorem OMA.solution : OMA.R_randic_energy_trees_sun_R1.H2 :=
  Ev.h2_of Ev.node_holds Ev.root_holds Ev.cert_holds Ev.e1_holds Ev.fin_holds Ev.p8_holds Ev.ds_holds
