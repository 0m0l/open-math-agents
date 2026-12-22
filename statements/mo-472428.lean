import Mathlib

/- Source: https://mathoverflow.net/questions/472428
   On any prefix subcube, a nearest vertex to the ray is among the
   coordinatewise nearest vertices sampled between midpoint crossings.
   After emitting a minimizer, split its subcube by the first coordinate
   where a remaining vertex differs. Keeping the minimum for each
   active subcube in a priority queue gives polynomial delay, including
   in the presence of ties. The squared distances suffice for ordering. -/

namespace OMA.S_mo_472428

abbrev Vertex (n : ℕ) := Fin n → Bool

def point {n : ℕ} (lo hi : Fin n → ℝ) (v : Vertex n) (i : Fin n) : ℝ :=
  if v i then hi i else lo i

def ray {n : ℕ} (o d : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ := o i + t * d i

def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2

noncomputable def distanceSq {n : ℕ} (lo hi o d : Fin n → ℝ) (v : Vertex n) : ℝ :=
  let p := point lo hi v
  normSq (fun i => p i - o i) - (max 0 (∑ i, (p i - o i) * d i))^2

def agreesOnPrefix {n : ℕ} (k : ℕ) (p v : Vertex n) : Prop :=
  ∀ i : Fin n, i.val < k → v i = p i

noncomputable def breakpointTimes {n : ℕ} (lo hi o d : Fin n → ℝ) (k : ℕ) :
    Finset ℝ := by
  classical
  let time := fun i : Fin n => ((lo i + hi i)/2 - o i) / d i
  exact (Finset.univ.filter fun i => k ≤ i.val ∧ d i ≠ 0 ∧ 0 < time i).image time

noncomputable def samples (cuts : Finset ℝ) : Finset ℝ := by
  classical
  exact (insert 0 cuts).image fun a =>
    let later := cuts.filter fun b => a < b
    if h : later.Nonempty then (a + later.min' h) / 2 else a + 1

noncomputable def choiceAt {n : ℕ} (lo hi o d : Fin n → ℝ)
    (k : ℕ) (p : Vertex n) (t : ℝ) : Vertex n := by
  classical
  exact fun i => if i.val < k then p i else decide ((lo i + hi i)/2 ≤ ray o d t i)

noncomputable def shortlist {n : ℕ} (lo hi o d : Fin n → ℝ)
    (k : ℕ) (p : Vertex n) : Finset (Vertex n) := by
  classical
  exact (samples (breakpointTimes lo hi o d k)).image (choiceAt lo hi o d k p)

def nextPrefix {n : ℕ} (v : Vertex n) (i : Fin n) : Vertex n :=
  Function.update v i (! v i)

theorem main :
    ∀ (n : ℕ) (lo hi o d : Fin n → ℝ),
      (∀ i, lo i < hi i ∧ o i ∈ Set.Icc (lo i) (hi i)) →
      normSq d = 1 →
      (∀ v, IsLeast {r | ∃ t : ℝ, 0 ≤ t ∧
        r = normSq (fun i => point lo hi v i - ray o d t i)}
        (distanceSq lo hi o d v)) ∧
      (∀ (k : ℕ) (p : Vertex n), k ≤ n →
        (shortlist lo hi o d k p).card ≤ n - k + 1 ∧
        (∀ v ∈ shortlist lo hi o d k p, agreesOnPrefix k p v) ∧
        ∃ v ∈ shortlist lo hi o d k p, ∀ w, agreesOnPrefix k p w →
          distanceSq lo hi o d v ≤ distanceSq lo hi o d w) ∧
      (∀ (k : ℕ) (p v : Vertex n), agreesOnPrefix k p v →
        ∀ w : Vertex n, (agreesOnPrefix k p w ∧ w ≠ v) ↔
          ∃! i : Fin n, k ≤ i.val ∧ agreesOnPrefix (i.val + 1) (nextPrefix v i) w) := by
  sorry

end OMA.S_mo_472428
