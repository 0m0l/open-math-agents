import OMAStatements.S_mo_426779

open OMA.S_mo_426779
open scoped BigOperators NNReal

namespace OMA.P_mo_426779

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ k, u k * v k

def blend {m n : ℕ} (w : Fin m → ℝ) (u : Fin m → Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, w i * u i k

lemma dot_left {m n : ℕ} (w : Fin m → ℝ) (u : Fin m → Fin n → ℝ)
    (v : Fin n → ℝ) : dot (blend w u) v = ∑ i, w i * dot (u i) v := by
  simp only [dot, blend, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma dot_right {m n : ℕ} (w : Fin m → ℝ) (u : Fin m → Fin n → ℝ)
    (v : Fin n → ℝ) : dot v (blend w u) = ∑ i, w i * dot v (u i) := by
  rw [dot_comm v, dot_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dot_comm (u i)]

lemma distance_identity {n : ℕ} (u v : Fin n → ℝ) :
    euclideanSq u v = dot u u + dot v v - 2 * dot u v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma dot_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k))

lemma support_cos {X : Type} [MetricSpace X]
    (hd : ∀ x y : X, dist x y ≤ Real.pi) {A B : Set X}
    {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    Real.cos (dist x y) ≤ Real.cos (sInf (distances A B)) := by
  have hm : dist x y ∈ distances A B := ⟨x, hx, y, hy, rfl⟩
  have hlow : ∀ r ∈ distances A B, 0 ≤ r := by
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact dist_nonneg
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (le_csInf ⟨_, hm⟩ hlow) (hd x y) (csInf_le ⟨0, hlow⟩ hm)

lemma point_bound {X : Type} [MetricSpace X]
    (hd : ∀ x y : X, dist x y ≤ Real.pi) (hc : ConeComparison X)
    (f : DER X) (y : X) (B : Set X) (hy : y ∈ B) :
    0 ≤ pairing f f ∧
      -Real.sqrt (pairing f f) ≤
        ∑ i, f.weight i * Real.cos (sInf (distances (f.support i) B)) := by
  classical
  choose x hx using f.nonempty
  let d : Fin (f.n + 1) → X := Fin.lastCases y x
  obtain ⟨v, hv, hdist⟩ := hc (f.n + 1) (0, y) (fun i => (1, d i))
  have hn (i : Fin (f.n + 1)) : dot (v i) (v i) = 1 := by
    simpa [euclideanSq, dot, coneSq, pow_two] using hv i
  have hp (i j : Fin (f.n + 1)) : dot (v i) (v j) ≤ Real.cos (dist (d i) (d j)) := by
    have h := hdist i j
    rw [distance_identity, hn i, hn j] at h
    simp [coneSq] at h
    linarith
  let u : Fin f.n → Fin (f.n + 1) → ℝ := fun i => v i.castSucc
  let b := blend f.weight u
  have hs : dot b b ≤ pairing f f := by
    change dot (blend f.weight u) (blend f.weight u) ≤ _
    rw [dot_left]
    unfold pairing
    apply Finset.sum_le_sum
    intro i hi
    rw [dot_right, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (f.weight_nonneg i) (f.weight_nonneg j))
    have h := hp i.castSucc j.castSucc
    have h' : dot (u i) (u j) ≤ Real.cos (dist (x i) (x j)) := by
      simpa [u, d] using h
    exact h'.trans (support_cos hd (hx i) (hx j))
  have hnon := (dot_nonneg b).trans hs
  refine ⟨hnon, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (v (Fin.last f.n))
  have he (z : Fin (f.n + 1) → ℝ) : (∑ k, z k ^ 2) = dot z z := by
    simp [dot, pow_two]
  rw [he, he, hn, mul_one] at hcs
  change dot b (v (Fin.last f.n)) ^ 2 ≤ dot b b at hcs
  have hsq := hcs.trans hs
  have ha : -Real.sqrt (pairing f f) ≤ dot b (v (Fin.last f.n)) := by
    have h' : |dot b (v (Fin.last f.n))| ^ 2 ≤ Real.sqrt (pairing f f) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hnon]
      exact hsq
    exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp h')).1
  refine ha.trans ?_
  change dot (blend f.weight u) (v (Fin.last f.n)) ≤ _
  rw [dot_left]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (f.weight_nonneg i)
  have h := hp i.castSucc (Fin.last f.n)
  have h' : dot (u i) (v (Fin.last f.n)) ≤ Real.cos (dist (x i) y) := by
    simpa [u, d] using h
  exact h'.trans (support_cos hd (hx i) hy)

end OMA.P_mo_426779

open OMA.P_mo_426779

theorem OMA.solution : type_of% @OMA.S_mo_426779.main := by
  intro X inst hd hc f
  classical
  let g0 : DER X := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0,
    fun i => i.elim0, by simp⟩
  haveI : Nonempty (DER X) := ⟨g0⟩
  by_cases hf : f.n = 0
  · haveI : IsEmpty (Fin f.n) := ⟨fun i => by have := i.isLt; omega⟩
    have hz : pairing f = fun _ => 0 := funext (fun _ => by simp [pairing])
    rw [hz]
    simp [pairing]
  · obtain ⟨y, hy⟩ := f.nonempty ⟨0, Nat.pos_of_ne_zero hf⟩
    have hnon := (point_bound hd hc f y _ hy).1
    have hlow (g : DER X) : -Real.sqrt (pairing f f) ≤ pairing f g := by
      change -Real.sqrt (pairing f f) ≤ ∑ i, ∑ j,
        f.weight i * g.weight j * Real.cos (sInf (distances (f.support i) (g.support j)))
      rw [Finset.sum_comm]
      calc
        -Real.sqrt (pairing f f) ≤ ∑ j, g.weight j * (-Real.sqrt (pairing f f)) := by
          rw [← Finset.sum_mul]
          simpa using mul_le_mul_of_nonpos_right g.sum_le_one
            (neg_nonpos.mpr (Real.sqrt_nonneg (pairing f f)))
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨z, hz⟩ := g.nonempty j
          have h := (point_bound hd hc f z _ hz).2
          refine (mul_le_mul_of_nonneg_left h (g.weight_nonneg j)).trans ?_
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          apply le_of_eq
          ring
    have hg : pairing f g0 = 0 := by simp [pairing, g0]
    have hb : BddBelow (Set.range (pairing f)) := ⟨_, by rintro _ ⟨g', rfl⟩; exact hlow g'⟩
    have h0 : sInf (Set.range (pairing f)) ≤ 0 := csInf_le hb ⟨g0, hg⟩
    have h1 : -Real.sqrt (pairing f f) ≤ sInf (Set.range (pairing f)) :=
      le_csInf ⟨_, ⟨g0, hg⟩⟩ (by rintro _ ⟨g', rfl⟩; exact hlow g')
    have h2 : |sInf (Set.range (pairing f))| ≤ Real.sqrt (pairing f f) :=
      abs_le.mpr ⟨h1, h0.trans (Real.sqrt_nonneg _)⟩
    have h3 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr h2
    rwa [sq_abs, Real.sq_sqrt hnon] at h3
