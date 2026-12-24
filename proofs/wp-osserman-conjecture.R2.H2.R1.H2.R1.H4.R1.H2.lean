import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The covariant derivative of a curvature tensor with Clifford structure and fixed Jacobi spectrum
-- is an infinitesimal rotation: parallel frame along a line, compactness of Clifford systems, and
-- a nearest point argument in the set of systems that represent the same tensor.


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

variable {n : ℕ}

abbrev Ten (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def T4 (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : Ten n := fun p q r s =>
  ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b

lemma hT : ∀ (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b := fun _ _ _ _ _ _ => rfl

lemma nest (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) (p q r s : Fin n) : T4 E X p q r s =
      ∑ i, E i p * ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b := T4_nest hT E X p q r s

/-- Clifford form. -/
def Phi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Ten n :=
  fun i j k l => a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

def Cliff {m : ℕ} (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ s, (J s).transpose = -J s) ∧ (∀ s, J s * J s = -1) ∧
    (∀ s t, s ≠ t → J s * J t = -(J t * J s))

/-- Action of a matrix on a tensor. -/
def Act (A : Matrix (Fin n) (Fin n) ℝ) (R : Ten n) : Ten n := fun i j k l =>
  ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w)

lemma swap (e f : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ p, e p * ∑ q, f q * g p q = ∑ q, f q * ∑ p, e p * g p q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma con (E O : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ p, (E * O) p i * f p = ∑ a, O a i * ∑ p, E p a * f p := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_comp (E O : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : T4 (E * O) X = T4 O (T4 E X) := by
  funext i j k l
  have h2 : ∀ p q, ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ r', O r' k * ∑ b', O b' l * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p q
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    congr 1
    simp only [con]
    exact swap _ _ _
  have h3 : ∀ p, ∑ q, (E * O) q j * ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ q', O q' j * ∑ r', O r' k * ∑ b', O b' l *
        ∑ q, E q q' * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [h2]
    rw [swap]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [swap]
  rw [nest, nest, con]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [h3]
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [nest]

lemma sand (O M : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ∑ p, ∑ b, O p i * O b l * M p b = (O.transpose * M * O) i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_pq (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p q * N r b) i j k l =
      (O.transpose * M * O) i j * (O.transpose * N * O) k l := by
  rw [← sand, ← sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma T4_pb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p b * N q r) i j k l =
      (O.transpose * M * O) i l * (O.transpose * N * O) j k := by
  rw [← sand, ← sand, ← sum_prod1]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_qb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M q b * N p r) i j k l =
      (O.transpose * M * O) j l * (O.transpose * N * O) i k := by
  rw [← sand, ← sand, ← sum_prod1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_add (O : Matrix (Fin n) (Fin n) ℝ) (X Y : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => X p q r b + Y p q r b) i j k l = T4 O X i j k l + T4 O Y i j k l := by
  simp only [T4, mul_add, Finset.sum_add_distrib]

lemma T4_smul (O : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (X : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => K * X p q r b) i j k l = K * T4 O X i j k l := by
  simp only [T4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_sum {m : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : Fin m → Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => ∑ s, X s p q r b) i j k l = ∑ s, T4 O (X s) i j k l := by
  simp only [T4, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

lemma Phi_frame {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1) :
    T4 O (Phi a c J) = Phi a c (fun s => O.transpose * J s * O) := by
  funext i j k l
  have h1 : ∀ s, T4 O (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r -
      2 * (J s p q * J s r b))) i j k l = c s * ((O.transpose * J s * O) i l *
        (O.transpose * J s * O) j k - (O.transpose * J s * O) j l * (O.transpose * J s * O) i k -
        2 * ((O.transpose * J s * O) i j * (O.transpose * J s * O) k l)) := by
    intro s
    have e : (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r -
      2 * (J s p q * J s r b))) = fun p q r b => c s * ((J s p b * J s q r +
        (-1) * (J s q b * J s p r)) + (-2) * (J s p q * J s r b)) := by
      funext p q r b; ring
    rw [e, T4_smul, T4_add, T4_add, T4_smul, T4_smul, T4_pb, T4_qb, T4_pq]
    ring
  have h2 := T4_form (hT (n := n)) (A := 1) (E := O) (by rw [Matrix.mul_one, hO]) a i j k l
  unfold Phi
  rw [T4_add, T4_sum]
  simp only [h1]
  congr 1

lemma cliff_frame {m : ℕ} {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O.transpose * O = 1) :
    Cliff (fun s => O.transpose * J s * O) := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.1 hO
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℝ, (O.transpose * A * O) * (O.transpose * B * O) =
      O.transpose * (A * B) * O := by
    intro A B
    calc _ = O.transpose * A * (O * O.transpose) * B * O := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hO']; simp only [Matrix.mul_assoc, Matrix.one_mul]
  refine ⟨fun s => ?_, fun s => ?_, fun s t hst => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ.1 s]
    simp [Matrix.mul_assoc]
  · rw [key, hJ.2.1 s]
    simp [hO]
  · rw [key, key, hJ.2.2 s t hst]
    simp

/-- One contraction with a frame that moves by -N. -/
lemma step {E : ℝ → Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hE : ∀ a i, HasDerivAt (fun t => E t a i) (-∑ c, N a c * E t c i) t)
    {X : Fin n → ℝ → ℝ} {Y : Fin n → ℝ}
    (hX : ∀ b, HasDerivAt (X b) (Y b + ∑ c, N c b * X c t) t) (l : Fin n) :
    HasDerivAt (fun t => ∑ b, E t b l * X b t) (∑ b, E t b l * Y b) t := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hE b l).mul (hX b)).congr_deriv ?_
  have e : ∑ b, (∑ c, N b c * E t c l) * X b t = ∑ b, E t b l * ∑ c, N c b * X c t := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [neg_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [e]
  ring

/-- A tensor that moves by N in each index plus Y, seen in a frame that moves by -N. -/
lemma frame_deriv {E : ℝ → Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hE : ∀ a i, HasDerivAt (fun t => E t a i) (-∑ c, N a c * E t c i) t)
    {X : ℝ → Ten n} {Y : Ten n}
    (hX : ∀ p q r b, HasDerivAt (fun t => X t p q r b) (Y p q r b + Act N (X t) p q r b) t)
    (i j k l : Fin n) :
    HasDerivAt (fun t => T4 (E t) (X t) i j k l) (T4 (E t) Y i j k l) t := by
  have h1 : ∀ p q r, HasDerivAt (fun t => ∑ b, E t b l * X t p q r b)
      (∑ b, E t b l * (Y p q r b + ∑ c, (N c p * X t c q r b + N c q * X t p c r b +
        N c r * X t p q c b))) t := fun p q r => step hE (fun b => (hX p q r b).congr_deriv (by
          simp only [Act, Finset.sum_add_distrib]; ring)) l
  have h2 : ∀ p q, HasDerivAt (fun t => ∑ r, E t r k * ∑ b, E t b l * X t p q r b)
      (∑ r, E t r k * ((∑ b, E t b l * Y p q r b) +
        ∑ c, (N c p * (∑ b, E t b l * X t c q r b) + N c q * (∑ b, E t b l * X t p c r b)))) t :=
    fun p q => step hE (fun r => (h1 p q r).congr_deriv (by
      have s1 := swap (fun b => E t b l) (fun c => N c p) (fun b c => X t c q r b)
      have s2 := swap (fun b => E t b l) (fun c => N c q) (fun b c => X t p c r b)
      have s3 := swap (fun b => E t b l) (fun c => N c r) (fun b c => X t p q c b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) k
  have h3 : ∀ p, HasDerivAt (fun t => ∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * X t p q r b)
      (∑ q, E t q j * ((∑ r, E t r k * ∑ b, E t b l * Y p q r b) +
        ∑ c, N c p * (∑ r, E t r k * ∑ b, E t b l * X t c q r b))) t :=
    fun p => step hE (fun q => (h2 p q).congr_deriv (by
      have s1 := swap (fun r => E t r k) (fun c => N c p) (fun r c => ∑ b, E t b l * X t c q r b)
      have s2 := swap (fun r => E t r k) (fun c => N c q) (fun r c => ∑ b, E t b l * X t p c r b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) j
  have h4 := step hE (fun p => (h3 p).congr_deriv (show _ =
      (∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * Y p q r b) +
        ∑ c, N c p * (∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * X t c q r b) by
      have s1 := swap (fun q => E t q j) (fun c => N c p)
        (fun q c => ∑ r, E t r k * ∑ b, E t b l * X t c q r b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) i
  simp only [nest]
  exact h4

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

variable {n : ℕ}

noncomputable def low (G : Model n → Matrix (Fin n) (Fin n) ℝ) (z : Model n) : Ten n := fun p q r b =>
  ∑ d, G z d b * curvature G z d p q r

def Good (G : Model n → Matrix (Fin n) (Fin n) ℝ) (U : Set (Model n)) : Prop :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧ (∀ x i j, G x i j = G x j i) ∧
    ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j

lemma curv_diff {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (a i j k : Fin n) :
    DifferentiableAt ℝ (fun y => curvature G y a i j k) x := by
  have sm := fun a i j => loc_chr_smooth h a i j
  refine cd_diff h.1 ?_ hx
  unfold curvature
  exact ((cd_smooth h.1 (sm a j k) i).sub (cd_smooth h.1 (sm a i k) j)).add
    (ContDiffOn.sum fun b _ => ((sm a i b).mul (sm b j k)).sub ((sm a j b).mul (sm b i k)))

lemma cd_low {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (u p q r b : Fin n) :
    coordinateDerivative u (fun y => low G y p q r b) x =
      (∑ d, G x d b * covariantCurvature G x d u p q r) +
        ∑ c, (christoffel G x c u p * low G x c q r b + christoffel G x c u q * low G x p c r b +
          christoffel G x c u r * low G x p q c b + christoffel G x c u b * low G x p q r c) := by
  have e1 := cd_sum_mul (a := fun d y => G y d b) (b := fun d y => curvature G y d p q r)
    (fun d => cd_diff h.1 (h.2.1 d b) hx) (fun d => curv_diff h hx d p q r) u
  unfold low
  refine e1.trans ?_
  have s1 := swap (fun d => G x d b) (fun c => christoffel G x c u p)
    (fun d c => curvature G x d c q r)
  have s2 := swap (fun d => G x d b) (fun c => christoffel G x c u q)
    (fun d c => curvature G x d p c r)
  have s3 := swap (fun d => G x d b) (fun c => christoffel G x c u r)
    (fun d c => curvature G x d p q c)
  have s4 : ∑ d, coordinateDerivative u (fun y => G y d b) x * curvature G x d p q r =
      (∑ d, G x d b * ∑ c, christoffel G x d u c * curvature G x c p q r) +
        ∑ c, christoffel G x c u b * ∑ d, G x d c * curvature G x d p q r := by
    simp only [loc_compat h hx, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [h.2.2.1 x]; ring
  simp only [covariantCurvature, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma chain {f : Model n → ℝ} {y : ℝ → Model n} {w : Model n} {t : ℝ}
    (hf : DifferentiableAt ℝ f (y t)) (hy : HasDerivAt y w t) :
    HasDerivAt (fun t => f (y t)) (∑ u, w u * coordinateDerivative u f (y t)) t := by
  refine (hf.hasFDerivAt.comp_hasDerivAt t hy).congr_deriv ?_
  have hw : w = ∑ u, w u • (EuclideanSpace.single u (1 : ℝ) : Model n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [map_smul]; rfl

theorem curve {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (E0 : Matrix (Fin n) (Fin n) ℝ)
    (hE0 : E0.transpose * G x * E0 = 1) (w : Model n) :
    ∃ (y : ℝ → Model n) (E : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ), 0 < ε ∧ y 0 = x ∧ E 0 = E0 ∧
      (∀ t ∈ Set.Ioo (-ε) ε, y t ∈ U ∧ (E t).transpose * G (y t) * E t = 1) ∧
      ∀ i j k l, HasDerivAt (fun t => T4 (E t) (low G (y t)) i j k l)
        (T4 E0 (fun p q r b => ∑ u, w u * ∑ d, G x d b * covariantCurvature G x d u p q r)
          i j k l) 0 := by
  let f : Model n × (Fin n → Fin n → ℝ) → Model n × (Fin n → Fin n → ℝ) := fun z =>
    (w, fun a i => -∑ c, (∑ u, w u * christoffel G z.1 a u c) * z.2 c i)
  have hf : ContDiffAt ℝ 1 f ((x, E0) : Model n × (Fin n → Fin n → ℝ)) := by
    refine contDiffAt_const.prodMk (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun i =>
      (ContDiffAt.sum fun c _ => (ContDiffAt.sum fun u _ => contDiffAt_const.mul ?_).mul ?_).neg)
    · have h1 : ContDiffAt ℝ 1 (fun y => christoffel G y a u c) x :=
        ((loc_chr_smooth h a u c).contDiffAt (h.1.mem_nhds hx)).of_le (by simp)
      exact ContDiffAt.comp ((x, E0) : Model n × (Fin n → Fin n → ℝ)) (g := fun y => christoffel G y a u c) h1 contDiffAt_fst
    · exact contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_snd c) i
  obtain ⟨α, h0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hy : ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (α t).1) w t := fun t ht =>
    (hα t ht).fst
  have hE : ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), ∀ a i, HasDerivAt (fun t => (α t).2 a i)
      (-∑ c, (∑ u, w u * christoffel G (α t).1 a u c) * (α t).2 c i) t := fun t ht a i =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hα t ht).snd a) i
  have h00 : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := by constructor <;> linarith
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ∈ U := by
    refine (hy 0 h00).continuousAt.eventually_mem ?_
    rw [h0]
    exact h.1.mem_nhds hx
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hc
  have hsub : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), t ∈ Set.Ioo (0 - ε) (0 + ε) ∧ (α t).1 ∈ U := by
    intro t ht
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hδU ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmin : 0 < min ε δ := lt_min hε hδ
  refine ⟨fun t => (α t).1, fun t => (α t).2, min ε δ, hmin, by simp [h0], by simp [h0], ?_, ?_⟩
  · intro t ht
    refine ⟨(hsub t ht).2, ?_⟩
    ext i l
    have hd : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), HasDerivAt
        (fun t => ∑ a, (α t).2 a i * ∑ b, (α t).2 b l * G (α t).1 a b) 0 t := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := hsub t ht
      have g1 : ∀ a b, HasDerivAt (fun t => G (α t).1 a b)
          ((∑ c, (∑ u, w u * christoffel G (α t).1 c u a) * G (α t).1 c b) +
            ∑ c, (∑ u, w u * christoffel G (α t).1 c u b) * G (α t).1 a c) t := by
        intro a b
        refine (chain (cd_diff h.1 (h.2.1 a b) ht2) (hy t ht1)).congr_deriv ?_
        simp only [loc_compat h ht2, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [h.2.2.1 _ a]; ring
      have g2 := fun a => step (E := fun t => (α t).2)
        (N := fun a c => ∑ u, w u * christoffel G (α t).1 a u c) (hE t ht1) (g1 a) l
      have g3 := step (E := fun t => (α t).2)
        (N := fun a c => ∑ u, w u * christoffel G (α t).1 a u c) (Y := fun _ => 0) (hE t ht1)
        (fun a => (g2 a).congr_deriv (by rw [zero_add]; exact swap _ _ _)) i
      exact g3.congr_deriv (by simp)
    have e := (isOpen_Ioo (a := -min ε δ) (b := min ε δ)).is_const_of_deriv_eq_zero
      isPreconnected_Ioo (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) ht (y := 0) ⟨by linarith, hmin⟩
    have m : ∀ (E g : Matrix (Fin n) (Fin n) ℝ), (E.transpose * g * E) i l =
        ∑ a, E a i * ∑ b, E b l * g a b := by
      intro E g
      rw [← sand]
      simp only [Finset.mul_sum, mul_assoc]
    refine (m _ _).trans (e.trans ?_)
    rw [h0, ← hE0]
    exact (m _ _).symm
  · intro i j k l
    have hx' : (α 0).1 = x := by rw [h0]
    have hE' : (α 0).2 = E0 := by rw [h0]
    have g := frame_deriv (E := fun t => (α t).2)
      (N := fun a c => ∑ u, w u * christoffel G (α 0).1 a u c) (t := 0) (hE 0 h00)
      (X := fun t => low G (α t).1)
      (Y := fun p q r b => ∑ u, w u * ∑ d, G x d b * covariantCurvature G x d u p q r)
      (fun p q r b => by
        have hz : (α 0).1 ∈ U := by rw [hx']; exact hx
        have hl : DifferentiableAt ℝ (fun y => low G y p q r b) (α 0).1 := by
          unfold low
          exact DifferentiableAt.fun_sum fun d _ =>
            (cd_diff h.1 (h.2.1 d b) hz).fun_mul (curv_diff h hz d p q r)
        refine (chain hl (hy 0 h00)).congr_deriv ?_
        rw [hx']
        simp only [cd_low h hx, Act, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]
        have sc : ∀ f : Fin n → Fin n → Fin n → ℝ, (∑ u, ∑ c, w u * (f c u p * 1)) = ∑ c, ∑ u,
          w u * (f c u p * 1) := fun f => Finset.sum_comm
        congr 1
        rw [Finset.sum_comm (f := fun u c => w u * (christoffel G x c u p * low G x c q r b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u q * low G x p c r b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u r * low G x p q c b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u b * low G x p q r c))]
        simp only [mul_assoc]) i j k l
    rw [hE'] at g
    exact g

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open scoped BigOperators
open Matrix

variable {n : ℕ}

def jac (R : Ten n) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

lemma skew_dot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u w : Fin n → ℝ) :
    A *ᵥ u ⬝ᵥ w = -(u ⬝ᵥ A *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, neg_neg]

lemma skew_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  have h := skew_dot hA u u
  rw [dotProduct_comm] at h
  linarith

section
variable {m : ℕ} {J : Fin m → Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ}

lemma orth (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (s t : Fin m) :
    J s *ᵥ u ⬝ᵥ J t *ᵥ u = if s = t then 1 else 0 := by
  rw [skew_dot (hJ.1 s), Matrix.mulVec_mulVec]
  split_ifs with h
  · subst h
    rw [hJ.2.1, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, hu, neg_neg]
  · rw [skew_self, neg_zero]
    rw [Matrix.transpose_mul, hJ.1, hJ.1, neg_mul_neg, hJ.2.2 s t h, neg_neg]

/-- The row matrix of u and the vectors J u. -/
def rows (J : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Option (Fin m)) (Fin n) ℝ := Matrix.of fun o => o.elim u (fun s => J s *ᵥ u)

lemma rows_mul (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) : rows J u * (rows J u).transpose = 1 := by
  ext o p
  have h0 : (rows J u * (rows J u).transpose) o p =
      (rows J u o) ⬝ᵥ (rows J u p) := rfl
  rw [h0, Matrix.one_apply]
  cases o with
  | none =>
    cases p with
    | none => rw [if_pos rfl]; exact hu
    | some t => rw [if_neg (by simp)]; exact skew_self (hJ.1 t) u
  | some s =>
    cases p with
    | none =>
      have := skew_self (hJ.1 s) u
      rw [dotProduct_comm] at this
      rw [if_neg (by simp)]; exact this
    | some t => simp only [Option.some_inj]; exact orth hJ hu s t

lemma card_le (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) : m + 1 ≤ n := by
  have h1 := Matrix.rank_mul_le_left (rows J u) (rows J u).transpose
  rw [rows_mul hJ hu, Matrix.rank_one, Fintype.card_option, Fintype.card_fin] at h1
  exact h1.trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- With n - 1 complex structures the vectors u, J u are a basis. -/
lemma full_quad (hJ : Cliff J) (hm : m + 1 = n) (u : Fin n → ℝ) (i l : Fin n) :
    u i * u l + ∑ s, (J s *ᵥ u) i * (J s *ᵥ u) l = (u ⬝ᵥ u) * if i = l then 1 else 0 := by
  by_cases h0 : u = 0
  · subst h0; simp
  have hp : 0 < u ⬝ᵥ u := by
    rcases (show 0 ≤ u ⬝ᵥ u from Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) h0
  set r := (√(u ⬝ᵥ u))⁻¹ with hr
  have hrr : r * r * (u ⬝ᵥ u) = 1 := by
    rw [hr, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hv : (r • u) ⬝ᵥ (r • u) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hrr]
  have h1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hm]))).1 (rows_mul hJ hv)
  have h2 := congrFun (congrFun h1 i) l
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] at h2
  simp only [rows, Matrix.transpose_apply, Matrix.of_apply, Option.elim, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2, mul_add, Finset.mul_sum, ← sub_eq_zero]
  have e : ∀ a b : ℝ, (u ⬝ᵥ u) * (r * a * (r * b)) = a * b := by
    intro a b
    linear_combination a * b * hrr
  simp only [e, sub_self]

lemma mv (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : (A *ᵥ Pi.single j 1) i = A i j := by
  simp

lemma full_polar (hJ : Cliff J) (hm : m + 1 = n) (i l j k : Fin n) :
    (∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j =
      2 * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) -
      (if i = j then 1 else 0) * (if l = k then 1 else 0) -
      (if i = k then 1 else 0) * (if l = j then 1 else 0) := by
  have h1 := full_quad hJ hm (Pi.single j 1) i l
  have h2 := full_quad hJ hm (Pi.single k 1) i l
  have h3 := full_quad hJ hm (Pi.single j 1 + Pi.single k 1) i l
  simp only [Matrix.mulVec_add, Pi.add_apply, mv, dotProduct_add, add_dotProduct,
    dotProduct_single, Pi.single_apply, mul_one] at h1 h2 h3
  have e : ∑ s, (J s i j + J s i k) * (J s l j + J s l k) = (∑ s, J s i j * J s l j) +
      (∑ s, J s i k * J s l k) + ((∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  have hjk : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := by simp [eq_comm]
  rw [hjk] at h3
  linear_combination h3 - h1 - h2

/-- With n - 1 complex structures the parameter a is free. -/
lemma shift (hJ : Cliff J) (hm : m + 1 = n) (a d : ℝ) (c : Fin m → ℝ) :
    Phi a c J = Phi (a + 3 * d) (fun s => c s - d) J := by
  funext i j k l
  have sk : ∀ s i j, J s i j = -J s j i := fun s i j => by
    have := congrFun (congrFun (hJ.1 s) j) i
    simpa using this
  have h1 := full_polar hJ hm i l j k
  have h2 := full_polar hJ hm i k j l
  have e : ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      ((∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j) -
        ((∑ s, J s i j * J s k l) + ∑ s, J s i l * J s k j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sk s k j, sk s l j, sk s l k]; ring
  have e2 : ∑ s, (c s - d) * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      (∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) -
        d * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : ∀ a b : Fin n, (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
    intro a b; simp [eq_comm]
  unfold Phi
  beta_reduce
  rw [e2, e, h1, h2, hs l k, hs l j, hs k j]
  ring

lemma c1 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M i l * N j k)) * w i =
      (M.transpose *ᵥ w) l * (u ⬝ᵥ N *ᵥ u) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma c2 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M j l * N i k)) * w i =
      (M.transpose *ᵥ u) l * (w ⬝ᵥ N *ᵥ u) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma c3 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M i j * N k l)) * w i =
      (w ⬝ᵥ M *ᵥ u) * (N.transpose *ᵥ u) l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma jac_mul (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (a : ℝ) (c : Fin m → ℝ) (w : Fin n → ℝ)
    (l : Fin n) : (jac (Phi a c J) u *ᵥ w) l =
      a * (w l - (w ⬝ᵥ u) * u l) + ∑ s, 3 * c s * (w ⬝ᵥ J s *ᵥ u) * (J s *ᵥ u) l := by
  have h0 : (jac (Phi a c J) u *ᵥ w) l =
      ∑ i, (∑ j, ∑ k, u j * u k * Phi a c J i j k l) * w i := rfl
  have h1 : ∀ i, (∑ j, ∑ k, u j * u k * Phi a c J i j k l) * w i =
      a * ((∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k)) * w i -
      (∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i) +
      ∑ s, c s * ((∑ j, ∑ k, u j * u k * (J s i l * J s j k)) * w i -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) * w i -
        2 * ((∑ j, ∑ k, u j * u k * (J s i j * J s k l)) * w i)) := by
    intro i
    have h2 : ∀ s, c s * ((∑ j, ∑ k, u j * u k * (J s i l * J s j k)) * w i -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) * w i -
        2 * ((∑ j, ∑ k, u j * u k * (J s i j * J s k l)) * w i)) =
        ∑ j, ∑ k, u j * u k * (c s * (J s i l * J s j k - J s j l * J s i k -
          2 * (J s i j * J s k l))) * w i := by
      intro s
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∀ F : Fin m → Fin n → Fin n → ℝ, ∑ s, ∑ j, ∑ k, F s j k = ∑ j, ∑ k, ∑ s, F s j k := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h4 : a * ((∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k)) * w i -
      (∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i) =
        ∑ j, ∑ k, u j * u k * (a * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k - (1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [h2]
    rw [h3, h4, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Phi, Matrix.one_apply]
    ring
  rw [h0]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, c1, c2, Finset.sum_comm]
  congr 1
  · simp only [Matrix.transpose_one, Matrix.one_mulVec, hu]
    ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      c1, c2, c3, skew_self (hJ.1 s), hJ.1 s, Matrix.neg_mulVec, Matrix.neg_mulVec]
    simp only [Pi.neg_apply]
    ring

lemma root_of_eig {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} (hw : w ≠ 0) {μ : ℝ}
    (h : ∀ l, (M *ᵥ w) l = μ * w l) : M.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
  funext l
  rw [Matrix.sub_mulVec, Pi.sub_apply, h]
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

lemma root_s (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (a : ℝ) (c : Fin m → ℝ) (s : Fin m) :
    (jac (Phi a c J) u).charpoly.IsRoot (a + 3 * c s) := by
  have h1 := orth hJ hu
  refine root_of_eig (w := J s *ᵥ u) (fun h => ?_) (fun l => ?_)
  · have := h1 s s
    rw [h] at this
    simp at this
  · rw [jac_mul hJ hu, dotProduct_comm, skew_self (hJ.1 s)]
    simp only [h1]
    simp
    ring

lemma root_a (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (hm : m + 1 < n) (a : ℝ) (c : Fin m → ℝ) :
    (jac (Phi a c J) u).charpoly.IsRoot a := by
  have hk : LinearMap.ker (rows J u).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hm)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h2 : ∀ o, (rows J u o) ⬝ᵥ w = 0 := fun o => congrFun (LinearMap.mem_ker.1 hw) o
  refine root_of_eig (w := w) hw0 (fun l => ?_)
  have h3 : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact h2 none
  have h4 : ∀ s, w ⬝ᵥ J s *ᵥ u = 0 := fun s => by rw [dotProduct_comm]; exact h2 (some s)
  rw [jac_mul hJ hu]
  simp [h3, h4]

end

theorem params (hn : 2 ≤ n) {P : Polynomial ℝ} {m : ℕ} {a : ℝ} {c : Fin m → ℝ}
    {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    (hP : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (jac (Phi a c J) u).charpoly = P) :
    ∃ (a' : ℝ) (c' : Fin m → ℝ), m < n ∧ Phi a c J = Phi a' c' J ∧ a' ∈ P.roots.toFinset ∧
      ∀ s, a' + 3 * c' s ∈ P.roots.toFinset := by
  have hu : (Pi.single ⟨0, by omega⟩ 1 : Fin n → ℝ) ⬝ᵥ Pi.single ⟨0, by omega⟩ 1 = 1 := by simp
  have hP0 : P ≠ 0 := by
    rw [← hP _ hu]
    exact (Matrix.charpoly_monic _).ne_zero
  have hs : ∀ s, a + 3 * c s ∈ P.roots.toFinset := by
    intro s
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, ← hP _ hu]
    exact root_s hJ hu a c s
  have hle := card_le hJ hu
  rcases hle.lt_or_eq with h | h
  · refine ⟨a, c, by omega, rfl, ?_, hs⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, ← hP _ hu]
    exact root_a hJ hu h a c
  · let s0 : Fin m := ⟨0, by omega⟩
    refine ⟨a + 3 * c s0, fun s => c s - c s0, by omega, shift hJ h a (c s0) c, hs s0,
      fun s => ?_⟩
    have := hs s
    convert this using 1
    ring

lemma small (hn : n < 2) {m : ℕ} {a : ℝ} {c : Fin m → ℝ}
    {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J) (i j k l : Fin n) :
    Phi a c J i j k l = 0 := by
  have : Subsingleton (Fin n) := ⟨fun x y => Fin.ext (by omega)⟩
  obtain rfl := Subsingleton.elim i j
  obtain rfl := Subsingleton.elim i k
  obtain rfl := Subsingleton.elim i l
  have h : ∀ s, J s i i = 0 := fun s => by
    have := congrFun (congrFun (hJ.1 s) i) i
    simp at this
    linarith
  simp [Phi, h]

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open scoped BigOperators Topology
open Matrix Filter

variable {n m : ℕ}

abbrev Sys (n m : ℕ) := Fin m → Fin n → Fin n → ℝ

/-- Derivative of the Clifford form. -/
def dPhi (c : Fin m → ℝ) (J K : Fin m → Matrix (Fin n) (Fin n) ℝ) : Ten n := fun i j k l =>
  ∑ s, c s * (K s i l * J s j k + J s i l * K s j k - (K s j l * J s i k + J s j l * K s i k) -
    2 * (K s i j * J s k l + J s i j * K s k l))

lemma Phi_expand (a : ℝ) (c : Fin m → ℝ) (J K J' : Fin m → Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (h : ∀ s i j, J' s i j = J s i j + e * K s i j) (i j k l : Fin n) :
    Phi a c J' i j k l = Phi a c J i j k l + e * (dPhi c J K i j k l + e * Phi 0 c K i j k l) := by
  simp only [Phi, dPhi, h, zero_mul, zero_add, Finset.mul_sum, mul_add e]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

lemma act_phi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (a : ℝ) (c : Fin m → ℝ)
    (J : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Act A (Phi a c J) = dPhi c J (fun s => J s * A - A * J s) := by
  funext i j k l
  have sk : ∀ i j, A i j = -A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa using this
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) i l, ∑ w, A w i * M w l + ∑ w, A w l * M i w =
      (M * A - A * M) i l := by
    intro M i l
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun w _ => by rw [sk w i]; ring
  have e2 : ∀ i l, ∑ w, A w i * (if w = l then (1 : ℝ) else 0) +
      ∑ w, A w l * (if i = w then 1 else 0) = 0 := by
    intro i l
    simp [sk l i]
  -- split the action into the six pairs
  have h0 : Act A (Phi a c J) i j k l =
      a * ((∑ w, A w i * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if i = w then 1 else 0)) *
          (if j = k then 1 else 0) +
        (if i = l then 1 else 0) * (∑ w, A w j * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if j = w then 1 else 0)) -
        ((∑ w, A w j * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if j = w then 1 else 0)) *
          (if i = k then 1 else 0) +
        (if j = l then 1 else 0) * (∑ w, A w i * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if i = w then 1 else 0)))) +
      ∑ s, c s * ((∑ w, A w i * J s w l + ∑ w, A w l * J s i w) * J s j k +
        J s i l * (∑ w, A w j * J s w k + ∑ w, A w k * J s j w) -
        ((∑ w, A w j * J s w l + ∑ w, A w l * J s j w) * J s i k +
        J s j l * (∑ w, A w i * J s w k + ∑ w, A w k * J s i w)) -
        2 * ((∑ w, A w i * J s w j + ∑ w, A w j * J s i w) * J s k l +
        J s i j * (∑ w, A w k * J s w l + ∑ w, A w l * J s k w))) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e3 : ∀ i j k l, Phi a c J i j k l = a * ((if i = l then 1 else 0) *
        (if j = k then 1 else 0) - (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) :=
      fun _ _ _ _ => rfl
    simp only [e3, mul_add, Finset.mul_sum]
    have e4 : ∀ p q r t x y z v : ℝ, p + x + (q + y) + (r + z) + (t + v) =
      (p + q + r + t) + (x + y + z + v) := by intros; ring
    rw [e4]
    congr 1
    · ring
    · simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
  rw [h0]
  simp only [e2, e1]
  simp [dPhi]

/-- An infinitesimal deformation of a Clifford system is an infinitesimal rotation. -/
lemma lin {J K : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    (hK : ∀ s, (K s).transpose = -K s)
    (hr : ∀ s t, J s * K t + K s * J t + (K t * J s + J t * K s) = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ ∀ s, K s = J s * A - A * J s := by
  suffices h : ∀ r : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧
      ∀ s : Fin m, s.val < r → K s = J s * A - A * J s by
    obtain ⟨A, hA, h⟩ := h m
    exact ⟨A, hA, fun s => h s s.2⟩
  intro r
  induction r with
  | zero => exact ⟨0, by simp, fun s hs => absurd hs (by omega)⟩
  | succ r ih =>
    obtain ⟨A, hA, h⟩ := ih
    by_cases hrm : r < m
    · let t : Fin m := ⟨r, hrm⟩
      obtain ⟨L, hL⟩ : ∃ L, L = K t - (J t * A - A * J t) := ⟨_, rfl⟩
      have hLt : L.transpose = -L := by
        rw [hL]
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hK, hA, hJ.1]
        noncomm_ring
      have h1 : J t * L + L * J t = 0 := by
        have h2 := hr t t
        have h3 := hJ.2.1 t
        have h4 : J t * K t + K t * J t = 0 := by
          have : (2 : ℝ) • (J t * K t + K t * J t) = 0 := by
            rw [← h2, two_smul]
            abel
          exact (smul_eq_zero.1 this).resolve_left (by norm_num)
        calc J t * L + L * J t = (J t * K t + K t * J t) - (J t * J t) * A + A * (J t * J t) := by
              rw [hL]; noncomm_ring
          _ = 0 := by rw [h4, h3]; noncomm_ring
      have h2 : ∀ s : Fin m, s.val < r → J s * L + L * J s = 0 := by
        intro s hs
        have hst : s ≠ t := fun h => by rw [h] at hs; exact lt_irrefl _ hs
        have h3 := hr s t
        have h4 := hJ.2.2 s t hst
        rw [h s hs] at h3
        have h5 : J s * J t + J t * J s = 0 := by rw [h4]; abel
        calc J s * L + L * J s = (J s * K t + (J s * A - A * J s) * J t +
              (K t * J s + J t * (J s * A - A * J s))) - (J s * J t + J t * J s) * A +
              A * (J s * J t + J t * J s) := by rw [hL]; noncomm_ring
          _ = 0 := by rw [h3, h5]; simp
      refine ⟨A - (1 / 2 : ℝ) • (J t * L), ?_, fun s hs => ?_⟩
      · have : L * J t = -(J t * L) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
        rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hA, hLt, hJ.1,
          neg_mul_neg, this, smul_neg]
        abel
      · have e : J s * (A - (1 / 2 : ℝ) • (J t * L)) - (A - (1 / 2 : ℝ) • (J t * L)) * J s =
            (J s * A - A * J s) - (1 / 2 : ℝ) • (J s * (J t * L) - J t * L * J s) := by
          rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          abel
        rw [e]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
        · have hst : s ≠ t := fun h => by rw [h] at hs; exact lt_irrefl _ hs
          have h3 : J s * (J t * L) - J t * L * J s = 0 := by
            calc J s * (J t * L) - J t * L * J s = (J s * J t) * L - J t * (L * J s) := by
                  noncomm_ring
              _ = 0 := by
                  rw [hJ.2.2 s t hst, show L * J s = -(J s * L) by
                    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2 s hs]
                  noncomm_ring
          rw [h3, smul_zero, sub_zero]
          exact h s hs
        · have hst : s = t := Fin.ext hs
          rw [hst]
          have h3 : J t * (J t * L) - J t * L * J t = -(2 : ℝ) • L := by
            calc J t * (J t * L) - J t * L * J t = (J t * J t) * L - J t * (L * J t) := by
                  noncomm_ring
              _ = (J t * J t) * L + (J t * J t) * L := by
                  rw [show L * J t = -(J t * L) by
                    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1]
                  noncomm_ring
              _ = _ := by rw [hJ.2.1 t, neg_smul, two_smul]; noncomm_ring
          rw [h3, hL, smul_smul]
          norm_num
    · exact ⟨A, hA, fun s hs => h s (by have := s.2; omega)⟩

lemma exp_curve {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    ∃ g : ℝ → Matrix (Fin n) (Fin n) ℝ, g 0 = 1 ∧ (∀ t, (g t).transpose * g t = 1) ∧
      ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨fun t => NormedSpace.exp (t • (-A)), by simp, fun t => ?_, fun t a b => ?_⟩
  · beta_reduce
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg, hA, neg_neg,
      smul_neg, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t
    have h2 := ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h)
    refine h2.congr_deriv ?_
    change (-A * NormedSpace.exp (t • -A)) a b = _
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]

lemma rot_fix {A : Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : g 0 = 1)
    (hg : ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t) {R : Ten n}
    (hR : ∀ i j k l, Act A R i j k l = 0) (t : ℝ) : T4 (g t) R = R := by
  funext i j k l
  have h : ∀ t, HasDerivAt (fun t => T4 (g t) R i j k l) 0 t := fun t =>
    (frame_deriv (N := A) (X := fun _ => R) (Y := fun _ _ _ _ => 0) (hg t) (fun p q r b =>
      (hasDerivAt_const t (R p q r b)).congr_deriv (by rw [hR, add_zero])) i j k l).congr_deriv
        (by simp [T4])
  have h1 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  refine h1.trans ?_
  rw [h0, nest]
  simp [Matrix.one_apply]

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open scoped BigOperators Topology
open Matrix Filter

variable {n m : ℕ}

lemma cliff_bound {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J) (s : Fin m)
    (i j : Fin n) : |J s i j| ≤ 1 := by
  have h1 : (J s).transpose * J s = 1 := by rw [hJ.1, Matrix.neg_mul, hJ.2.1, neg_neg]
  have h2 := congrFun (congrFun h1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : J s i j * J s i j ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => (J s).transpose j x * J s x j)
      (fun x _ => mul_self_nonneg (J s x j)) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 h3

lemma cliff_closed : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | Cliff J} := by
  have e : ∀ s, Continuous fun J : Fin m → Matrix (Fin n) (Fin n) ℝ => J s := continuous_apply
  have h1 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ s, (J s).transpose = -J s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (e s).matrix_transpose (e s).neg
  have h2 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ s, J s * J s = -1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq ((e s).matrix_mul (e s)) continuous_const
  have h3 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ |
      ∀ s t, s ≠ t → J s * J t = -(J t * J s)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq ((e s).matrix_mul (e t)) ((e t).matrix_mul (e s)).neg
  exact h1.inter (h2.inter h3)

lemma cliff_compact : IsCompact {J : Sys n m | Cliff (n := n) J} := by
  refine Metric.isCompact_of_isClosed_isBounded cliff_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Sys n m)) (r := 1)).subset fun J hJ => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  exact cliff_bound hJ s i j

lemma phi_cont (a : ℝ) (c : Fin m → ℝ) (i j k l : Fin n) :
    Continuous fun J : Sys n m => Phi a c J i j k l := by
  have e : ∀ s i j, Continuous fun J : Sys n m => J s i j := fun s i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply s))
  unfold Phi
  refine continuous_const.add (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
  exact (((e _ _ _).mul (e _ _ _)).sub ((e _ _ _).mul (e _ _ _))).sub
    (continuous_const.mul ((e _ _ _).mul (e _ _ _)))

lemma dphi_lim (c : Fin m → ℝ) {J K : ℕ → Sys n m} {J' K' : Sys n m}
    (hJ : Tendsto J atTop (𝓝 J')) (hK : Tendsto K atTop (𝓝 K')) (i j k l : Fin n) :
    Tendsto (fun r => dPhi c (J r) (K r) i j k l) atTop (𝓝 (dPhi c J' K' i j k l)) := by
  have e : ∀ {F : ℕ → Sys n m} {F' : Sys n m}, Tendsto F atTop (𝓝 F') → ∀ s i j,
      Tendsto (fun r => F r s i j) atTop (𝓝 (F' s i j)) := fun h s i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h s) i) j
  have a := e hJ
  have b := e hK
  unfold dPhi
  refine tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul ?_
  exact ((((b _ _ _).mul (a _ _ _)).add ((a _ _ _).mul (b _ _ _))).sub
    (((b _ _ _).mul (a _ _ _)).add ((a _ _ _).mul (b _ _ _)))).sub
    (tendsto_const_nhds.mul (((b _ _ _).mul (a _ _ _)).add ((a _ _ _).mul (b _ _ _))))

lemma act_smul (x : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (R : Ten n) (i j k l : Fin n) :
    Act (x • A) R i j k l = x * Act A R i j k l := by
  simp only [Act, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Rotated systems leave the minimizer in the direction of the rotation. -/
lemma rot_lim {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    {g : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : g 0 = 1)
    (hg : ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t)
    {J0 : ℕ → Matrix (Fin n) (Fin n) ℝ} {J' : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Tendsto J0 atTop (𝓝 J')) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hne : ∀ᶠ r in atTop, ε r ≠ 0) :
    Tendsto (fun r => (ε r)⁻¹ • ((g (-ε r)).transpose * J0 r * g (-ε r) - J0 r)) atTop
      (𝓝 (J' * A - A * J')) := by
  obtain ⟨H, hHd⟩ : ∃ H : ℕ → Matrix (Fin n) (Fin n) ℝ, ∀ r, H r = (ε r)⁻¹ • (g (-ε r) - 1) :=
    ⟨_, fun _ => rfl⟩
  have hH : Tendsto H atTop (𝓝 A) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hg 0 a b))
    have h2 : Tendsto (fun r => -ε r) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hε.neg, ?_⟩
      filter_upwards [hne] with r hr
      simpa using hr
    have h3 := (h1.comp h2).neg
    have h4 : -(-∑ c, A a c * g 0 c b) = A a b := by
      rw [h0, neg_neg, ← Matrix.mul_apply, Matrix.mul_one]
    rw [h4] at h3
    refine h3.congr fun r => ?_
    simp only [hHd, Function.comp, h0, zero_add, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      inv_neg]
    ring
  have hHt : Tendsto (fun r => (H r).transpose) atTop (𝓝 A.transpose) :=
    ((continuous_id.matrix_transpose).tendsto A).comp hH
  have h5 : Tendsto (fun r => ((H r).transpose * J0 r + J0 r * H r) +
      ε r • ((H r).transpose * J0 r * H r)) atTop
      (𝓝 ((A.transpose * J' + J' * A) + (0 : ℝ) • (A.transpose * J' * A))) :=
    ((hHt.mul hJ).add (hJ.mul hH)).add (hε.smul ((hHt.mul hJ).mul hH))
  have e : (A.transpose * J' + J' * A) + (0 : ℝ) • (A.transpose * J' * A) = J' * A - A * J' := by
    rw [zero_smul, add_zero, hA, Matrix.neg_mul]
    abel
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [hne] with r hr
  have h6 : g (-ε r) = 1 + ε r • H r := by
    simp only [hHd, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  rw [h6, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  have h7 : (1 + ε r • (H r).transpose) * J0 r * (1 + ε r • H r) - J0 r =
      ε r • (((H r).transpose * J0 r + J0 r * H r) + ε r • ((H r).transpose * J0 r * H r)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  rw [h7, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem core (a : ℝ) (c : Fin m → ℝ) {S : ℝ → Ten n} {S' : Ten n}
    (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hτ0 : ∀ r, τ r ≠ 0)
    {J1 J0 K : ℕ → Sys n m} {J' K' : Sys n m}
    (h1 : ∀ r, Cliff (n := n) (J1 r)) (h1S : ∀ r, S (τ r) = Phi a c (J1 r))
    (h0 : ∀ r, Cliff (n := n) (J0 r)) (h0S : ∀ r, Phi a c (J0 r) = S 0)
    (hmin : ∀ r (J : Sys n m), Cliff (n := n) J → Phi a c J = S 0 →
      ‖J1 r - J0 r‖ ≤ ‖J1 r - J‖)
    (hK : ∀ r, J1 r = J0 r + ‖J1 r - J0 r‖ • K r)
    (hε : Tendsto (fun r => ‖J1 r - J0 r‖) atTop (𝓝 0))
    (hJ' : Tendsto J0 atTop (𝓝 J')) (hK' : Tendsto K atTop (𝓝 K')) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  obtain ⟨ε, hεd⟩ : ∃ ε : ℕ → ℝ, ∀ r, ε r = ‖J1 r - J0 r‖ := ⟨_, fun _ => rfl⟩
  simp only [← hεd] at hK hε hmin
  have slope : ∀ i j k l, Tendsto (fun r => (τ r)⁻¹ * (S (τ r) i j k l - S 0 i j k l)) atTop
      (𝓝 (S' i j k l)) := by
    intro i j k l
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hS i j k l)
    have h3 := h2.comp (tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτ0⟩)
    simpa [Function.comp_def] using h3
  by_cases hf : ∃ᶠ r in atTop, ε r = 0
  · refine ⟨0, by simp, ?_⟩
    funext i j k l
    have h2 : Act (0 : Matrix (Fin n) (Fin n) ℝ) (S 0) i j k l = 0 := by simp [Act]
    rw [h2]
    by_contra hne
    refine hf ?_
    filter_upwards [(slope i j k l).eventually_ne hne] with r hr h3
    apply hr
    have h4 : J1 r = J0 r := by rw [hK r, h3, zero_smul, add_zero]
    rw [h1S, h4, h0S, sub_self, mul_zero]
  have hne : ∀ᶠ r in atTop, ε r ≠ 0 := not_frequently.1 hf
  have hKe : ∀ r s i j, J1 r s i j = J0 r s i j + ε r * K r s i j := fun r s i j => by
    conv_lhs => rw [hK r]
    rfl
  -- linearized relations
  have hCl : Cliff (n := n) J' :=
    cliff_closed.mem_of_tendsto hJ' (Eventually.of_forall fun r => h0 r)
  have mJ : ∀ s, Tendsto (fun r => (Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (Matrix.of (J' s))) := fun s => tendsto_pi_nhds.1 hJ' s
  have mK : ∀ s, Tendsto (fun r => (Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (Matrix.of (K' s))) := fun s => tendsto_pi_nhds.1 hK' s
  have hKm : ∀ r s, (Matrix.of (J1 r s) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.of (J0 r s) + ε r • Matrix.of (K r s) := fun r s => by
    ext i j
    exact hKe r s i j
  have anti : ∀ {J : Sys n m}, Cliff (n := n) J → ∀ s t,
      (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J t) +
        Matrix.of (J t) * Matrix.of (J s) = if s = t then -(2 : ℝ) • 1 else 0 := by
    intro J hJ s t
    split_ifs with h
    · subst h
      have : (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J s) = -1 := hJ.2.1 s
      rw [this, neg_smul, two_smul]
      abel
    · have : (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J t) =
        -(Matrix.of (J t) * Matrix.of (J s)) := hJ.2.2 s t h
      rw [this]
      abel
  have hKs : ∀ s, (Matrix.of (K' s) : Matrix (Fin n) (Fin n) ℝ).transpose = -Matrix.of (K' s) := by
    intro s
    have h2 : Tendsto (fun r => (Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ).transpose +
        Matrix.of (K r s)) atTop (𝓝 ((Matrix.of (K' s)).transpose + Matrix.of (K' s))) :=
      (((continuous_id.matrix_transpose).tendsto _).comp (mK s)).add (mK s)
    have h3 : (Matrix.of (K' s) : Matrix (Fin n) (Fin n) ℝ).transpose + Matrix.of (K' s) = 0 := by
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hne] with r hr
      have h4 : (Matrix.of (J1 r s) : Matrix (Fin n) (Fin n) ℝ).transpose = -Matrix.of (J1 r s) :=
        (h1 r).1 s
      have h5 : (Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ).transpose = -Matrix.of (J0 r s) :=
        (h0 r).1 s
      rw [hKm, Matrix.transpose_add, h5, Matrix.transpose_smul] at h4
      have h6 : ε r • ((Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ).transpose +
          Matrix.of (K r s)) = 0 := by
        rw [smul_add]
        have := congrArg (fun M => M + Matrix.of (J0 r s) + ε r • Matrix.of (K r s)) h4
        simp only [neg_add] at this
        rw [show -(Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ) +
          ε r • (Matrix.of (K r s)).transpose + Matrix.of (J0 r s) + ε r • Matrix.of (K r s) =
          ε r • (Matrix.of (K r s)).transpose + ε r • Matrix.of (K r s) by abel] at this
        rw [this]
        abel
      exact ((smul_eq_zero.1 h6).resolve_left hr).symm
    exact eq_neg_of_add_eq_zero_left h3
  have hKr : ∀ s t, (Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (K' t) +
      Matrix.of (K' s) * Matrix.of (J' t) + (Matrix.of (K' t) * Matrix.of (J' s) +
        Matrix.of (J' t) * Matrix.of (K' s)) = 0 := by
    intro s t
    have h2 : Tendsto (fun r => ((Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.of (K r t) + Matrix.of (K r s) * Matrix.of (J0 r t) + (Matrix.of (K r t) *
        Matrix.of (J0 r s) + Matrix.of (J0 r t) * Matrix.of (K r s))) + ε r •
        (Matrix.of (K r s) * Matrix.of (K r t) + Matrix.of (K r t) * Matrix.of (K r s))) atTop
        (𝓝 (((Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (K' t) +
      Matrix.of (K' s) * Matrix.of (J' t) + (Matrix.of (K' t) * Matrix.of (J' s) +
        Matrix.of (J' t) * Matrix.of (K' s))) + (0 : ℝ) •
        (Matrix.of (K' s) * Matrix.of (K' t) + Matrix.of (K' t) * Matrix.of (K' s)))) :=
      ((((mJ s).mul (mK t)).add ((mK s).mul (mJ t))).add (((mK t).mul (mJ s)).add
        ((mJ t).mul (mK s)))).add (hε.smul (((mK s).mul (mK t)).add ((mK t).mul (mK s))))
    rw [zero_smul, add_zero] at h2
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hne] with r hr
    have h4 := anti (h1 r) s t
    rw [← anti (h0 r) s t, hKm, hKm] at h4
    have h6 : ε r • (((Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.of (K r t) + Matrix.of (K r s) * Matrix.of (J0 r t) + (Matrix.of (K r t) *
        Matrix.of (J0 r s) + Matrix.of (J0 r t) * Matrix.of (K r s))) + ε r •
        (Matrix.of (K r s) * Matrix.of (K r t) + Matrix.of (K r t) * Matrix.of (K r s))) = 0 := by
      rw [← sub_eq_zero] at h4
      rw [← h4]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel
    exact ((smul_eq_zero.1 h6).resolve_left hr).symm
  obtain ⟨A, hA, hAK⟩ := lin (J := J') (K := K') hCl hKs hKr
  have hR : Phi a c J' = S 0 := by
    funext i j k l
    refine tendsto_nhds_unique (((phi_cont a c i j k l).tendsto J').comp hJ') ?_
    refine tendsto_const_nhds.congr fun r => ?_
    simp only [Function.comp, h0S]
  have hL : Act A (S 0) = dPhi c J' K' := by
    rw [← hR]
    refine (act_phi hA a c J').trans ?_
    congr 1
    funext s
    exact (hAK s).symm
  -- the difference quotient in terms of K
  have quot : ∀ i j k l, Tendsto (fun r => dPhi c (J0 r) (K r) i j k l +
      ε r * Phi 0 c (K r) i j k l) atTop (𝓝 (dPhi c J' K' i j k l)) := by
    intro i j k l
    have h2 := (dphi_lim c hJ' hK' i j k l).add
      (hε.mul (((phi_cont 0 c i j k l).tendsto K').comp hK'))
    simpa [Function.comp_def] using h2
  have diff : ∀ r i j k l, S (τ r) i j k l - S 0 i j k l = ε r * (dPhi c (J0 r) (K r) i j k l +
      ε r * Phi 0 c (K r) i j k l) := by
    intro r i j k l
    rw [h1S, ← h0S r, Phi_expand a c (J0 r) (K r) (J1 r) (ε r) (hKe r)]
    ring
  by_cases hL0 : ∀ i j k l, Act A (S 0) i j k l = 0
  · exfalso
    obtain ⟨g, g0, gO, gd⟩ := exp_curve hA
    let JJ : ℕ → Sys n m := fun r s =>
      ((g (-ε r)).transpose * Matrix.of (J0 r s) * g (-ε r) : Matrix (Fin n) (Fin n) ℝ)
    have hJJ : Tendsto (fun r => (ε r)⁻¹ • (JJ r - J0 r)) atTop (𝓝 K') := by
      refine tendsto_pi_nhds.2 fun s => ?_
      have h2 := rot_lim hA g0 gd (mJ s) hε hne
      have h3 : (Matrix.of (J' s) * A - A * Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.of (K' s) := (hAK s).symm
      rw [h3] at h2
      exact h2
    have h2 := hK'.sub hJJ
    rw [sub_self] at h2
    have h3 : ∀ᶠ r in atTop, ‖K r - (ε r)⁻¹ • (JJ r - J0 r)‖ < 1 := by
      have := h2.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨r, hr, hr0⟩ := (h3.and hne).exists
    have hp : 0 < ε r := lt_of_le_of_ne (by rw [hεd]; exact norm_nonneg _) (Ne.symm hr0)
    have h4 := hmin r (JJ r) (cliff_frame (h0 r) (gO _)) (by
      have h5 := Phi_frame a c (J0 r) (g (-ε r)) (gO _)
      rw [h0S, rot_fix g0 gd hL0] at h5
      exact h5.symm)
    have h6 : J1 r - JJ r = ε r • (K r - (ε r)⁻¹ • (JJ r - J0 r)) := by
      conv_lhs => rw [hK r]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0, one_smul]
      abel
    rw [h6, norm_smul, Real.norm_of_nonneg hp.le] at h4
    nlinarith
  · push Not at hL0
    obtain ⟨i, j, k, l, hI⟩ := hL0
    rw [hL] at hI
    have ratio : Tendsto (fun r => (τ r)⁻¹ * ε r) atTop
        (𝓝 (S' i j k l / dPhi c J' K' i j k l)) := by
      refine ((slope i j k l).div (quot i j k l) hI).congr' ?_
      filter_upwards [(quot i j k l).eventually_ne hI] with r hr
      simp only [Pi.div_apply]
      rw [diff, ← mul_assoc]
      exact mul_div_cancel_right₀ _ hr
    refine ⟨(S' i j k l / dPhi c J' K' i j k l) • A, by rw [Matrix.transpose_smul, hA, smul_neg],
      ?_⟩
    funext i' j' k' l'
    rw [act_smul, hL]
    refine tendsto_nhds_unique (slope i' j' k' l') ((ratio.mul (quot i' j' k' l')).congr fun r => ?_)
    rw [diff]
    ring

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2


namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1
open Matrix Filter

variable {n m : ℕ}

theorem tangent_seq (a : ℝ) (c : Fin m → ℝ) {S : ℝ → Ten n} {S' : Ten n}
    (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hτ0 : ∀ r, τ r ≠ 0)
    {J1 : ℕ → Sys n m} (h1 : ∀ r, Cliff (n := n) (J1 r)) (h1S : ∀ r, S (τ r) = Phi a c (J1 r)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  obtain ⟨J', hJ'C, φ, hφ, hlim⟩ := cliff_compact.tendsto_subseq h1
  have hR : Phi a c J' = S 0 := by
    funext i j k l
    refine tendsto_nhds_unique (((phi_cont a c i j k l).tendsto J').comp hlim) ?_
    have h2 := (hS i j k l).continuousAt.tendsto.comp (hτ.comp hφ.tendsto_atTop)
    refine h2.congr fun r => ?_
    simp only [Function.comp, h1S]
  have hcl : IsClosed {J : Sys n m | Phi a c J = S 0} :=
    isClosed_eq (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      continuous_pi fun l => phi_cont a c i j k l) continuous_const
  have hC0 := (cliff_compact (n := n) (m := m)).inter_right hcl
  have hex : ∀ r, ∃ J0 : Sys n m, (Cliff (n := n) J0 ∧ Phi a c J0 = S 0) ∧
      ∀ J : Sys n m, Cliff (n := n) J → Phi a c J = S 0 → ‖J1 (φ r) - J0‖ ≤ ‖J1 (φ r) - J‖ := by
    intro r
    obtain ⟨J0, hJ0, hm⟩ := hC0.exists_isMinOn ⟨J', hJ'C, hR⟩
      (f := fun J => ‖J1 (φ r) - J‖) (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨J0, hJ0, fun J hJ hJS => hm ⟨hJ, hJS⟩⟩
  choose J0 hJ0 hmin using hex
  have hball : ∀ r, ‖J1 (φ r) - J0 r‖⁻¹ • (J1 (φ r) - J0 r) ∈
      Metric.closedBall (0 : Sys n m) 1 := by
    intro r
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨K', -, ψ, hψ, hK'⟩ := (isCompact_closedBall (0 : Sys n m) 1).tendsto_subseq hball
  have hd : Tendsto (fun r => ‖J1 (φ r) - J'‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hd1 : Tendsto (fun r => ‖J1 (φ r) - J0 r‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun r => hmin r J' hJ'C hR) hd
  have hJ0' : Tendsto J0 atTop (𝓝 J') := by
    have h2 : Tendsto (fun r => J1 (φ r) - J0 r) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hd1
    have h3 := hlim.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun r => ?_
    simp [Function.comp]
  refine core a c hS ((hτ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) (fun r => hτ0 _)
    (J1 := fun r => J1 (φ (ψ r))) (J0 := fun r => J0 (ψ r))
    (K := fun r => ‖J1 (φ (ψ r)) - J0 (ψ r)‖⁻¹ • (J1 (φ (ψ r)) - J0 (ψ r))) (J' := J') (K' := K')
    (fun r => h1 _) (fun r => h1S _) (fun r => (hJ0 _).1) (fun r => (hJ0 _).2)
    (fun r => hmin _) (fun r => ?_) (hd1.comp hψ.tendsto_atTop) (hJ0'.comp hψ.tendsto_atTop) hK'
  by_cases h : ‖J1 (φ (ψ r)) - J0 (ψ r)‖ = 0
  · have := norm_eq_zero.1 h
    rw [h, zero_smul, add_zero]
    exact sub_eq_zero.1 this
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
    abel

theorem tangent {P : Polynomial ℝ} {S : ℝ → Ten n} {S' : Ten n} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    (hC : ∀ t ∈ Set.Ioo (-ε) ε, ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ)
      (J : Fin m → Matrix (Fin n) (Fin n) ℝ), Cliff J ∧ S t = Phi a c J)
    (hP : ∀ t ∈ Set.Ioo (-ε) ε, ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (jac (S t) u).charpoly = P) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  by_cases hn : n < 2
  · refine ⟨0, by simp, ?_⟩
    funext i j k l
    have h1 : HasDerivAt (fun t => S t i j k l) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show -ε < 0 by linarith) hε] with t ht
      obtain ⟨m, a, c, J, hJ, h⟩ := hC t ht
      rw [h, small hn hJ]
    rw [(hS i j k l).unique h1]
    simp [Act]
  push Not at hn
  let I := Σ m : Fin n, (P.roots.toFinset) × (Fin m → P.roots.toFinset)
  let τ : ℕ → ℝ := fun r => ε / (r + 2)
  have hτm : ∀ r, τ r ∈ Set.Ioo (-ε) ε := by
    intro r
    have h2 : (0 : ℝ) < r + 2 := by positivity
    have h3 : 0 < τ r := div_pos hε h2
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ h2]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hτ0 : ∀ r, τ r ≠ 0 := fun r => (div_pos hε (by positivity)).ne'
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hex : ∀ r, ∃ i : I, ∃ J : Fin i.1 → Matrix (Fin n) (Fin n) ℝ, Cliff J ∧
      S (τ r) = Phi (i.2.1 : ℝ) (fun s => ((i.2.2 s : ℝ) - i.2.1) / 3) J := by
    intro r
    obtain ⟨m, a, c, J, hJ, h⟩ := hC _ (hτm r)
    have h2 := hP _ (hτm r)
    rw [h] at h2
    obtain ⟨a', c', hm, he, ha, hc⟩ := params hn hJ h2
    refine ⟨⟨⟨m, hm⟩, ⟨a', ha⟩, fun s => ⟨a' + 3 * c' s, hc s⟩⟩, J, hJ, ?_⟩
    rw [h, he]
    congr 1
    funext s
    change c' s = (a' + 3 * c' s - a') / 3
    ring
  choose i hi using hex
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber i
  have hfr : ∃ᶠ r in atTop, i r = y :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hy)
  obtain ⟨φ, hφ, hφy⟩ := extraction_of_frequently_atTop hfr
  have h3 : ∀ r, ∃ J : Fin y.1 → Matrix (Fin n) (Fin n) ℝ, Cliff J ∧
      S (τ (φ r)) = Phi (y.2.1 : ℝ) (fun s => ((y.2.2 s : ℝ) - y.2.1) / 3) J := by
    intro r
    have := hi (φ r)
    rw [hφy r] at this
    exact this
  choose J hJ hJS using h3
  exact tangent_seq _ _ hS (hτ.comp hφ.tendsto_atTop) (fun r => hτ0 _) (J1 := J) hJ hJS

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro n U G P hU hG hs hp hP hC x hx E hE v
  have hg : Good G U := ⟨hU, hG, hs, hp⟩
  obtain ⟨y, Et, ε, hε, hy0, hE0, hyU, hder⟩ := curve hg hx E hE (WithLp.toLp 2 fun u => E u v)
  obtain ⟨A, hA, h⟩ := tangent (P := P) (S := fun t => T4 (Et t) (low G (y t))) hε hder
    (fun t ht => by
      obtain ⟨hyt, hEt⟩ := hyU t ht
      obtain ⟨E', hE', m, a, c, J, hJ1, hJ2, hJ3, hJ⟩ := hC (y t) hyt
      have hEF : E' * (E'.transpose * G (y t)) = 1 := mul_eq_one_comm.1 hE'
      have hGs : (G (y t)).transpose = G (y t) := by
        ext i j
        exact hs _ _ _
      obtain ⟨O, hO⟩ : ∃ O, O = E'.transpose * G (y t) * Et t := ⟨_, rfl⟩
      have h1 : E' * O = Et t := by
        rw [hO, ← Matrix.mul_assoc, hEF, Matrix.one_mul]
      have h2 : O.transpose * O = 1 := by
        have : O.transpose = (Et t).transpose * G (y t) * E' := by
          rw [hO, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs,
            Matrix.mul_assoc]
        rw [this, Matrix.mul_assoc, h1, hEt]
      refine ⟨m, a, c, fun s => O.transpose * J s * O, cliff_frame ⟨hJ1, hJ2, hJ3⟩ h2, ?_⟩
      have h3 : T4 E' (low G (y t)) = Phi a c J := by
        funext i j k l
        exact hJ i j k l
      beta_reduce
      rw [← h1, T4_comp, h3, Phi_frame a c J O h2])
    (fun t ht w hw => by
      obtain ⟨hyt, hEt⟩ := hyU t ht
      have hEF : Et t * ((Et t).transpose * G (y t)) = 1 := mul_eq_one_comm.1 hEt
      have h1 := jacobi_frame hT (E := Et t) (hs (y t)) (curvature G (y t)) w
      refine (congrArg Matrix.charpoly h1).trans ?_
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hEF, Matrix.one_mul]
      exact hP (y t) hyt (WithLp.toLp 2 ((Et t).mulVec w)) (frame_unit hEt w hw))
  refine ⟨A, hA, fun i j k l => ?_⟩
  have h1 := congrFun (congrFun (congrFun (congrFun h i) j) k) l
  beta_reduce at h1
  rw [hE0, hy0, T4_sum] at h1
  simp only [T4_smul] at h1
  exact h1

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H2.main
