import OMAStatements.S_mo_265462
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

open OMA.S_mo_265462

namespace OMA.P_mo_265462

noncomputable section

lemma sumFin_eq_sum : ∀ (n : Nat) (g : Fin n → Rat), sumFin n g = ∑ i : Fin n, g i
  | 0, g => by simp [sumFin]
  | n + 1, g => by
    rw [sumFin, sumFin_eq_sum n (fun i => g i.castSucc), Fin.sum_univ_castSucc]
    rfl

lemma sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  simp [sumFin_eq_sum]

lemma sumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  simp only [sumFin_eq_sum]
  exact Finset.sum_congr rfl fun i _ => h i

lemma sumFin_add (n : Nat) (f g : Fin n → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  simp only [sumFin_eq_sum, Finset.sum_add_distrib]

lemma sumFin_sub (n : Nat) (f g : Fin n → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  simp only [sumFin_eq_sum, Finset.sum_sub_distrib]

lemma sumFin_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  simp only [sumFin_eq_sum, Finset.mul_sum]

lemma sumFin_mul_right (n : Nat) (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  simp only [sumFin_eq_sum, Finset.sum_mul]

lemma sumFin_comm (m n : Nat) (f : Fin m → Fin n → Rat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  simp only [sumFin_eq_sum]
  exact Finset.sum_comm

lemma sumFin_ite_left (n : Nat) (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => (if k = i then (1 : Rat) else 0) * f i) = f k := by
  rw [sumFin_eq_sum]
  simp

lemma sumFin_ite_left' (n : Nat) (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => (if i = k then (1 : Rat) else 0) * f i) = f k := by
  rw [sumFin_eq_sum]
  simp

lemma sumFin_ite_right (n : Nat) (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => f i * (if k = i then (1 : Rat) else 0)) = f k := by
  rw [sumFin_eq_sum]
  simp

lemma sumFin_ite_right' (n : Nat) (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => f i * (if i = k then (1 : Rat) else 0)) = f k := by
  rw [sumFin_eq_sum]
  simp

lemma applyLin_compMat {l m n : Nat} (g : Fin n → Fin m → Rat)
    (f : Fin m → Fin l → Rat) (v : Fin l → Rat) :
    applyLin (compMat g f) v = applyLin g (applyLin f v) := by
  funext a
  simp only [applyLin, compMat]
  have h1 : ∀ b, g a b * sumFin l (fun k => f b k * v k) =
      sumFin l (fun k => g a b * f b k * v k) := by
    intro b
    rw [← sumFin_mul_left]
    exact sumFin_congr fun k => by ring
  have h2 : ∀ k, sumFin m (fun b => g a b * f b k) * v k =
      sumFin m (fun b => g a b * f b k * v k) := by
    intro k
    rw [← sumFin_mul_right]
  rw [sumFin_congr h2, sumFin_comm, sumFin_congr h1]

lemma compMat_assoc {k l m n : Nat} (h : Fin n → Fin m → Rat)
    (g : Fin m → Fin l → Rat) (f : Fin l → Fin k → Rat) :
    compMat (compMat h g) f = compMat h (compMat g f) := by
  funext a c
  simp only [compMat]
  have h1 : ∀ b, sumFin m (fun d => h a d * g d b) * f b c =
      sumFin m (fun d => h a d * g d b * f b c) := by
    intro b
    rw [← sumFin_mul_right]
  have h2 : ∀ d, h a d * sumFin l (fun b => g d b * f b c) =
      sumFin l (fun b => h a d * g d b * f b c) := by
    intro d
    rw [← sumFin_mul_left]
    exact sumFin_congr fun b => by ring
  rw [sumFin_congr h1, sumFin_comm, sumFin_congr h2]

lemma compMat_id_left {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat (fun a b : Fin n => if a = b then (1 : Rat) else 0) f = f := by
  funext a k
  exact sumFin_ite_left n a (fun b => f b k)

lemma compMat_id_right {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat f (fun a b : Fin m => if a = b then (1 : Rat) else 0) = f := by
  funext a k
  exact sumFin_ite_right' m k (fun b => f a b)

lemma isCoalgHom_id {m : Nat} (D : FinCoalgData m) :
    IsCoalgHom D D (fun a b : Fin m => if a = b then (1 : Rat) else 0) := by
  constructor
  · intro k a b
    rw [sumFin_ite_right' m k (fun c => D.Δ c a b)]
    symm
    calc sumFin m (fun i => sumFin m (fun j => D.Δ k i j * (if a = i then 1 else 0) * (if b = j then 1 else 0)))
        = sumFin m (fun i => sumFin m (fun j => (D.Δ k i j * (if a = i then 1 else 0)) * (if b = j then 1 else 0))) := by
          exact sumFin_congr fun i => sumFin_congr fun j => by ring
      _ = sumFin m (fun i => D.Δ k i b * (if a = i then 1 else 0)) := by
          exact sumFin_congr fun i => sumFin_ite_right m b (fun j => D.Δ k i j * (if a = i then 1 else 0))
      _ = D.Δ k a b := sumFin_ite_right m a (fun i => D.Δ k i b)
  · intro k
    exact sumFin_ite_right' m k (fun c => D.ε c)

lemma isCoalgHom_comp {l m n : Nat} {T : FinCoalgData l} {D : FinCoalgData m} {C : FinCoalgData n}
    {g : Fin m → Fin l → Rat} {f : Fin n → Fin m → Rat}
    (hg : IsCoalgHom T D g) (hf : IsCoalgHom D C f) :
    IsCoalgHom T C (compMat f g) := by
  constructor
  · intro t a b
    simp only [compMat]
    calc sumFin n (fun c => C.Δ c a b * sumFin m (fun d => f c d * g d t))
        = sumFin n (fun c => sumFin m (fun d => (C.Δ c a b * f c d) * g d t)) := by
          refine sumFin_congr fun c => ?_
          rw [← sumFin_mul_left]
          exact sumFin_congr fun d => by ring
      _ = sumFin m (fun d => sumFin n (fun c => (C.Δ c a b * f c d) * g d t)) := sumFin_comm _ _ _
      _ = sumFin m (fun d => (sumFin n (fun c => C.Δ c a b * f c d)) * g d t) := by
          exact sumFin_congr fun d => sumFin_mul_right _ _ _
      _ = sumFin m (fun d => sumFin m (fun i => sumFin m (fun j => D.Δ d i j * f a i * f b j)) * g d t) := by
          refine sumFin_congr fun d => ?_
          rw [hf.1 d a b]
      _ = sumFin m (fun d => sumFin m (fun i => sumFin m (fun j => (D.Δ d i j * g d t) * f a i * f b j))) := by
          refine sumFin_congr fun d => ?_
          rw [← sumFin_mul_right]
          refine sumFin_congr fun i => ?_
          rw [← sumFin_mul_right]
          exact sumFin_congr fun j => by ring
      _ = sumFin m (fun i => sumFin m (fun d => sumFin m (fun j => (D.Δ d i j * g d t) * f a i * f b j))) :=
          sumFin_comm _ _ _
      _ = sumFin m (fun i => sumFin m (fun j => sumFin m (fun d => (D.Δ d i j * g d t) * f a i * f b j))) := by
          exact sumFin_congr fun i => sumFin_comm _ _ _
      _ = sumFin m (fun i => sumFin m (fun j => (sumFin m (fun d => D.Δ d i j * g d t)) * f a i * f b j)) := by
          refine sumFin_congr fun i => sumFin_congr fun j => ?_
          have hmul : sumFin m (fun d => (D.Δ d i j * g d t) * f a i * f b j) =
              sumFin m (fun d => (D.Δ d i j * g d t) * (f a i * f b j)) :=
            sumFin_congr fun d => by ring
          rw [hmul, sumFin_mul_right]
          ring
      _ = sumFin m (fun i => sumFin m (fun j =>
            sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * g j v)) * f a i * f b j)) := by
          refine sumFin_congr fun i => sumFin_congr fun j => ?_
          rw [hg.1 t i j]
      _ = sumFin l (fun u => sumFin l (fun v =>
            T.Δ t u v * sumFin m (fun i => f a i * g i u) * sumFin m (fun j => f b j * g j v))) := by
          have expandL : ∀ i j,
              sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * g j v)) * f a i * f b j =
                sumFin l (fun u => sumFin l (fun v => T.Δ t u v * (f a i * g i u) * (f b j * g j v))) := by
            intro i j
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun u => ?_
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            exact sumFin_congr fun v => by ring
          simp_rw [expandL]
          have swap0 : ∀ i, sumFin m (fun j => sumFin l (fun u => sumFin l (fun v => T.Δ t u v * (f a i * g i u) * (f b j * g j v)))) =
              sumFin l (fun u => sumFin m (fun j => sumFin l (fun v => T.Δ t u v * (f a i * g i u) * (f b j * g j v)))) :=
            fun i => sumFin_comm _ _ _
          rw [sumFin_congr swap0, sumFin_comm m l]
          refine sumFin_congr fun u => ?_
          have swap1 : sumFin m (fun i => sumFin m (fun j => sumFin l (fun v => T.Δ t u v * (f a i * g i u) * (f b j * g j v)))) =
              sumFin m (fun i => sumFin l (fun v => sumFin m (fun j => T.Δ t u v * (f a i * g i u) * (f b j * g j v)))) :=
            sumFin_congr fun i => sumFin_comm _ _ _
          rw [swap1, sumFin_comm m l]
          refine sumFin_congr fun v => ?_
          have factor : sumFin m (fun i => sumFin m (fun j => T.Δ t u v * (f a i * g i u) * (f b j * g j v))) =
              T.Δ t u v * sumFin m (fun i => f a i * g i u) * sumFin m (fun j => f b j * g j v) := by
            have inner : ∀ i, sumFin m (fun j => T.Δ t u v * (f a i * g i u) * (f b j * g j v)) =
                (T.Δ t u v * (f a i * g i u)) * sumFin m (fun j => f b j * g j v) := by
              intro i
              rw [sumFin_mul_left]
            simp_rw [inner, sumFin_mul_right, sumFin_mul_left]
          exact factor
  · intro t
    simp only [compMat]
    calc sumFin n (fun c => C.ε c * sumFin m (fun d => f c d * g d t))
        = sumFin n (fun c => sumFin m (fun d => (C.ε c * f c d) * g d t)) := by
          refine sumFin_congr fun c => ?_
          rw [← sumFin_mul_left]
          exact sumFin_congr fun d => by ring
      _ = sumFin m (fun d => sumFin n (fun c => (C.ε c * f c d) * g d t)) := sumFin_comm _ _ _
      _ = sumFin m (fun d => sumFin n (fun c => C.ε c * f c d) * g d t) := by
          exact sumFin_congr fun d => sumFin_mul_right _ _ _
      _ = sumFin m (fun d => D.ε d * g d t) := by
          exact sumFin_congr fun d => by rw [hf.2 d]
      _ = T.ε t := hg.2 t

lemma isSurj_iff_rightInv {m n : Nat} (f : Fin n → Fin m → Rat) :
    IsSurj f ↔ ∃ s : Fin m → Fin n → Rat, compMat f s = fun a b => if a = b then 1 else 0 := by
  constructor
  · intro hsurj
    choose col hcol using fun b : Fin n => hsurj (fun a => if a = b then 1 else 0)
    refine ⟨fun k b => col b k, ?_⟩
    funext a b
    exact congrFun (hcol b) a
  · rintro ⟨s, hs⟩ w
    refine ⟨applyLin s w, ?_⟩
    rw [← applyLin_compMat, hs]
    funext a
    exact sumFin_ite_left n a w

/-! ## Part 1a -/

lemma part1a_pairMap {m n l : Nat} (D : FinCoalgData m) (T : FinCoalgData l)
    (f : Fin n → Fin m → Rat) (g h : Fin m → Fin l → Rat)
    (hT : IsCoalg T)
    (hg : IsCoalgHom T D g) (hh : IsCoalgHom T D h)
    (hfg : compMat f g = compMat f h) (t : Fin l) :
    InCotensor D f (pairMap T g h t) ∧
    pi1 D (pairMap T g h t) = (fun i => g i t) ∧
    pi2 D (pairMap T g h t) = (fun j => h j t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a j
    simp only [pairMap]
    have hL :
        sumFin m (fun p => sumFin m (fun r =>
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g p u * h j v)) * D.Δ p i r * f a r)) =
        sumFin l (fun u => sumFin l (fun v => sumFin l (fun u1 => sumFin l (fun u2 =>
          T.Δ t u v * T.Δ u u1 u2 * g i u1 * sumFin m (fun r => f a r * g r u2) * h j v)))) := by
      have s1 : ∀ p r,
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g p u * h j v)) * D.Δ p i r * f a r =
            sumFin l (fun u => sumFin l (fun v => T.Δ t u v * (D.Δ p i r * g p u) * f a r * h j v)) := by
        intro p r
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun u => ?_
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        exact sumFin_congr fun v => by ring
      simp_rw [s1]
      have s2 : ∀ p, sumFin m (fun r => sumFin l (fun u => sumFin l (fun v =>
          T.Δ t u v * (D.Δ p i r * g p u) * f a r * h j v))) =
          sumFin l (fun u => sumFin l (fun v => sumFin m (fun r =>
          T.Δ t u v * (D.Δ p i r * g p u) * f a r * h j v))) := by
        intro p
        rw [sumFin_comm]
        exact sumFin_congr fun u => sumFin_comm _ _ _
      simp_rw [s2]
      rw [sumFin_comm m l]
      refine sumFin_congr fun u => ?_
      rw [sumFin_comm m l]
      refine sumFin_congr fun v => ?_
      rw [sumFin_comm m m]
      have s3 : sumFin m (fun r => sumFin m (fun p =>
          T.Δ t u v * (D.Δ p i r * g p u) * f a r * h j v)) =
          sumFin m (fun r =>
            T.Δ t u v * sumFin m (fun p => D.Δ p i r * g p u) * f a r * h j v) := by
        refine sumFin_congr fun r => ?_
        have : (fun p => T.Δ t u v * (D.Δ p i r * g p u) * f a r * h j v) =
            (fun p => (D.Δ p i r * g p u) * (T.Δ t u v * f a r * h j v)) := by
          funext p; ring
        rw [this, sumFin_mul_right]
        ring
      rw [s3]
      have s4 : sumFin m (fun r =>
          T.Δ t u v * sumFin m (fun p => D.Δ p i r * g p u) * f a r * h j v) =
          sumFin m (fun r =>
            T.Δ t u v * sumFin l (fun u1 => sumFin l (fun u2 => T.Δ u u1 u2 * g i u1 * g r u2)) * f a r * h j v) := by
        refine sumFin_congr fun r => ?_
        rw [hg.1 u i r]
      rw [s4]
      have s5 : ∀ r,
          T.Δ t u v * sumFin l (fun u1 => sumFin l (fun u2 => T.Δ u u1 u2 * g i u1 * g r u2)) * f a r * h j v =
            sumFin l (fun u1 => sumFin l (fun u2 => T.Δ t u v * T.Δ u u1 u2 * g i u1 * (f a r * g r u2) * h j v)) := by
        intro r
        rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun u1 => ?_
        rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
        exact sumFin_congr fun u2 => by ring
      simp_rw [s5]
      rw [sumFin_comm m l]
      refine sumFin_congr fun u1 => ?_
      rw [sumFin_comm m l]
      refine sumFin_congr fun u2 => ?_
      have : (fun r => T.Δ t u v * T.Δ u u1 u2 * g i u1 * (f a r * g r u2) * h j v) =
          (fun r => (f a r * g r u2) * (T.Δ t u v * T.Δ u u1 u2 * g i u1 * h j v)) := by
        funext r; ring
      rw [this, sumFin_mul_right]
      ring
    have hR :
        sumFin m (fun q => sumFin m (fun s =>
          sumFin l (fun u1 => sumFin l (fun w => T.Δ t u1 w * g i u1 * h q w)) * D.Δ q s j * f a s)) =
        sumFin l (fun u1 => sumFin l (fun w => sumFin l (fun u2 => sumFin l (fun v =>
          T.Δ t u1 w * T.Δ w u2 v * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v)))) := by
      have s1 : ∀ q s,
          sumFin l (fun u1 => sumFin l (fun w => T.Δ t u1 w * g i u1 * h q w)) * D.Δ q s j * f a s =
            sumFin l (fun u1 => sumFin l (fun w => T.Δ t u1 w * g i u1 * (D.Δ q s j * h q w) * f a s)) := by
        intro q s
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun u1 => ?_
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        exact sumFin_congr fun w => by ring
      simp_rw [s1]
      have s2 : ∀ q, sumFin m (fun s => sumFin l (fun u1 => sumFin l (fun w =>
          T.Δ t u1 w * g i u1 * (D.Δ q s j * h q w) * f a s))) =
          sumFin l (fun u1 => sumFin l (fun w => sumFin m (fun s =>
          T.Δ t u1 w * g i u1 * (D.Δ q s j * h q w) * f a s))) := by
        intro q
        rw [sumFin_comm]
        exact sumFin_congr fun u1 => sumFin_comm _ _ _
      simp_rw [s2]
      rw [sumFin_comm m l]
      refine sumFin_congr fun u1 => ?_
      rw [sumFin_comm m l]
      refine sumFin_congr fun w => ?_
      rw [sumFin_comm m m]
      have s3 : sumFin m (fun s => sumFin m (fun q =>
          T.Δ t u1 w * g i u1 * (D.Δ q s j * h q w) * f a s)) =
          sumFin m (fun s =>
            T.Δ t u1 w * g i u1 * sumFin m (fun q => D.Δ q s j * h q w) * f a s) := by
        refine sumFin_congr fun s => ?_
        have : (fun q => T.Δ t u1 w * g i u1 * (D.Δ q s j * h q w) * f a s) =
            (fun q => (D.Δ q s j * h q w) * (T.Δ t u1 w * g i u1 * f a s)) := by
          funext q; ring
        rw [this, sumFin_mul_right]
        ring
      rw [s3]
      have s4 : sumFin m (fun s =>
          T.Δ t u1 w * g i u1 * sumFin m (fun q => D.Δ q s j * h q w) * f a s) =
          sumFin m (fun s =>
            T.Δ t u1 w * g i u1 * sumFin l (fun u2 => sumFin l (fun v => T.Δ w u2 v * h s u2 * h j v)) * f a s) := by
        refine sumFin_congr fun s => ?_
        rw [hh.1 w s j]
      rw [s4]
      have s5 : ∀ s,
          T.Δ t u1 w * g i u1 * sumFin l (fun u2 => sumFin l (fun v => T.Δ w u2 v * h s u2 * h j v)) * f a s =
            sumFin l (fun u2 => sumFin l (fun v => T.Δ t u1 w * T.Δ w u2 v * g i u1 * (f a s * h s u2) * h j v)) := by
        intro s
        rw [← sumFin_mul_left, ← sumFin_mul_right]
        refine sumFin_congr fun u2 => ?_
        rw [← sumFin_mul_left, ← sumFin_mul_right]
        exact sumFin_congr fun v => by ring
      simp_rw [s5]
      rw [sumFin_comm m l]
      refine sumFin_congr fun u2 => ?_
      rw [sumFin_comm m l]
      refine sumFin_congr fun v => ?_
      have : (fun s => T.Δ t u1 w * T.Δ w u2 v * g i u1 * (f a s * h s u2) * h j v) =
          (fun s => (f a s * h s u2) * (T.Δ t u1 w * T.Δ w u2 v * g i u1 * h j v)) := by
        funext s; ring
      rw [this, sumFin_mul_right]
      ring
    rw [hL, hR]
    have hfg' : ∀ u2, sumFin m (fun r => f a r * g r u2) = sumFin m (fun s => f a s * h s u2) :=
      fun u2 => congrFun (congrFun hfg a) u2
    simp_rw [hfg']
    have swap_L :
        sumFin l (fun u => sumFin l (fun v => sumFin l (fun u1 => sumFin l (fun u2 =>
          T.Δ t u v * T.Δ u u1 u2 * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v)))) =
        sumFin l (fun u1 => sumFin l (fun u2 => sumFin l (fun v =>
          (sumFin l (fun u => T.Δ t u v * T.Δ u u1 u2)) * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v))) := by
      rw [sumFin_comm]
      have : ∀ v, sumFin l (fun u => sumFin l (fun u1 => sumFin l (fun u2 =>
          T.Δ t u v * T.Δ u u1 u2 * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v))) =
          sumFin l (fun u1 => sumFin l (fun u2 => sumFin l (fun u =>
          T.Δ t u v * T.Δ u u1 u2 * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v))) := by
        intro v
        rw [sumFin_comm]
        exact sumFin_congr fun u1 => sumFin_comm _ _ _
      simp_rw [this]
      rw [sumFin_comm l l]
      refine sumFin_congr fun u1 => ?_
      rw [sumFin_comm l l]
      refine sumFin_congr fun u2 => sumFin_congr fun v => ?_
      have : (fun u => T.Δ t u v * T.Δ u u1 u2 * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v) =
          (fun u => (T.Δ t u v * T.Δ u u1 u2) * (g i u1 * sumFin m (fun s => f a s * h s u2) * h j v)) := by
        funext u; ring
      rw [this, sumFin_mul_right]
      ring
    have swap_R :
        sumFin l (fun u1 => sumFin l (fun w => sumFin l (fun u2 => sumFin l (fun v =>
          T.Δ t u1 w * T.Δ w u2 v * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v)))) =
        sumFin l (fun u1 => sumFin l (fun u2 => sumFin l (fun v =>
          (sumFin l (fun w => T.Δ t u1 w * T.Δ w u2 v)) * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v))) := by
      refine sumFin_congr fun u1 => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun u2 => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun v => ?_
      have : (fun w => T.Δ t u1 w * T.Δ w u2 v * g i u1 * sumFin m (fun s => f a s * h s u2) * h j v) =
          (fun w => (T.Δ t u1 w * T.Δ w u2 v) * (g i u1 * sumFin m (fun s => f a s * h s u2) * h j v)) := by
        funext w; ring
      rw [this, sumFin_mul_right]
      ring
    rw [swap_L, swap_R]
    refine sumFin_congr fun u1 => sumFin_congr fun u2 => sumFin_congr fun v => ?_
    rw [hT.1 t u1 u2 v]
  · funext i
    simp only [pi1, pairMap]
    have s1 : ∀ j,
        sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * h j v)) * D.ε j =
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * (D.ε j * h j v))) := by
      intro j
      rw [← sumFin_mul_right]
      refine sumFin_congr fun u => ?_
      rw [← sumFin_mul_right]
      exact sumFin_congr fun v => by ring
    simp_rw [s1]
    rw [sumFin_comm]
    have s2 : ∀ u, sumFin m (fun j => sumFin l (fun v => T.Δ t u v * g i u * (D.ε j * h j v))) =
        sumFin l (fun v => (T.Δ t u v * T.ε v) * g i u) := by
      intro u
      rw [sumFin_comm]
      refine sumFin_congr fun v => ?_
      rw [sumFin_mul_left, hh.2 v]
      ring
    rw [sumFin_congr s2]
    have s3 : ∀ u, sumFin l (fun v => (T.Δ t u v * T.ε v) * g i u) =
        (if t = u then 1 else 0) * g i u := by
      intro u
      rw [sumFin_mul_right, hT.2.2 t u]
    rw [sumFin_congr s3, sumFin_ite_left]
  · funext j
    simp only [pi2, pairMap]
    have s1 : ∀ i,
        D.ε i * sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * h j v)) =
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * (D.ε i * g i u) * h j v)) := by
      intro i
      rw [← sumFin_mul_left]
      refine sumFin_congr fun u => ?_
      rw [← sumFin_mul_left]
      exact sumFin_congr fun v => by ring
    simp_rw [s1]
    rw [sumFin_comm]
    have s2 : ∀ u, sumFin m (fun i => sumFin l (fun v => T.Δ t u v * (D.ε i * g i u) * h j v)) =
        sumFin l (fun v => (T.ε u * T.Δ t u v) * h j v) := by
      intro u
      rw [sumFin_comm]
      refine sumFin_congr fun v => ?_
      have : (fun i => T.Δ t u v * (D.ε i * g i u) * h j v) =
          (fun i => (D.ε i * g i u) * (T.Δ t u v * h j v)) := by
        funext i; ring
      rw [this, sumFin_mul_right, hg.2 u]
      ring
    simp_rw [s2]
    have : sumFin l (fun u => sumFin l (fun v => (T.ε u * T.Δ t u v) * h j v)) =
        sumFin l (fun v => (sumFin l (fun u => T.ε u * T.Δ t u v)) * h j v) := by
      rw [sumFin_comm]
      exact sumFin_congr fun v => sumFin_mul_right _ _ _
    rw [this]
    have s3 : ∀ v, sumFin l (fun u => T.ε u * T.Δ t u v) * h j v =
        (if t = v then 1 else 0) * h j v := by
      intro v
      rw [hT.2.1 t v]
    rw [sumFin_congr s3, sumFin_ite_left]

lemma part1a_inKer {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (v : Fin m → Rat) (hv : InCotensorDiff D f v) : InKer f v := by
  rcases hv with ⟨z, hz, rfl⟩
  funext a
  simp only [piDiff, applyLin, sumFin_sub, sub_eq_zero]
  have hsum :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)))) =
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)))) := by
    refine sumFin_congr fun i => sumFin_congr fun j => ?_
    rw [hz i a j]
  have hL :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)))) =
      sumFin m (fun r => f a r * pi1 D z r) := by
    have s1 : ∀ i j,
        D.ε i * D.ε j * sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)) =
          sumFin m (fun p => sumFin m (fun r => (D.ε i * D.Δ p i r) * (z p j * D.ε j * f a r))) := by
      intro i j
      rw [← sumFin_mul_left]
      refine sumFin_congr fun p => ?_
      rw [← sumFin_mul_left]
      exact sumFin_congr fun r => by ring
    simp_rw [s1]
    rw [sumFin_comm m m]
    have s2 : ∀ j,
        sumFin m (fun i => sumFin m (fun p => sumFin m (fun r => (D.ε i * D.Δ p i r) * (z p j * D.ε j * f a r)))) =
        sumFin m (fun r => z r j * D.ε j * f a r) := by
      intro j
      rw [sumFin_comm]
      have : ∀ p, sumFin m (fun i => sumFin m (fun r => (D.ε i * D.Δ p i r) * (z p j * D.ε j * f a r))) =
          sumFin m (fun r => (if p = r then 1 else 0) * (z p j * D.ε j * f a r)) := by
        intro p
        rw [sumFin_comm]
        refine sumFin_congr fun r => ?_
        rw [sumFin_mul_right, hD.2.1 p r]
      rw [sumFin_congr this, sumFin_comm]
      exact sumFin_congr fun r => sumFin_ite_left' m r (fun p => z p j * D.ε j * f a r)
    rw [sumFin_congr s2, sumFin_comm]
    refine sumFin_congr fun r => ?_
    simp only [pi1]
    rw [← sumFin_mul_left]
    exact sumFin_congr fun j => by ring
  have hR :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)))) =
      sumFin m (fun s => f a s * pi2 D z s) := by
    have s1 : ∀ i j,
        D.ε i * D.ε j * sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)) =
          sumFin m (fun q => sumFin m (fun s => (D.ε i * z i q) * (D.Δ q s j * D.ε j) * f a s)) := by
      intro i j
      rw [← sumFin_mul_left]
      refine sumFin_congr fun q => ?_
      rw [← sumFin_mul_left]
      exact sumFin_congr fun s => by ring
    simp_rw [s1]
    have s2 : ∀ i,
        sumFin m (fun j => sumFin m (fun q => sumFin m (fun s => (D.ε i * z i q) * (D.Δ q s j * D.ε j) * f a s))) =
        sumFin m (fun s => D.ε i * z i s * f a s) := by
      intro i
      rw [sumFin_comm]
      have : ∀ q, sumFin m (fun j => sumFin m (fun s => (D.ε i * z i q) * (D.Δ q s j * D.ε j) * f a s)) =
          sumFin m (fun s => (D.ε i * z i q) * (if q = s then 1 else 0) * f a s) := by
        intro q
        rw [sumFin_comm]
        refine sumFin_congr fun s => ?_
        have h3 : (fun j => (D.ε i * z i q) * (D.Δ q s j * D.ε j) * f a s) =
            (fun j => (D.Δ q s j * D.ε j) * (D.ε i * z i q * f a s)) := by
          funext j; ring
        rw [h3, sumFin_mul_right, hD.2.2 q s]
        ring
      rw [sumFin_congr this, sumFin_comm]
      refine sumFin_congr fun s => ?_
      have h4 : (fun q => (D.ε i * z i q) * (if q = s then 1 else 0) * f a s) =
          (fun q => (if q = s then 1 else 0) * (D.ε i * z i q * f a s)) := by
        funext q; ring
      rw [h4, sumFin_ite_left' m s (fun q => D.ε i * z i q * f a s)]
    rw [sumFin_congr s2, sumFin_comm]
    refine sumFin_congr fun s => ?_
    simp only [pi2]
    rw [← sumFin_mul_left]
    exact sumFin_congr fun i => by ring
  have hdiff : (fun k => f a k * (pi1 D z k - pi2 D z k)) =
      (fun k => f a k * pi1 D z k - f a k * pi2 D z k) := funext fun k => mul_sub _ _ _
  rw [hdiff, sumFin_sub, sub_eq_zero, ← hL, ← hR, hsum]

/-! ## Quotient coalgebra construction and Part 1b -/

lemma quotientCoalg {m p : Nat} (D : FinCoalgData m) (hD : IsCoalg D) (hDc : IsCocomm D)
    (q : Fin p → Fin m → Rat) (σ : Fin m → Fin p → Rat)
    (hqσ : compMat q σ = fun a b => if a = b then 1 else 0)
    (hker : ∀ v : Fin m → Rat, applyLin q v = (fun _ => 0) →
      (sumFin m (fun k => D.ε k * v k) = 0) ∧
      (∀ a b : Fin p, sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
        v k * D.Δ k i j * q a i * q b j))) = 0)) :
    let E : FinCoalgData p :=
      { Δ := fun t a b => sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          σ k t * D.Δ k i j * q a i * q b j)))
        ε := fun t => sumFin m (fun k => D.ε k * σ k t) }
    IsCoalg E ∧ IsCocomm E ∧ IsCoalgHom D E q := by
  intro E
  have hHom : IsCoalgHom D E q := by
    constructor
    · intro k a b
      let v : Fin m → Rat := fun w => (if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)
      have hv : applyLin q v = fun _ => 0 := by
        funext d
        simp only [applyLin, v]
        have : (fun w => q d w * ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k))) =
            (fun w => q d w * (if w = k then 1 else 0) - sumFin p (fun c => (q d w * σ w c) * q c k)) := by
          funext w
          rw [mul_sub, ← sumFin_mul_left]
          congr 1
          exact sumFin_congr fun c => by ring
        rw [this, sumFin_sub, sumFin_ite_right' m k (fun w => q d w), sumFin_comm]
        have hcomp : ∀ c, sumFin m (fun w => q d w * σ w c * q c k) = (if d = c then 1 else 0) * q c k := by
          intro c
          rw [sumFin_mul_right]
          have hc := congrFun (congrFun hqσ d) c
          simp only [compMat] at hc
          rw [hc]
        rw [sumFin_congr hcomp, sumFin_ite_left p d (fun c => q c k), sub_self]
      have hkv := (hker v hv).2 a b
      have hsplit :
          sumFin m (fun w => sumFin m (fun i => sumFin m (fun j =>
            ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)) * D.Δ w i j * q a i * q b j))) =
          sumFin m (fun i => sumFin m (fun j => D.Δ k i j * q a i * q b j)) -
          sumFin p (fun c => E.Δ c a b * q c k) := by
        have h1 : ∀ w,
            sumFin m (fun i => sumFin m (fun j =>
              ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)) * D.Δ w i j * q a i * q b j)) =
            sumFin m (fun i => sumFin m (fun j => (if w = k then 1 else 0) * (D.Δ w i j * q a i * q b j))) -
            sumFin p (fun c => sumFin m (fun i => sumFin m (fun j => (σ w c * D.Δ w i j * q a i * q b j) * q c k))) := by
          intro w
          have ha : ∀ i j,
              ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)) * D.Δ w i j * q a i * q b j =
              (if w = k then 1 else 0) * (D.Δ w i j * q a i * q b j) -
              sumFin p (fun c => (σ w c * D.Δ w i j * q a i * q b j) * q c k) := by
            intro i j
            rw [sub_mul, sub_mul, sub_mul]
            congr 1
            · ring
            · rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
              exact sumFin_congr fun c => by ring
          have hb : ∀ i, sumFin m (fun j =>
              (if w = k then 1 else 0) * (D.Δ w i j * q a i * q b j) -
              sumFin p (fun c => (σ w c * D.Δ w i j * q a i * q b j) * q c k)) =
              sumFin m (fun j => (if w = k then 1 else 0) * (D.Δ w i j * q a i * q b j)) -
              sumFin p (fun c => sumFin m (fun j => (σ w c * D.Δ w i j * q a i * q b j) * q c k)) := by
            intro i
            rw [sumFin_sub, sumFin_comm]
          rw [sumFin_congr fun i => (sumFin_congr (ha i)).trans (hb i), sumFin_sub]
          congr 1
          rw [sumFin_comm]
        rw [sumFin_congr h1, sumFin_sub]
        congr 1
        · have : ∀ w, sumFin m (fun i => sumFin m (fun j => (if w = k then 1 else 0) * (D.Δ w i j * q a i * q b j))) =
              (if w = k then 1 else 0) * sumFin m (fun i => sumFin m (fun j => D.Δ w i j * q a i * q b j)) := by
            intro w
            rw [← sumFin_mul_left]
            exact sumFin_congr fun i => sumFin_mul_left _ _ _
          rw [sumFin_congr this, sumFin_ite_left' m k]
        · rw [sumFin_comm]
          refine sumFin_congr fun c => ?_
          simp only [E]
          rw [← sumFin_mul_right]
          refine sumFin_congr fun w => ?_
          rw [← sumFin_mul_right]
          refine sumFin_congr fun i => ?_
          rw [← sumFin_mul_right]
      rw [hsplit, sub_eq_zero] at hkv
      exact hkv.symm
    · intro k
      let v : Fin m → Rat := fun w => (if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)
      have hv : applyLin q v = fun _ => 0 := by
        funext d
        simp only [applyLin, v]
        have : (fun w => q d w * ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k))) =
            (fun w => q d w * (if w = k then 1 else 0) - sumFin p (fun c => (q d w * σ w c) * q c k)) := by
          funext w
          rw [mul_sub, ← sumFin_mul_left]
          congr 1
          exact sumFin_congr fun c => by ring
        rw [this, sumFin_sub, sumFin_ite_right' m k (fun w => q d w), sumFin_comm]
        have hcomp : ∀ c, sumFin m (fun w => q d w * σ w c * q c k) = (if d = c then 1 else 0) * q c k := by
          intro c
          rw [sumFin_mul_right]
          have hc := congrFun (congrFun hqσ d) c
          simp only [compMat] at hc
          rw [hc]
        rw [sumFin_congr hcomp, sumFin_ite_left p d (fun c => q c k), sub_self]
      have hkv := (hker v hv).1
      have hsplit :
          sumFin m (fun w => D.ε w * ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k))) =
          D.ε k - sumFin p (fun c => E.ε c * q c k) := by
        have : ∀ w, D.ε w * ((if w = k then 1 else 0) - sumFin p (fun c => σ w c * q c k)) =
            D.ε w * (if w = k then 1 else 0) - sumFin p (fun c => (D.ε w * σ w c) * q c k) := by
          intro w
          rw [mul_sub, ← sumFin_mul_left]
          congr 1
          exact sumFin_congr fun c => by ring
        rw [sumFin_congr this, sumFin_sub, sumFin_ite_right' m k (fun w => D.ε w), sumFin_comm]
        congr 1
        refine sumFin_congr fun c => ?_
        simp only [E]
        exact sumFin_mul_right _ _ _
      rw [hsplit, sub_eq_zero] at hkv
      exact hkv.symm
  have hEc : IsCocomm E := by
    intro t a b
    simp only [E]
    refine sumFin_congr fun k => ?_
    rw [sumFin_comm]
    refine sumFin_congr fun j => sumFin_congr fun i => ?_
    rw [hDc k i j]
    ring
  have hE_left : ∀ t b, sumFin p (fun a => E.ε a * E.Δ t a b) = if t = b then 1 else 0 := by
      intro t b
      simp only [E]
      have s1 : ∀ a, E.ε a * sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          σ k t * D.Δ k i j * q a i * q b j))) =
          sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
            σ k t * D.Δ k i j * (E.ε a * q a i) * q b j))) := by
        intro a
        rw [← sumFin_mul_left]
        refine sumFin_congr fun k => ?_
        rw [← sumFin_mul_left]
        refine sumFin_congr fun i => ?_
        rw [← sumFin_mul_left]
        exact sumFin_congr fun j => by ring
      rw [sumFin_congr s1, sumFin_comm]
      have s2 : ∀ k, sumFin p (fun a => sumFin m (fun i => sumFin m (fun j =>
          σ k t * D.Δ k i j * (E.ε a * q a i) * q b j))) =
          sumFin m (fun j => σ k t * (if k = j then 1 else 0) * q b j) := by
        intro k
        rw [sumFin_comm]
        have s3 : ∀ i, sumFin p (fun a => sumFin m (fun j =>
            σ k t * D.Δ k i j * (E.ε a * q a i) * q b j)) =
            sumFin m (fun j => σ k t * (D.ε i * D.Δ k i j) * q b j) := by
          intro i
          rw [sumFin_comm]
          refine sumFin_congr fun j => ?_
          have h4 : (fun a => σ k t * D.Δ k i j * (E.ε a * q a i) * q b j) =
              (fun a => (E.ε a * q a i) * (σ k t * D.Δ k i j * q b j)) := by
            funext a; ring
          rw [h4, sumFin_mul_right, hHom.2 i]
          ring
        rw [sumFin_congr s3, sumFin_comm]
        refine sumFin_congr fun j => ?_
        have h5 : (fun i => σ k t * (D.ε i * D.Δ k i j) * q b j) =
            (fun i => (D.ε i * D.Δ k i j) * (σ k t * q b j)) := by
          funext i; ring
        rw [h5, sumFin_mul_right, hD.2.1 k j]
        ring
      rw [sumFin_congr s2, sumFin_comm]
      have s4 : ∀ j, sumFin m (fun k => σ k t * (if k = j then 1 else 0) * q b j) =
          q b j * σ j t := by
        intro j
        have h6 : (fun k => σ k t * (if k = j then 1 else 0) * q b j) =
            (fun k => (if k = j then 1 else 0) * (q b j * σ k t)) := by
          funext k; ring
        rw [h6, sumFin_ite_left' m j]
      rw [sumFin_congr s4]
      have hb := congrFun (congrFun hqσ b) t
      simp only [compMat] at hb
      rw [hb]
      by_cases htb : t = b
      · subst htb; simp
      · have hbt : b ≠ t := fun h => htb h.symm
        simp [htb, hbt]
  have hE : IsCoalg E := by
    refine ⟨?_, hE_left, ?_⟩
    · intro t a b c
      have hL :
          sumFin p (fun u => E.Δ t u c * E.Δ u a b) =
          sumFin m (fun k => sumFin m (fun i' => sumFin m (fun j' => sumFin m (fun i => sumFin m (fun j =>
            σ k t * D.Δ k i' j' * D.Δ i' i j * q a i * q b j * q c j'))))) := by
        have s1 : ∀ u, E.Δ t u c * E.Δ u a b =
            sumFin m (fun k => sumFin m (fun i' => sumFin m (fun j' =>
              σ k t * D.Δ k i' j' * (E.Δ u a b * q u i') * q c j'))) := by
          intro u
          simp only [E]
          rw [← sumFin_mul_right]
          refine sumFin_congr fun k => ?_
          rw [← sumFin_mul_right]
          refine sumFin_congr fun i' => ?_
          rw [← sumFin_mul_right]
          exact sumFin_congr fun j' => by ring
        rw [sumFin_congr s1, sumFin_comm]
        refine sumFin_congr fun k => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun i' => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun j' => ?_
        have s2 : (fun u => σ k t * D.Δ k i' j' * (E.Δ u a b * q u i') * q c j') =
            (fun u => (E.Δ u a b * q u i') * (σ k t * D.Δ k i' j' * q c j')) := by
          funext u; ring
        rw [s2, sumFin_mul_right, hHom.1 i' a b]
        rw [← sumFin_mul_right]
        refine sumFin_congr fun i => ?_
        rw [← sumFin_mul_right]
        exact sumFin_congr fun j => by ring
      have hR :
          sumFin p (fun u => E.Δ t a u * E.Δ u b c) =
          sumFin m (fun k => sumFin m (fun i => sumFin m (fun i' => sumFin m (fun j => sumFin m (fun j' =>
            σ k t * D.Δ k i i' * D.Δ i' j j' * q a i * q b j * q c j'))))) := by
        have s1 : ∀ u, E.Δ t a u * E.Δ u b c =
            sumFin m (fun k => sumFin m (fun i => sumFin m (fun i' =>
              σ k t * D.Δ k i i' * q a i * (E.Δ u b c * q u i')))) := by
          intro u
          simp only [E]
          rw [← sumFin_mul_right]
          refine sumFin_congr fun k => ?_
          rw [← sumFin_mul_right]
          refine sumFin_congr fun i => ?_
          rw [← sumFin_mul_right]
          exact sumFin_congr fun i' => by ring
        rw [sumFin_congr s1, sumFin_comm]
        refine sumFin_congr fun k => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun i => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun i' => ?_
        have s2 : (fun u => σ k t * D.Δ k i i' * q a i * (E.Δ u b c * q u i')) =
            (fun u => (E.Δ u b c * q u i') * (σ k t * D.Δ k i i' * q a i)) := by
          funext u; ring
        rw [s2, sumFin_mul_right, hHom.1 i' b c]
        rw [← sumFin_mul_right]
        refine sumFin_congr fun j => ?_
        rw [← sumFin_mul_right]
        exact sumFin_congr fun j' => by ring
      rw [hL, hR]
      refine sumFin_congr fun k => ?_
      rw [sumFin_comm m m]
      have hL2 :
          sumFin m (fun j' => sumFin m (fun i' => sumFin m (fun i => sumFin m (fun j =>
            σ k t * D.Δ k i' j' * D.Δ i' i j * q a i * q b j * q c j')))) =
          sumFin m (fun i => sumFin m (fun j => sumFin m (fun j' =>
            σ k t * (sumFin m (fun i' => D.Δ k i' j' * D.Δ i' i j)) * q a i * q b j * q c j'))) := by
        rw [sumFin_comm]
        have s1 : ∀ i', sumFin m (fun j' => sumFin m (fun i => sumFin m (fun j =>
            σ k t * D.Δ k i' j' * D.Δ i' i j * q a i * q b j * q c j'))) =
            sumFin m (fun i => sumFin m (fun j => sumFin m (fun j' =>
            σ k t * D.Δ k i' j' * D.Δ i' i j * q a i * q b j * q c j'))) := by
          intro i'
          rw [sumFin_comm]
          exact sumFin_congr fun i => sumFin_comm _ _ _
        simp_rw [s1]
        rw [sumFin_comm m m]
        refine sumFin_congr fun i => ?_
        rw [sumFin_comm m m]
        refine sumFin_congr fun j => ?_
        rw [sumFin_comm m m]
        refine sumFin_congr fun j' => ?_
        have s2 : (fun i' => σ k t * D.Δ k i' j' * D.Δ i' i j * q a i * q b j * q c j') =
            (fun i' => (D.Δ k i' j' * D.Δ i' i j) * (σ k t * q a i * q b j * q c j')) := by
          funext i'; ring
        rw [s2, sumFin_mul_right]
        ring
      have hR2 :
          sumFin m (fun i => sumFin m (fun i' => sumFin m (fun j => sumFin m (fun j' =>
            σ k t * D.Δ k i i' * D.Δ i' j j' * q a i * q b j * q c j')))) =
          sumFin m (fun i => sumFin m (fun j => sumFin m (fun j' =>
            σ k t * (sumFin m (fun i' => D.Δ k i i' * D.Δ i' j j')) * q a i * q b j * q c j'))) := by
        refine sumFin_congr fun i => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun j => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun j' => ?_
        have s2 : (fun i' => σ k t * D.Δ k i i' * D.Δ i' j j' * q a i * q b j * q c j') =
            (fun i' => (D.Δ k i i' * D.Δ i' j j') * (σ k t * q a i * q b j * q c j')) := by
          funext i'; ring
        rw [s2, sumFin_mul_right]
        ring
      rw [hL2, hR2]
      refine sumFin_congr fun i => sumFin_congr fun j => sumFin_congr fun j' => ?_
      rw [hD.1 k i j j']
    · intro t a
      calc sumFin p (fun b => E.Δ t a b * E.ε b)
          = sumFin p (fun b => E.ε b * E.Δ t b a) := by
            refine sumFin_congr fun b => ?_
            rw [hEc t a b, mul_comm]
        _ = if t = a then 1 else 0 := hE_left t a
  exact ⟨hE, hEc, hHom⟩

lemma exists_surj_matrix_of_surj {m : Nat} {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Module.Finite ℚ M] (L : (Fin m → ℚ) →ₗ[ℚ] M) (hL : Function.Surjective L) :
    ∃ (p : Nat) (q : Fin p → Fin m → ℚ) (σ : Fin m → Fin p → ℚ),
      compMat q σ = (fun a b => if a = b then 1 else 0) ∧
      (∀ v : Fin m → ℚ, applyLin q v = (fun _ => 0) ↔ L v = 0) ∧
      ∃ (e : M ≃ₗ[ℚ] (Fin p → ℚ)), ∀ v : Fin m → ℚ, applyLin q v = e (L v) := by
  let p := Module.finrank ℚ M
  let b := Module.finBasis ℚ M
  let e : M ≃ₗ[ℚ] (Fin p → ℚ) := b.equivFun
  let π : (Fin m → ℚ) →ₗ[ℚ] (Fin p → ℚ) := e.toLinearMap.comp L
  let q : Fin p → Fin m → ℚ := fun a k => π (fun i => if i = k then 1 else 0) a
  have hπ_apply : ∀ v : Fin m → ℚ, applyLin q v = π v := by
    intro v
    have hv : v = ∑ k : Fin m, v k • (fun i => if i = k then (1 : ℚ) else 0) := by
      funext i
      simp [Finset.sum_apply]
    conv_rhs => rw [hv, map_sum]
    funext a
    simp only [applyLin, sumFin_eq_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, map_smul, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hπ_surj : Function.Surjective π := e.surjective.comp hL
  have hsurj_q : IsSurj q := by
    intro w
    obtain ⟨v, hv⟩ := hπ_surj w
    exact ⟨v, (hπ_apply v).trans hv⟩
  obtain ⟨σ, hqσ⟩ := (isSurj_iff_rightInv q).1 hsurj_q
  refine ⟨p, q, σ, hqσ, ?_, e, fun v => hπ_apply v⟩
  intro v
  rw [hπ_apply v]
  change e (L v) = 0 ↔ L v = 0
  exact e.map_eq_zero_iff

def zSlice {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) (i2 j2 : Fin m) :
    Fin m → Fin m → Rat :=
  fun i1 j1 => sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p i1 i2 * D.Δ r j1 j2))

lemma zSlice_inCotensor {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hDc : IsCocomm D)
    (z : Fin m → Fin m → Rat) (hz : InCotensor D f z) (i2 j2 : Fin m) :
    InCotensor D f (zSlice D z i2 j2) := by
  intro i a j
  simp only [zSlice]
  have hL :
      sumFin m (fun p1 => sumFin m (fun s1 =>
        sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p p1 i2 * D.Δ r j j2)) * D.Δ p1 i s1 * f a s1)) =
      sumFin m (fun s1 => sumFin m (fun p1 => sumFin m (fun r =>
        (sumFin m (fun p => z p r * D.Δ p p1 s1 * f a s1)) * D.Δ p1 i i2 * D.Δ r j j2))) := by
    have step1 : ∀ p1 s1,
        sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p p1 i2 * D.Δ r j j2)) * D.Δ p1 i s1 * f a s1 =
          sumFin m (fun p => sumFin m (fun r => z p r * (D.Δ p p1 i2 * D.Δ p1 i s1) * D.Δ r j j2 * f a s1)) := by
      intro p1 s1
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      refine sumFin_congr fun p => ?_
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      exact sumFin_congr fun r => by ring
    simp_rw [step1]
    rw [sumFin_comm]
    refine sumFin_congr fun s1 => ?_
    rw [sumFin_comm]
    have step2 : ∀ p, sumFin m (fun p1 => sumFin m (fun r =>
        z p r * (D.Δ p p1 i2 * D.Δ p1 i s1) * D.Δ r j j2 * f a s1)) =
        sumFin m (fun r => (sumFin m (fun p1 => D.Δ p p1 i2 * D.Δ p1 i s1)) * z p r * D.Δ r j j2 * f a s1) := by
      intro p
      rw [sumFin_comm]
      refine sumFin_congr fun r => ?_
      have : (fun p1 => z p r * (D.Δ p p1 i2 * D.Δ p1 i s1) * D.Δ r j j2 * f a s1) =
          (fun p1 => (D.Δ p p1 i2 * D.Δ p1 i s1) * (z p r * D.Δ r j j2 * f a s1)) := by
        funext p1; ring
      rw [this, sumFin_mul_right]
      ring
    rw [sumFin_congr step2]
    have coassoc_swap : ∀ p, sumFin m (fun p1 => D.Δ p p1 i2 * D.Δ p1 i s1) =
        sumFin m (fun p1 => D.Δ p p1 s1 * D.Δ p1 i i2) := by
      intro p
      rw [hD.1 p i s1 i2]
      have : (fun p2 => D.Δ p i p2 * D.Δ p2 s1 i2) = (fun p2 => D.Δ p i p2 * D.Δ p2 i2 s1) := by
        funext p2; rw [hDc p2 s1 i2]
      rw [this, ← hD.1 p i i2 s1]
    simp_rw [coassoc_swap]
    have step3 : ∀ p, sumFin m (fun r =>
        sumFin m (fun p1 => D.Δ p p1 s1 * D.Δ p1 i i2) * z p r * D.Δ r j j2 * f a s1) =
        sumFin m (fun p1 => sumFin m (fun r => z p r * D.Δ p p1 s1 * f a s1 * D.Δ p1 i i2 * D.Δ r j j2)) := by
      intro p
      rw [sumFin_comm]
      refine sumFin_congr fun r => ?_
      rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      exact sumFin_congr fun p1 => by ring
    have step4 : sumFin m (fun p => sumFin m (fun p1 => sumFin m (fun r =>
        z p r * D.Δ p p1 s1 * f a s1 * D.Δ p1 i i2 * D.Δ r j j2))) =
        sumFin m (fun p1 => sumFin m (fun r =>
        sumFin m (fun p => z p r * D.Δ p p1 s1 * f a s1) * D.Δ p1 i i2 * D.Δ r j j2)) := by
      rw [sumFin_comm]
      refine sumFin_congr fun p1 => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun r => ?_
      have : (fun p => z p r * D.Δ p p1 s1 * f a s1 * D.Δ p1 i i2 * D.Δ r j j2) =
          (fun p => (z p r * D.Δ p p1 s1 * f a s1) * (D.Δ p1 i i2 * D.Δ r j j2)) := by
        funext p; ring
      rw [this, sumFin_mul_right]
      ring
    rw [sumFin_congr step3, step4]
  have hL2 :
      sumFin m (fun s1 => sumFin m (fun p1 => sumFin m (fun r =>
        sumFin m (fun p => z p r * D.Δ p p1 s1 * f a s1) * D.Δ p1 i i2 * D.Δ r j j2))) =
      sumFin m (fun p1 => sumFin m (fun r =>
        (sumFin m (fun p => sumFin m (fun s1 => z p r * D.Δ p p1 s1 * f a s1))) * D.Δ p1 i i2 * D.Δ r j j2)) := by
    rw [sumFin_comm]
    refine sumFin_congr fun p1 => ?_
    rw [sumFin_comm]
    refine sumFin_congr fun r => ?_
    have : (fun s1 => sumFin m (fun p => z p r * D.Δ p p1 s1 * f a s1) * D.Δ p1 i i2 * D.Δ r j j2) =
        (fun s1 => (sumFin m (fun p => z p r * D.Δ p p1 s1 * f a s1)) * (D.Δ p1 i i2 * D.Δ r j j2)) := by
      funext s1; ring
    rw [this, sumFin_mul_right, sumFin_comm]
    ring
  rw [hL, hL2]
  have hmid : ∀ p1 r,
      sumFin m (fun p => sumFin m (fun s1 => z p r * D.Δ p p1 s1 * f a s1)) =
      sumFin m (fun q1 => sumFin m (fun s2 => z p1 q1 * D.Δ q1 s2 r * f a s2)) := by
    intro p1 r
    exact hz p1 a r
  simp_rw [hmid]
  have hR :
      sumFin m (fun p1 => sumFin m (fun r =>
        sumFin m (fun q1 => sumFin m (fun s2 => z p1 q1 * D.Δ q1 s2 r * f a s2)) * D.Δ p1 i i2 * D.Δ r j j2)) =
      sumFin m (fun q2 => sumFin m (fun s2 =>
        sumFin m (fun p1 => sumFin m (fun q1 => z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2)) * D.Δ q2 s2 j * f a s2)) := by
    have s1 : ∀ p1 r,
        sumFin m (fun q1 => sumFin m (fun s2 => z p1 q1 * D.Δ q1 s2 r * f a s2)) * D.Δ p1 i i2 * D.Δ r j j2 =
          sumFin m (fun q1 => sumFin m (fun s2 => z p1 q1 * D.Δ p1 i i2 * (D.Δ q1 s2 r * D.Δ r j j2) * f a s2)) := by
      intro p1 r
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      refine sumFin_congr fun q1 => ?_
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      exact sumFin_congr fun s2 => by ring
    simp_rw [s1]
    have s2 : ∀ p1, sumFin m (fun r => sumFin m (fun q1 => sumFin m (fun s2 =>
        z p1 q1 * D.Δ p1 i i2 * (D.Δ q1 s2 r * D.Δ r j j2) * f a s2))) =
        sumFin m (fun q1 => sumFin m (fun s2 =>
        z p1 q1 * D.Δ p1 i i2 * (sumFin m (fun r => D.Δ q1 s2 r * D.Δ r j j2)) * f a s2)) := by
      intro p1
      rw [sumFin_comm]
      refine sumFin_congr fun q1 => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun s2 => ?_
      have : (fun r => z p1 q1 * D.Δ p1 i i2 * (D.Δ q1 s2 r * D.Δ r j j2) * f a s2) =
          (fun r => (D.Δ q1 s2 r * D.Δ r j j2) * (z p1 q1 * D.Δ p1 i i2 * f a s2)) := by
        funext r; ring
      rw [this, sumFin_mul_right]
      ring
    rw [sumFin_congr s2]
    have coassoc_r : ∀ q1 s2, sumFin m (fun r => D.Δ q1 s2 r * D.Δ r j j2) =
        sumFin m (fun q2 => D.Δ q1 q2 j2 * D.Δ q2 s2 j) := fun q1 s2 => (hD.1 q1 s2 j j2).symm
    have s3 : ∀ p1, sumFin m (fun q1 => sumFin m (fun s2 =>
        z p1 q1 * D.Δ p1 i i2 * (sumFin m (fun r => D.Δ q1 s2 r * D.Δ r j j2)) * f a s2)) =
        sumFin m (fun q2 => sumFin m (fun s2 => sumFin m (fun q1 =>
        z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2 * D.Δ q2 s2 j * f a s2))) := by
      intro p1
      have : ∀ q1 s2,
          z p1 q1 * D.Δ p1 i i2 * (sumFin m (fun r => D.Δ q1 s2 r * D.Δ r j j2)) * f a s2 =
            sumFin m (fun q2 => z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2 * D.Δ q2 s2 j * f a s2) := by
        intro q1 s2
        rw [coassoc_r q1 s2, ← sumFin_mul_left, ← sumFin_mul_right]
        exact sumFin_congr fun q2 => by ring
      simp_rw [this]
      have sq : ∀ q1, sumFin m (fun s2 => sumFin m (fun q2 =>
          z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2 * D.Δ q2 s2 j * f a s2)) =
          sumFin m (fun q2 => sumFin m (fun s2 =>
          z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2 * D.Δ q2 s2 j * f a s2)) :=
        fun q1 => sumFin_comm _ _ _
      rw [sumFin_congr sq, sumFin_comm]
      exact sumFin_congr fun q2 => sumFin_comm _ _ _
    simp_rw [s3]
    rw [sumFin_comm]
    refine sumFin_congr fun q2 => ?_
    rw [sumFin_comm]
    refine sumFin_congr fun s2 => ?_
    have : ∀ p1, sumFin m (fun q1 => z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2 * D.Δ q2 s2 j * f a s2) =
        sumFin m (fun q1 => z p1 q1 * D.Δ p1 i i2 * D.Δ q1 q2 j2) * D.Δ q2 s2 j * f a s2 := by
      intro p1
      rw [sumFin_mul_right, sumFin_mul_right]
    rw [sumFin_congr this, sumFin_mul_right, sumFin_mul_right]
  exact hR

lemma zSlice_pi1 {m : Nat} (D : FinCoalgData m) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (i2 j2 i1 : Fin m) :
    pi1 D (zSlice D z i2 j2) i1 = sumFin m (fun p => z p j2 * D.Δ p i1 i2) := by
  simp only [pi1, zSlice]
  have s1 : ∀ j1, sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p i1 i2 * D.Δ r j1 j2)) * D.ε j1 =
      sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p i1 i2 * D.Δ r j1 j2 * D.ε j1)) := by
    intro j1
    rw [← sumFin_mul_right]
    refine sumFin_congr fun p => ?_
    rw [← sumFin_mul_right]
  rw [sumFin_congr s1, sumFin_comm]
  refine sumFin_congr fun p => ?_
  rw [sumFin_comm]
  have : ∀ r, sumFin m (fun j1 => z p r * D.Δ p i1 i2 * D.Δ r j1 j2 * D.ε j1) =
      (if r = j2 then 1 else 0) * (z p r * D.Δ p i1 i2) := by
    intro r
    have h1 : (fun j1 => z p r * D.Δ p i1 i2 * D.Δ r j1 j2 * D.ε j1) =
        (fun j1 => (D.ε j1 * D.Δ r j1 j2) * (z p r * D.Δ p i1 i2)) := by
      funext j1; ring
    rw [h1, sumFin_mul_right, hD.2.1 r j2]
  rw [sumFin_congr this, sumFin_ite_left' m j2 (fun r => z p r * D.Δ p i1 i2)]

lemma zSlice_pi2 {m : Nat} (D : FinCoalgData m) (hD : IsCoalg D)
    (z : Fin m → Fin m → Rat) (i2 j2 j1 : Fin m) :
    pi2 D (zSlice D z i2 j2) j1 = sumFin m (fun r => z i2 r * D.Δ r j1 j2) := by
  simp only [pi2, zSlice]
  have s1 : ∀ i1, D.ε i1 * sumFin m (fun p => sumFin m (fun r => z p r * D.Δ p i1 i2 * D.Δ r j1 j2)) =
      sumFin m (fun p => sumFin m (fun r => (D.ε i1 * D.Δ p i1 i2) * (z p r * D.Δ r j1 j2))) := by
    intro i1
    rw [← sumFin_mul_left]
    refine sumFin_congr fun p => ?_
    rw [← sumFin_mul_left]
    exact sumFin_congr fun r => by ring
  rw [sumFin_congr s1, sumFin_comm]
  have s2 : ∀ p, sumFin m (fun i1 => sumFin m (fun r => (D.ε i1 * D.Δ p i1 i2) * (z p r * D.Δ r j1 j2))) =
      sumFin m (fun r => (if p = i2 then 1 else 0) * (z p r * D.Δ r j1 j2)) := by
    intro p
    rw [sumFin_comm]
    refine sumFin_congr fun r => ?_
    rw [sumFin_mul_right, hD.2.1 p i2]
  rw [sumFin_congr s2, sumFin_comm]
  exact sumFin_congr fun r => sumFin_ite_left' m i2 (fun p => z p r * D.Δ r j1 j2)

lemma cotensorDiff_submodule {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat) :
    ∃ I : Submodule ℚ (Fin m → ℚ), ∀ v : Fin m → ℚ, v ∈ I ↔ InCotensorDiff D f v := by
  refine ⟨{
    carrier := { v | InCotensorDiff D f v }
    zero_mem' := by
      refine ⟨fun _ _ => 0, ?_, ?_⟩
      · intro i a j; simp [sumFin_zero]
      · funext i; simp [piDiff, pi1, pi2, sumFin_zero]
    add_mem' := by
      rintro u v ⟨zu, hzu, rfl⟩ ⟨zv, hzv, rfl⟩
      refine ⟨fun i j => zu i j + zv i j, ?_, ?_⟩
      · intro i a j
        have hL : (fun p => sumFin m (fun r => (zu p j + zv p j) * D.Δ p i r * f a r)) =
            (fun p => sumFin m (fun r => zu p j * D.Δ p i r * f a r) +
                      sumFin m (fun r => zv p j * D.Δ p i r * f a r)) := by
          funext p
          rw [← sumFin_add]
          exact sumFin_congr fun r => by ring
        have hR : (fun q => sumFin m (fun s => (zu i q + zv i q) * D.Δ q s j * f a s)) =
            (fun q => sumFin m (fun s => zu i q * D.Δ q s j * f a s) +
                      sumFin m (fun s => zv i q * D.Δ q s j * f a s)) := by
          funext q
          rw [← sumFin_add]
          exact sumFin_congr fun s => by ring
        rw [hL, sumFin_add, hR, sumFin_add, hzu i a j, hzv i a j]
      · funext i
        simp only [piDiff, pi1, pi2, Pi.add_apply]
        have s1 : (fun j => (zu i j + zv i j) * D.ε j) =
            (fun j => zu i j * D.ε j + zv i j * D.ε j) := funext fun j => by ring
        have s2 : (fun j => D.ε j * (zu j i + zv j i)) =
            (fun j => D.ε j * zu j i + D.ε j * zv j i) := funext fun j => by ring
        rw [s1, sumFin_add, s2, sumFin_add]
        ring
    smul_mem' := by
      rintro c v ⟨zv, hzv, rfl⟩
      refine ⟨fun i j => c * zv i j, ?_, ?_⟩
      · intro i a j
        have hL : (fun p => sumFin m (fun r => (c * zv p j) * D.Δ p i r * f a r)) =
            (fun p => c * sumFin m (fun r => zv p j * D.Δ p i r * f a r)) := by
          funext p
          rw [← sumFin_mul_left]
          exact sumFin_congr fun r => by ring
        have hR : (fun q => sumFin m (fun s => (c * zv i q) * D.Δ q s j * f a s)) =
            (fun q => c * sumFin m (fun s => zv i q * D.Δ q s j * f a s)) := by
          funext q
          rw [← sumFin_mul_left]
          exact sumFin_congr fun s => by ring
        rw [hL, sumFin_mul_left, hR, sumFin_mul_left, hzv i a j]
      · funext i
        simp only [piDiff, pi1, pi2, Pi.smul_apply, smul_eq_mul]
        have s1 : (fun j => (c * zv i j) * D.ε j) = (fun j => c * (zv i j * D.ε j)) :=
          funext fun j => by ring
        have s2 : (fun j => D.ε j * (c * zv j i)) = (fun j => c * (D.ε j * zv j i)) :=
          funext fun j => by ring
        rw [s1, sumFin_mul_left, s2, sumFin_mul_left]
        ring
  }, fun _ => Iff.rfl⟩

lemma part1b_forward {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hC : IsCoalg C) (hDc : IsCocomm D) (hCc : IsCocomm C)
    (hf : IsCoalgHom D C f) (hreg : IsRegEpi D C f) :
    IsSurj f ∧ ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v := by
  constructor
  · let F : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := applyLin f
        map_add' := fun u v => by
          funext a
          simp only [applyLin, Pi.add_apply]
          have : (fun k => f a k * (u k + v k)) = (fun k => f a k * u k + f a k * v k) :=
            funext fun k => mul_add _ _ _
          rw [this, sumFin_add]
        map_smul' := fun c v => by
          funext a
          simp only [applyLin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : (fun k => f a k * (c * v k)) = (fun k => c * (f a k * v k)) :=
            funext fun k => by ring
          rw [this, sumFin_mul_left] }
    let S := LinearMap.range F
    obtain ⟨p, q, σ, hqσ, hkerq, e, heq⟩ :=
      exists_surj_matrix_of_surj F.rangeRestrict F.surjective_rangeRestrict
    let ι : Fin n → Fin p → ℚ := fun c a => (S.subtype (e.symm (fun b => if b = a then 1 else 0))) c
    have hι_apply : ∀ w : Fin p → ℚ, applyLin ι w = S.subtype (e.symm w) := by
      intro w
      have hw : w = ∑ a : Fin p, w a • (fun b => if b = a then (1 : ℚ) else 0) := by
        funext b
        simp [Finset.sum_apply]
      conv_rhs => rw [hw, map_sum, map_sum]
      funext c
      simp only [applyLin, sumFin_eq_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ι,
        Submodule.coe_sum, SetLike.val_smul, map_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hι_inj : ∀ w : Fin p → ℚ, applyLin ι w = (fun _ => 0) → w = (fun _ => 0) := by
      intro w hw
      rw [hι_apply w] at hw
      have hw' : e.symm w = 0 := Subtype.ext hw
      exact (map_eq_zero_iff e.symm e.symm.injective).1 hw'
    have hιq : compMat ι q = f := by
      funext c k
      have hk := congrFun (hι_apply (applyLin q (fun i => if i = k then 1 else 0))) c
      rw [← applyLin_compMat] at hk
      have h1 : applyLin (compMat ι q) (fun i => if i = k then 1 else 0) c = compMat ι q c k :=
        sumFin_ite_right' m k (fun i => compMat ι q c i)
      rw [h1] at hk
      rw [hk, heq]
      have he1 : e.symm (e (F.rangeRestrict (fun i => if i = k then 1 else 0))) =
          F.rangeRestrict (fun i => if i = k then 1 else 0) := e.symm_apply_apply _
      rw [he1]
      change (F (fun i => if i = k then 1 else 0)) c = f c k
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, applyLin]
      exact sumFin_ite_right' m k (fun i => f c i)
    have hker_D : ∀ v : Fin m → Rat, applyLin q v = (fun _ => 0) →
        (sumFin m (fun k => D.ε k * v k) = 0) ∧
        (∀ a b : Fin p, sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          v k * D.Δ k i j * q a i * q b j))) = 0) := by
      intro v hv
      have hfv : applyLin f v = (fun _ => 0) := by
        rw [← hιq, applyLin_compMat, hv]
        funext c
        simp [applyLin, sumFin_zero]
      constructor
      · have s1 : ∀ k, D.ε k * v k = sumFin n (fun c => C.ε c * f c k) * v k := by
          intro k; rw [hf.2 k]
        rw [sumFin_congr s1]
        have s2 : sumFin m (fun k => sumFin n (fun c => C.ε c * f c k) * v k) =
            sumFin n (fun c => C.ε c * applyLin f v c) := by
          have : ∀ k, sumFin n (fun c => C.ε c * f c k) * v k =
              sumFin n (fun c => C.ε c * (f c k * v k)) := by
            intro k
            rw [← sumFin_mul_right]
            exact sumFin_congr fun c => by ring
          rw [sumFin_congr this, sumFin_comm]
          refine sumFin_congr fun c => ?_
          rw [sumFin_mul_left]
          rfl
        rw [s2, hfv]
        simp [sumFin_zero]
      · let M : Fin p → Fin p → ℚ := fun a b =>
          sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => v k * D.Δ k i j * q a i * q b j)))
        have hMM : ∀ c d : Fin n,
            sumFin p (fun a => ι c a * sumFin p (fun b => ι d b * M a b)) = 0 := by
          intro c d
          have s1 : sumFin p (fun a => ι c a * sumFin p (fun b => ι d b * M a b)) =
              sumFin m (fun k => v k * sumFin m (fun i => sumFin m (fun j =>
                D.Δ k i j * (sumFin p (fun a => ι c a * q a i)) * (sumFin p (fun b => ι d b * q b j))))) := by
            have lhs1 : ∀ a, ι c a * sumFin p (fun b => ι d b * M a b) =
                sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
                  v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j)))) := by
              intro a
              simp only [M]
              rw [← sumFin_mul_left]
              have hb : ∀ b, ι c a * (ι d b * sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
                  v k * D.Δ k i j * q a i * q b j)))) =
                  sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
                  v k * D.Δ k i j * (ι c a * q a i) * (ι d b * q b j)))) := by
                intro b
                rw [← mul_assoc, ← sumFin_mul_left]
                refine sumFin_congr fun k => ?_
                rw [← sumFin_mul_left]
                refine sumFin_congr fun i => ?_
                rw [← sumFin_mul_left]
                exact sumFin_congr fun j => by ring
              rw [sumFin_congr hb, sumFin_comm]
              refine sumFin_congr fun k => ?_
              rw [sumFin_comm]
              refine sumFin_congr fun i => ?_
              rw [sumFin_comm]
              refine sumFin_congr fun j => ?_
              rw [sumFin_mul_left]
            rw [sumFin_congr lhs1, sumFin_comm]
            refine sumFin_congr fun k => ?_
            rw [sumFin_comm]
            have hpull : ∀ i, sumFin m (fun j => sumFin p (fun a =>
                v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j))) =
                v k * sumFin m (fun j => D.Δ k i j * sumFin p (fun a => ι c a * q a i) * sumFin p (fun b => ι d b * q b j)) := by
              intro i
              have hj : ∀ j, sumFin p (fun a => v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j)) =
                  v k * (D.Δ k i j * sumFin p (fun a => ι c a * q a i) * sumFin p (fun b => ι d b * q b j)) := by
                intro j
                have h5 : (fun a => v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j)) =
                    (fun a => (ι c a * q a i) * (v k * D.Δ k i j * sumFin p (fun b => ι d b * q b j))) := by
                  funext a; ring
                rw [h5, sumFin_mul_right]
                ring
              rw [sumFin_congr hj, sumFin_mul_left]
            have hcomm : ∀ i, sumFin p (fun a => sumFin m (fun j =>
                v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j))) =
                sumFin m (fun j => sumFin p (fun a =>
                v k * D.Δ k i j * (ι c a * q a i) * sumFin p (fun b => ι d b * q b j))) :=
              fun i => sumFin_comm _ _ _
            rw [sumFin_congr hcomm, sumFin_congr hpull, sumFin_mul_left]
          rw [s1]
          have hιqc : ∀ (r : Fin n) (i : Fin m), sumFin p (fun a => ι r a * q a i) = f r i :=
            fun r i => congrFun (congrFun hιq r) i
          simp_rw [hιqc]
          have s2 : ∀ k, v k * sumFin m (fun i => sumFin m (fun j => D.Δ k i j * f c i * f d j)) =
              sumFin n (fun e => C.Δ e c d * (f e k * v k)) := by
            intro k
            rw [← hf.1 k c d, ← sumFin_mul_left]
            exact sumFin_congr fun e => by ring
          rw [sumFin_congr s2, sumFin_comm]
          have s3 : ∀ e, sumFin m (fun k => C.Δ e c d * (f e k * v k)) =
              C.Δ e c d * applyLin f v e := fun e => sumFin_mul_left _ _ _
          rw [sumFin_congr s3, hfv]
          simp [sumFin_zero]
        intro a b
        have hz2 : applyLin ι (fun b' => M a b') = fun _ => 0 := by
          funext d'
          have hd' : ∀ a', sumFin p (fun b' => ι d' b' * M a' b') = 0 := by
            intro a'
            have hz' : applyLin ι (fun x => sumFin p (fun b' => ι d' b' * M x b')) = fun _ => 0 := by
              funext c'
              exact hMM c' d'
            exact congrFun (hι_inj _ hz') a'
          exact hd' a
        exact congrFun (hι_inj _ hz2) b
    obtain ⟨hE, hEc, hqHom⟩ := quotientCoalg D hD hDc q σ hqσ hker_D
    let E : FinCoalgData p :=
      { Δ := fun t a b => sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          σ k t * D.Δ k i j * q a i * q b j)))
        ε := fun t => sumFin m (fun k => D.ε k * σ k t) }
    have hq_coeq : ∀ z : Fin m → Fin m → Rat, InCotensor D f z →
        applyLin q (pi1 D z) = applyLin q (pi2 D z) := by
      intro z hz
      have hkerf : applyLin f (piDiff D z) = fun _ => 0 :=
        part1a_inKer D f hD (piDiff D z) ⟨z, hz, rfl⟩
      have hL0 : F.rangeRestrict (piDiff D z) = 0 := Subtype.ext hkerf
      have hq0 : applyLin q (piDiff D z) = fun _ => 0 := (hkerq _).2 hL0
      funext a
      have ha := congrFun hq0 a
      simp only [applyLin, piDiff] at ha
      have : (fun k => q a k * (pi1 D z k - pi2 D z k)) =
          (fun k => q a k * pi1 D z k - q a k * pi2 D z k) := funext fun k => mul_sub _ _ _
      rw [this, sumFin_sub, sub_eq_zero] at ha
      exact ha
    obtain ⟨s, hsHom, hsf, _⟩ := hreg.2 p E hE hEc q hqHom hq_coeq
    have hι_eq : ∀ c t, ι c t = sumFin m (fun k => f c k * σ k t) := by
      intro c t
      have h2 := congrFun (congrFun (compMat_assoc ι q σ) c) t
      rw [hιq, hqσ, compMat_id_right] at h2
      exact h2.symm
    have hιHom : IsCoalgHom E C ι := by
      constructor
      · intro t a b
        have hL : sumFin n (fun c => C.Δ c a b * ι c t) =
            sumFin m (fun k => σ k t * sumFin m (fun i => sumFin m (fun j =>
              D.Δ k i j * f a i * f b j))) := by
          simp_rw [hι_eq]
          have s1 : ∀ c, C.Δ c a b * sumFin m (fun k => f c k * σ k t) =
              sumFin m (fun k => σ k t * (C.Δ c a b * f c k)) := by
            intro c
            rw [← sumFin_mul_left]
            exact sumFin_congr fun k => by ring
          rw [sumFin_congr s1, sumFin_comm]
          refine sumFin_congr fun k => ?_
          rw [sumFin_mul_left, hf.1 k a b]
        have hR : sumFin p (fun u => sumFin p (fun v => E.Δ t u v * ι a u * ι b v)) =
            sumFin m (fun k => σ k t * sumFin m (fun i => sumFin m (fun j =>
              D.Δ k i j * f a i * f b j))) := by
          have s1 : ∀ u v, E.Δ t u v * ι a u * ι b v =
              sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
                σ k t * D.Δ k i j * (ι a u * q u i) * (ι b v * q v j)))) := by
            intro u v
            simp only [E]
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun k => ?_
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun i => ?_
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            exact sumFin_congr fun j => by ring
          simp_rw [s1]
          have sk : ∀ u, sumFin p (fun v => sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
              σ k t * D.Δ k i j * (ι a u * q u i) * (ι b v * q v j))))) =
              sumFin m (fun k => sumFin p (fun v => sumFin m (fun i => sumFin m (fun j =>
              σ k t * D.Δ k i j * (ι a u * q u i) * (ι b v * q v j))))) :=
            fun u => sumFin_comm _ _ _
          rw [sumFin_congr sk, sumFin_comm]
          refine sumFin_congr fun k => ?_
          have t1 : ∀ u, sumFin p (fun v => sumFin m (fun i => sumFin m (fun j =>
              σ k t * D.Δ k i j * (ι a u * q u i) * (ι b v * q v j)))) =
              sumFin m (fun i => sumFin m (fun j =>
              σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j))) := by
            intro u
            rw [sumFin_comm]
            refine sumFin_congr fun i => ?_
            rw [sumFin_comm]
            refine sumFin_congr fun j => ?_
            rw [sumFin_mul_left]
          rw [sumFin_congr t1, sumFin_comm]
          have hu : ∀ i, sumFin p (fun u => sumFin m (fun j =>
              σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j))) =
              sumFin m (fun j => sumFin p (fun u =>
              σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j))) :=
            fun i => sumFin_comm _ _ _
          rw [sumFin_congr hu]
          have t2 : ∀ i j, sumFin p (fun u => σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j)) =
              σ k t * (D.Δ k i j * sumFin p (fun u => ι a u * q u i) * sumFin p (fun v => ι b v * q v j)) := by
            intro i j
            have h7 : (fun u => σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j)) =
                (fun u => (ι a u * q u i) * (σ k t * D.Δ k i j * sumFin p (fun v => ι b v * q v j))) := by
              funext u; ring
            rw [h7, sumFin_mul_right]
            ring
          have hpull : ∀ i, sumFin m (fun j => sumFin p (fun u =>
              σ k t * D.Δ k i j * (ι a u * q u i) * sumFin p (fun v => ι b v * q v j))) =
              σ k t * sumFin m (fun j => D.Δ k i j * sumFin p (fun u => ι a u * q u i) * sumFin p (fun v => ι b v * q v j)) := by
            intro i
            rw [sumFin_congr (t2 i), sumFin_mul_left]
          rw [sumFin_congr hpull, sumFin_mul_left]
          congr 1
          refine sumFin_congr fun i => sumFin_congr fun j => ?_
          have ha := congrFun (congrFun hιq a) i
          have hb := congrFun (congrFun hιq b) j
          simp only [compMat] at ha hb
          rw [ha, hb]
        rw [hL, hR]
      · intro t
        simp_rw [hι_eq]
        have s1 : ∀ c, C.ε c * sumFin m (fun k => f c k * σ k t) =
            sumFin m (fun k => (C.ε c * f c k) * σ k t) := by
          intro c
          rw [← sumFin_mul_left]
          exact sumFin_congr fun k => by ring
        rw [sumFin_congr s1, sumFin_comm]
        refine sumFin_congr fun k => ?_
        rw [sumFin_mul_right, hf.2 k]
    have hιs_hom : IsCoalgHom C C (compMat ι s) := isCoalgHom_comp hsHom hιHom
    have hιs_comp : compMat (compMat ι s) f = f := by
      rw [compMat_assoc, hsf, hιq]
    have hid_comp : compMat (fun a b : Fin n => if a = b then (1 : Rat) else 0) f = f :=
      compMat_id_left f
    obtain ⟨_, _, _, huniq⟩ := hreg.2 n C hC hCc f hf hreg.1
    have h1 := huniq (compMat ι s) hιs_hom hιs_comp
    have h2 := huniq (fun a b : Fin n => if a = b then (1 : Rat) else 0) (isCoalgHom_id C) hid_comp
    have hιs_id : compMat ι s = fun a b : Fin n => if a = b then (1 : Rat) else 0 := h1.trans h2.symm
    have hsurj_ι : IsSurj ι := (isSurj_iff_rightInv ι).2 ⟨s, hιs_id⟩
    have hsurj_q : IsSurj q := (isSurj_iff_rightInv q).2 ⟨σ, hqσ⟩
    intro w
    obtain ⟨u, hu⟩ := hsurj_ι w
    obtain ⟨v, hv⟩ := hsurj_q u
    refine ⟨v, ?_⟩
    rw [← hιq, applyLin_compMat, hv, hu]
  · obtain ⟨I, hI⟩ := cotensorDiff_submodule D f
    obtain ⟨p, q, σ, hqσ, hkerq, _, _⟩ :=
      exists_surj_matrix_of_surj I.mkQ I.mkQ_surjective
    have hker_I : ∀ v : Fin m → Rat, applyLin q v = (fun _ => 0) →
        (sumFin m (fun k => D.ε k * v k) = 0) ∧
        (∀ a b : Fin p, sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          v k * D.Δ k i j * q a i * q b j))) = 0) := by
      intro v hv
      have hvI : v ∈ I := I.ker_mkQ ▸ ((hkerq v).1 hv)
      have hvdiff : InCotensorDiff D f v := (hI v).1 hvI
      have hvf : InKer f v := part1a_inKer D f hD v hvdiff
      constructor
      · have s1 : ∀ k, D.ε k * v k = sumFin n (fun c => C.ε c * f c k) * v k := by
          intro k; rw [hf.2 k]
        rw [sumFin_congr s1]
        have s2 : sumFin m (fun k => sumFin n (fun c => C.ε c * f c k) * v k) =
            sumFin n (fun c => C.ε c * applyLin f v c) := by
          have : ∀ k, sumFin n (fun c => C.ε c * f c k) * v k =
              sumFin n (fun c => C.ε c * (f c k * v k)) := by
            intro k
            rw [← sumFin_mul_right]
            exact sumFin_congr fun c => by ring
          rw [sumFin_congr this, sumFin_comm]
          refine sumFin_congr fun c => ?_
          rw [sumFin_mul_left]
          rfl
        rw [s2, hvf]
        simp [sumFin_zero]
      · rcases hvdiff with ⟨z, hz, rfl⟩
        intro a b
        have hq_slice : ∀ i2 j2, applyLin q (piDiff D (zSlice D z i2 j2)) = fun _ => 0 := by
          intro i2 j2
          rw [hkerq]
          exact (Submodule.Quotient.mk_eq_zero I).2
            ((hI _).2 ⟨zSlice D z i2 j2, zSlice_inCotensor D f hD hDc z hz i2 j2, rfl⟩)
        have h1 :
            sumFin m (fun i1 => sumFin m (fun i2 =>
              (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - z i1 i2) * q a i1 * q b i2)) = 0 := by
          have hs : ∀ i1 i2,
              (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - z i1 i2) * q a i1 * q b i2 =
              sumFin m (fun j2 => D.ε j2 * q a i1 * (q b i2 * piDiff D (zSlice D z i1 j2) i2)) := by
            intro i1 i2
            have hp1 : sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) =
                sumFin m (fun j2 => D.ε j2 * pi1 D (zSlice D z i1 j2) i2) := by
              have : ∀ j2, D.ε j2 * pi1 D (zSlice D z i1 j2) i2 =
                  sumFin m (fun k => (z k j2 * D.ε j2) * D.Δ k i2 i1) := by
                intro j2
                rw [zSlice_pi1 D hD z i1 j2 i2, ← sumFin_mul_left]
                exact sumFin_congr fun k => by ring
              rw [sumFin_congr this, sumFin_comm]
              refine sumFin_congr fun k => ?_
              rw [hDc k i1 i2, sumFin_mul_right]
              rfl
            have hp2 : z i1 i2 = sumFin m (fun j2 => D.ε j2 * pi2 D (zSlice D z i1 j2) i2) := by
              have : ∀ j2, D.ε j2 * pi2 D (zSlice D z i1 j2) i2 =
                  sumFin m (fun r => z i1 r * (D.Δ r i2 j2 * D.ε j2)) := by
                intro j2
                rw [zSlice_pi2 D hD z i1 j2 i2, ← sumFin_mul_left]
                exact sumFin_congr fun r => by ring
              rw [sumFin_congr this, sumFin_comm]
              have : ∀ r, sumFin m (fun j2 => z i1 r * (D.Δ r i2 j2 * D.ε j2)) =
                  z i1 r * (if r = i2 then 1 else 0) := by
                intro r
                rw [sumFin_mul_left, hD.2.2 r i2]
              rw [sumFin_congr this, sumFin_ite_right' m i2 (fun r => z i1 r)]
            rw [hp1, hp2, ← sumFin_sub, ← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun j2 => ?_
            simp only [piDiff]
            ring
          simp_rw [hs]
          have hinner : ∀ i1, sumFin m (fun i2 => sumFin m (fun j2 =>
              D.ε j2 * q a i1 * (q b i2 * piDiff D (zSlice D z i1 j2) i2))) = 0 := by
            intro i1
            rw [sumFin_comm]
            have : ∀ j2, sumFin m (fun i2 => D.ε j2 * q a i1 * (q b i2 * piDiff D (zSlice D z i1 j2) i2)) = 0 := by
              intro j2
              rw [sumFin_mul_left]
              have hq0 := congrFun (hq_slice i1 j2) b
              simp only [applyLin] at hq0
              rw [hq0, mul_zero]
            rw [sumFin_congr this, sumFin_zero]
          rw [sumFin_congr hinner, sumFin_zero]
        have h2 :
            sumFin m (fun i1 => sumFin m (fun i2 =>
              (z i1 i2 - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) * q a i1 * q b i2)) = 0 := by
          have hs : ∀ i1 i2,
              (z i1 i2 - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) * q a i1 * q b i2 =
              sumFin m (fun j2 => D.ε j2 * q b i2 * (q a i1 * piDiff D (zSlice D z j2 i2) i1)) := by
            intro i1 i2
            have hp1 : z i1 i2 = sumFin m (fun j2 => D.ε j2 * pi1 D (zSlice D z j2 i2) i1) := by
              have : ∀ j2, D.ε j2 * pi1 D (zSlice D z j2 i2) i1 =
                  sumFin m (fun p => z p i2 * (D.ε j2 * D.Δ p i1 j2)) := by
                intro j2
                rw [zSlice_pi1 D hD z j2 i2 i1, ← sumFin_mul_left]
                exact sumFin_congr fun p => by ring
              rw [sumFin_congr this, sumFin_comm]
              have : ∀ p, sumFin m (fun j2 => z p i2 * (D.ε j2 * D.Δ p i1 j2)) =
                  z p i2 * (if p = i1 then 1 else 0) := by
                intro p
                have h3 : ∀ j2, z p i2 * (D.ε j2 * D.Δ p i1 j2) =
                    z p i2 * (D.Δ p i1 j2 * D.ε j2) := fun j2 => by ring
                rw [sumFin_congr h3, sumFin_mul_left, hD.2.2 p i1]
              rw [sumFin_congr this, sumFin_ite_right' m i1 (fun p => z p i2)]
            have hp2 : sumFin m (fun k => pi2 D z k * D.Δ k i1 i2) =
                sumFin m (fun j2 => D.ε j2 * pi2 D (zSlice D z j2 i2) i1) := by
              have : ∀ j2, D.ε j2 * pi2 D (zSlice D z j2 i2) i1 =
                  sumFin m (fun r => (D.ε j2 * z j2 r) * D.Δ r i1 i2) := by
                intro j2
                rw [zSlice_pi2 D hD z j2 i2 i1, ← sumFin_mul_left]
                exact sumFin_congr fun r => by ring
              rw [sumFin_congr this, sumFin_comm]
              refine sumFin_congr fun r => ?_
              rw [sumFin_mul_right]
              rfl
            rw [hp1, hp2, ← sumFin_sub, ← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun j2 => ?_
            simp only [piDiff]
            ring
          simp_rw [hs]
          rw [sumFin_comm]
          have hinner : ∀ i2, sumFin m (fun i1 => sumFin m (fun j2 =>
              D.ε j2 * q b i2 * (q a i1 * piDiff D (zSlice D z j2 i2) i1))) = 0 := by
            intro i2
            rw [sumFin_comm]
            have : ∀ j2, sumFin m (fun i1 => D.ε j2 * q b i2 * (q a i1 * piDiff D (zSlice D z j2 i2) i1)) = 0 := by
              intro j2
              rw [sumFin_mul_left]
              have hq0 := congrFun (hq_slice j2 i2) a
              simp only [applyLin] at hq0
              rw [hq0, mul_zero]
            rw [sumFin_congr this, sumFin_zero]
          rw [sumFin_congr hinner, sumFin_zero]
        have hadd := congrArg₂ (· + ·) h1 h2
        rw [zero_add, ← sumFin_add] at hadd
        have hadd2 :
            sumFin m (fun i1 =>
              sumFin m (fun i2 => (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - z i1 i2) * q a i1 * q b i2) +
              sumFin m (fun i2 => (z i1 i2 - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) * q a i1 * q b i2)) =
            sumFin m (fun k => sumFin m (fun i1 => sumFin m (fun i2 =>
              piDiff D z k * D.Δ k i1 i2 * q a i1 * q b i2))) := by
          have s1 : ∀ i1,
              sumFin m (fun i2 => (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - z i1 i2) * q a i1 * q b i2) +
              sumFin m (fun i2 => (z i1 i2 - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) * q a i1 * q b i2) =
              sumFin m (fun i2 => sumFin m (fun k => piDiff D z k * D.Δ k i1 i2 * q a i1 * q b i2)) := by
            intro i1
            rw [← sumFin_add]
            refine sumFin_congr fun i2 => ?_
            have hs : (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - z i1 i2) * q a i1 * q b i2 +
                (z i1 i2 - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) * q a i1 * q b i2 =
                (sumFin m (fun k => pi1 D z k * D.Δ k i1 i2) - sumFin m (fun k => pi2 D z k * D.Δ k i1 i2)) *
                  q a i1 * q b i2 := by ring
            rw [hs, ← sumFin_sub, ← sumFin_mul_right, ← sumFin_mul_right]
            refine sumFin_congr fun k => ?_
            simp only [piDiff]
            ring
          have s2 : ∀ i1, sumFin m (fun i2 => sumFin m (fun k =>
              piDiff D z k * D.Δ k i1 i2 * q a i1 * q b i2)) =
              sumFin m (fun k => sumFin m (fun i2 =>
              piDiff D z k * D.Δ k i1 i2 * q a i1 * q b i2)) := fun i1 => sumFin_comm _ _ _
          rw [sumFin_congr s1, sumFin_congr s2, sumFin_comm]
        rw [← hadd2]
        exact hadd
    obtain ⟨hE, hEc, hqHom⟩ := quotientCoalg D hD hDc q σ hqσ hker_I
    let E : FinCoalgData p :=
      { Δ := fun t a b => sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
          σ k t * D.Δ k i j * q a i * q b j)))
        ε := fun t => sumFin m (fun k => D.ε k * σ k t) }
    have hq_coeq : ∀ z : Fin m → Fin m → Rat, InCotensor D f z →
        applyLin q (pi1 D z) = applyLin q (pi2 D z) := by
      intro z hz
      have hzI : piDiff D z ∈ I := (hI _).2 ⟨z, hz, rfl⟩
      have hker0 : I.mkQ (piDiff D z) = 0 := (Submodule.Quotient.mk_eq_zero I).2 hzI
      have hq0 : applyLin q (piDiff D z) = fun _ => 0 := (hkerq _).2 hker0
      funext a
      have ha := congrFun hq0 a
      simp only [applyLin, piDiff] at ha
      have : (fun k => q a k * (pi1 D z k - pi2 D z k)) =
          (fun k => q a k * pi1 D z k - q a k * pi2 D z k) := funext fun k => mul_sub _ _ _
      rw [this, sumFin_sub, sub_eq_zero] at ha
      exact ha
    obtain ⟨h, _, hhf, _⟩ := hreg.2 p E hE hEc q hqHom hq_coeq
    intro v hv
    have hvq : applyLin q v = fun _ => 0 := by
      rw [← hhf, applyLin_compMat, hv]
      funext a
      simp [applyLin, sumFin_zero]
    have hvI : v ∈ I := I.ker_mkQ ▸ ((hkerq v).1 hvq)
    exact (hI v).1 hvI

lemma part1b_backward {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hf : IsCoalgHom D C f)
    (hsurj : IsSurj f) (hker : ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v) :
    IsRegEpi D C f := by
  refine ⟨fun z hz => ?_, ?_⟩
  · have := part1a_inKer D f hD (piDiff D z) ⟨z, hz, rfl⟩
    funext a
    have ha := congrFun this a
    simp only [applyLin, piDiff] at ha
    have : (fun k => f a k * (pi1 D z k - pi2 D z k)) =
        (fun k => f a k * pi1 D z k - f a k * pi2 D z k) := funext fun k => mul_sub _ _ _
    rw [this, sumFin_sub, sub_eq_zero] at ha
    exact ha
  · intro p E _ _ g hg hcoeq
    obtain ⟨s, hfs⟩ := (isSurj_iff_rightInv f).1 hsurj
    let h : Fin p → Fin n → Rat := compMat g s
    have hcomp : compMat h f = g := by
      funext e k
      let v : Fin m → Rat := fun i => (if i = k then 1 else 0) - sumFin n (fun c => s i c * f c k)
      have hv_ker : InKer f v := by
        funext a
        simp only [applyLin, v]
        have : (fun i => f a i * ((if i = k then 1 else 0) - sumFin n (fun c => s i c * f c k))) =
            (fun i => f a i * (if i = k then 1 else 0) - sumFin n (fun c => (f a i * s i c) * f c k)) := by
          funext i
          rw [mul_sub, ← sumFin_mul_left]
          congr 1
          exact sumFin_congr fun c => by ring
        rw [this, sumFin_sub, sumFin_ite_right' m k (fun i => f a i), sumFin_comm]
        have hcomp2 : ∀ c, sumFin m (fun i => f a i * s i c * f c k) = (if a = c then 1 else 0) * f c k := by
          intro c
          rw [sumFin_mul_right]
          have hc := congrFun (congrFun hfs a) c
          simp only [compMat] at hc
          rw [hc]
        rw [sumFin_congr hcomp2, sumFin_ite_left n a (fun c => f c k), sub_self]
      obtain ⟨z, hz, hzv⟩ := hker v hv_ker
      have hgv := congrFun (hcoeq z hz) e
      have hgv2 : applyLin g v e = 0 := by
        simp only [applyLin, ← hzv, piDiff]
        have : (fun i => g e i * (pi1 D z i - pi2 D z i)) =
            (fun i => g e i * pi1 D z i - g e i * pi2 D z i) := funext fun i => mul_sub _ _ _
        rw [this, sumFin_sub, sub_eq_zero]
        exact hgv
      simp only [applyLin, v] at hgv2
      have hsplit :
          sumFin m (fun i => g e i * ((if i = k then 1 else 0) - sumFin n (fun c => s i c * f c k))) =
          g e k - compMat h f e k := by
        have : ∀ i, g e i * ((if i = k then 1 else 0) - sumFin n (fun c => s i c * f c k)) =
            g e i * (if i = k then 1 else 0) - sumFin n (fun c => (g e i * s i c) * f c k) := by
          intro i
          rw [mul_sub, ← sumFin_mul_left]
          congr 1
          exact sumFin_congr fun c => by ring
        rw [sumFin_congr this, sumFin_sub, sumFin_ite_right' m k (fun i => g e i), sumFin_comm]
        congr 1
        simp only [compMat, h]
        refine sumFin_congr fun c => ?_
        exact sumFin_mul_right _ _ _
      rw [hsplit, sub_eq_zero] at hgv2
      exact hgv2.symm
    refine ⟨h, ?_, hcomp, ?_⟩
    · constructor
      · intro c a b
        have hL : sumFin p (fun e => E.Δ e a b * h e c) =
            sumFin m (fun k => s k c * sumFin m (fun u => sumFin m (fun v => D.Δ k u v * g a u * g b v))) := by
          have s1 : ∀ e, E.Δ e a b * h e c = sumFin m (fun k => s k c * (E.Δ e a b * g e k)) := by
            intro e
            simp only [h, compMat]
            rw [← sumFin_mul_left]
            exact sumFin_congr fun k => by ring
          rw [sumFin_congr s1, sumFin_comm]
          refine sumFin_congr fun k => ?_
          rw [sumFin_mul_left, hg.1 k a b]
        have hga : ∀ u, g a u = sumFin n (fun i => h a i * f i u) :=
          fun u => (congrFun (congrFun hcomp a) u).symm
        have hgb : ∀ v, g b v = sumFin n (fun j => h b j * f j v) :=
          fun v => (congrFun (congrFun hcomp b) v).symm
        have hL2 :
            sumFin m (fun k => s k c * sumFin m (fun u => sumFin m (fun v => D.Δ k u v * g a u * g b v))) =
            sumFin m (fun k => s k c * sumFin n (fun i => sumFin n (fun j =>
              (sumFin m (fun u => sumFin m (fun v => D.Δ k u v * f i u * f j v))) * h a i * h b j))) := by
          refine sumFin_congr fun k => ?_
          congr 1
          have s1 : ∀ u v, D.Δ k u v * g a u * g b v =
              sumFin n (fun i => sumFin n (fun j => (D.Δ k u v * f i u * f j v) * h a i * h b j)) := by
            intro u v
            rw [hga u, hgb v]
            have h1 : D.Δ k u v * sumFin n (fun i => h a i * f i u) =
                sumFin n (fun i => D.Δ k u v * (h a i * f i u)) := (sumFin_mul_left _ _ _).symm
            rw [h1, ← sumFin_mul_right]
            refine sumFin_congr fun i => ?_
            rw [← sumFin_mul_left]
            exact sumFin_congr fun j => by ring
          simp_rw [s1]
          have su : ∀ u, sumFin m (fun v => sumFin n (fun i => sumFin n (fun j =>
              (D.Δ k u v * f i u * f j v) * h a i * h b j))) =
              sumFin n (fun i => sumFin m (fun v => sumFin n (fun j =>
              (D.Δ k u v * f i u * f j v) * h a i * h b j))) :=
            fun u => sumFin_comm _ _ _
          rw [sumFin_congr su, sumFin_comm]
          have s2 : ∀ i, sumFin m (fun u => sumFin m (fun v => sumFin n (fun j =>
              (D.Δ k u v * f i u * f j v) * h a i * h b j))) =
              sumFin n (fun j => sumFin m (fun u => sumFin m (fun v =>
              (D.Δ k u v * f i u * f j v) * h a i * h b j))) := by
            intro i
            have sv : ∀ u, sumFin m (fun v => sumFin n (fun j =>
                (D.Δ k u v * f i u * f j v) * h a i * h b j)) =
                sumFin n (fun j => sumFin m (fun v =>
                (D.Δ k u v * f i u * f j v) * h a i * h b j)) :=
              fun u => sumFin_comm _ _ _
            rw [sumFin_congr sv, sumFin_comm]
          refine sumFin_congr fun i => ?_
          rw [s2 i]
          refine sumFin_congr fun j => ?_
          have s3 : ∀ u, sumFin m (fun v => (D.Δ k u v * f i u * f j v) * h a i * h b j) =
              sumFin m (fun v => D.Δ k u v * f i u * f j v) * (h a i * h b j) := by
            intro u
            rw [sumFin_mul_right, sumFin_mul_right]
            ring
          rw [sumFin_congr s3, sumFin_mul_right]
          ring
        rw [hL, hL2]
        have s4 : ∀ k, s k c * sumFin n (fun i => sumFin n (fun j =>
            sumFin m (fun u => sumFin m (fun v => D.Δ k u v * f i u * f j v)) * h a i * h b j)) =
            sumFin n (fun i => sumFin n (fun j =>
              sumFin n (fun d => (C.Δ d i j * h a i * h b j) * (f d k * s k c)))) := by
          intro k
          rw [← sumFin_mul_left]
          refine sumFin_congr fun i => ?_
          rw [← sumFin_mul_left]
          refine sumFin_congr fun j => ?_
          rw [← hf.1 k i j, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_left]
          exact sumFin_congr fun d => by ring
        rw [sumFin_congr s4, sumFin_comm]
        refine sumFin_congr fun i => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun j => ?_
        rw [sumFin_comm]
        have s5 : ∀ d, sumFin m (fun k => (C.Δ d i j * h a i * h b j) * (f d k * s k c)) =
            (if d = c then 1 else 0) * (C.Δ d i j * h a i * h b j) := by
          intro d
          rw [sumFin_mul_left]
          have hd := congrFun (congrFun hfs d) c
          simp only [compMat] at hd
          rw [hd]
          ring
        rw [sumFin_congr s5, sumFin_ite_left' n c (fun d => C.Δ d i j * h a i * h b j)]
      · intro c
        calc sumFin p (fun e => E.ε e * h e c)
            = sumFin p (fun e => E.ε e * sumFin m (fun k => g e k * s k c)) := rfl
          _ = sumFin m (fun k => sumFin p (fun e => E.ε e * g e k) * s k c) := by
              have : ∀ e, E.ε e * sumFin m (fun k => g e k * s k c) =
                  sumFin m (fun k => (E.ε e * g e k) * s k c) := by
                intro e
                rw [← sumFin_mul_left]
                exact sumFin_congr fun k => by ring
              rw [sumFin_congr this, sumFin_comm]
              exact sumFin_congr fun k => sumFin_mul_right _ _ _
          _ = sumFin m (fun k => D.ε k * s k c) := by
              exact sumFin_congr fun k => by rw [hg.2 k]
          _ = sumFin m (fun k => sumFin n (fun a => C.ε a * f a k) * s k c) := by
              exact sumFin_congr fun k => by rw [hf.2 k]
          _ = sumFin n (fun a => C.ε a * sumFin m (fun k => f a k * s k c)) := by
              have : ∀ k, sumFin n (fun a => C.ε a * f a k) * s k c =
                  sumFin n (fun a => C.ε a * (f a k * s k c)) := by
                intro k
                rw [← sumFin_mul_right]
                exact sumFin_congr fun a => by ring
              rw [sumFin_congr this, sumFin_comm]
              exact sumFin_congr fun a => sumFin_mul_left _ _ _
          _ = sumFin n (fun a => C.ε a * (if a = c then 1 else 0)) := by
              refine sumFin_congr fun a => ?_
              have ha := congrFun (congrFun hfs a) c
              simp only [compMat] at ha
              rw [ha]
          _ = C.ε c := sumFin_ite_right' n c C.ε
    · intro h' _ hh'
      calc h' = compMat h' (fun a b : Fin n => if a = b then (1 : Rat) else 0) := (compMat_id_right h').symm
        _ = compMat h' (compMat f s) := by rw [hfs]
        _ = compMat (compMat h' f) s := (compMat_assoc h' f s).symm
        _ = compMat g s := by rw [hh']

/-! ## Part 2 -/

lemma part2 {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat)
    (hD : IsCoalg D) (hf : IsCoalgHom D C f) (hs : IsComoduleSection D C f s) :
    IsRegEpi D C f := by
  refine part1b_backward D C f hD hf ?_ ?_
  · exact (isSurj_iff_rightInv f).2 ⟨s, hs.1⟩
  · intro v hv
    let z : Fin m → Fin m → Rat := fun i j =>
      sumFin m (fun p => sumFin m (fun q => sumFin n (fun a => v p * D.Δ p i q * f a q * s j a)))
    refine ⟨z, ?_, ?_⟩
    · intro i a j
      simp only [z]
      have hL :
          sumFin m (fun p1 => sumFin m (fun r =>
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => v p * D.Δ p p1 q * f b q * s j b))) *
              D.Δ p1 i r * f a r)) =
          sumFin m (fun p => sumFin m (fun p2 => sumFin n (fun c => sumFin n (fun b =>
            v p * D.Δ p i p2 * f c p2 * C.Δ c a b * s j b)))) := by
        have s1 : ∀ p1 r,
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => v p * D.Δ p p1 q * f b q * s j b))) *
              D.Δ p1 i r * f a r =
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b =>
              v p * (D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b))) := by
          intro p1 r
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          refine sumFin_congr fun p => ?_
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          refine sumFin_congr fun q => ?_
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          exact sumFin_congr fun b => by ring
        simp_rw [s1]
        have s2 : ∀ p1, sumFin m (fun r => sumFin m (fun p => sumFin m (fun q => sumFin n (fun b =>
            v p * (D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b)))) =
            sumFin m (fun p => sumFin m (fun r => sumFin m (fun q => sumFin n (fun b =>
            v p * (D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b)))) :=
          fun p1 => sumFin_comm _ _ _
        rw [sumFin_congr s2, sumFin_comm]
        refine sumFin_congr fun p => ?_
        have s3 : sumFin m (fun p1 => sumFin m (fun r => sumFin m (fun q => sumFin n (fun b =>
            v p * (D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b)))) =
            sumFin m (fun r => sumFin m (fun q => sumFin n (fun b =>
              v p * sumFin m (fun p1 => D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b))) := by
          rw [sumFin_comm]
          refine sumFin_congr fun r => ?_
          rw [sumFin_comm]
          refine sumFin_congr fun q => ?_
          rw [sumFin_comm]
          refine sumFin_congr fun b => ?_
          have : (fun p1 => v p * (D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b) =
              (fun p1 => (D.Δ p p1 q * D.Δ p1 i r) * (v p * f a r * f b q * s j b)) := by
            funext p1; ring
          rw [this, sumFin_mul_right]
          ring
        rw [s3]
        have coassoc_p : ∀ r q, sumFin m (fun p1 => D.Δ p p1 q * D.Δ p1 i r) =
            sumFin m (fun p2 => D.Δ p i p2 * D.Δ p2 r q) := fun r q => hD.1 p i r q
        have s4 : ∀ r q, sumFin n (fun b => v p * sumFin m (fun p1 => D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b) =
            sumFin m (fun p2 => sumFin n (fun b => v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b)) := by
          intro r q
          have hb : ∀ b, v p * sumFin m (fun p1 => D.Δ p p1 q * D.Δ p1 i r) * f a r * f b q * s j b =
              sumFin m (fun p2 => v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b) := by
            intro b
            rw [coassoc_p r q, ← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
            exact sumFin_congr fun p2 => by ring
          rw [sumFin_congr hb, sumFin_comm]
        have s5 : sumFin m (fun r => sumFin m (fun q => sumFin m (fun p2 => sumFin n (fun b =>
            v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b)))) =
            sumFin m (fun p2 => sumFin n (fun b =>
            v p * D.Δ p i p2 * sumFin m (fun r => sumFin m (fun q => D.Δ p2 r q * f a r * f b q)) * s j b)) := by
          rw [sumFin_comm]
          have t1 : ∀ q, sumFin m (fun r => sumFin m (fun p2 => sumFin n (fun b =>
              v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b))) =
              sumFin m (fun p2 => sumFin n (fun b => sumFin m (fun r =>
              v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b))) := by
            intro q
            rw [sumFin_comm]
            exact sumFin_congr fun p2 => sumFin_comm _ _ _
          simp_rw [t1]
          rw [sumFin_comm m m]
          refine sumFin_congr fun p2 => ?_
          rw [sumFin_comm m n]
          refine sumFin_congr fun b => ?_
          rw [sumFin_comm m m]
          have t2 : ∀ r, sumFin m (fun q => v p * D.Δ p i p2 * (D.Δ p2 r q * f a r * f b q) * s j b) =
              (v p * D.Δ p i p2) * sumFin m (fun q => D.Δ p2 r q * f a r * f b q) * s j b := by
            intro r
            rw [sumFin_mul_right, sumFin_mul_left]
          rw [sumFin_congr t2, sumFin_mul_right, sumFin_mul_left]
        rw [sumFin_congr (fun r => sumFin_congr (s4 r)), s5]
        refine sumFin_congr fun p2 => ?_
        have s6 : ∀ b, sumFin m (fun r => sumFin m (fun q => D.Δ p2 r q * f a r * f b q)) =
            sumFin n (fun c => C.Δ c a b * f c p2) := fun b => (hf.1 p2 a b).symm
        have s7 : ∀ b, v p * D.Δ p i p2 * sumFin m (fun r => sumFin m (fun q => D.Δ p2 r q * f a r * f b q)) * s j b =
            sumFin n (fun c => v p * D.Δ p i p2 * f c p2 * C.Δ c a b * s j b) := by
          intro b
          rw [s6 b, ← sumFin_mul_left, ← sumFin_mul_right]
          exact sumFin_congr fun c => by ring
        rw [sumFin_congr s7, sumFin_comm]
      have hR :
          sumFin m (fun q1 => sumFin m (fun r1 =>
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => v p * D.Δ p i q * f b q * s q1 b))) *
              D.Δ q1 r1 j * f a r1)) =
          sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => sumFin n (fun c =>
            v p * D.Δ p i q * f b q * C.Δ b a c * s j c)))) := by
        have s1 : ∀ q1 r1,
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => v p * D.Δ p i q * f b q * s q1 b))) *
              D.Δ q1 r1 j * f a r1 =
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b =>
              v p * D.Δ p i q * f b q * (s q1 b * D.Δ q1 r1 j * f a r1)))) := by
          intro q1 r1
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          refine sumFin_congr fun p => ?_
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          refine sumFin_congr fun q => ?_
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          exact sumFin_congr fun b => by ring
        simp_rw [s1]
        have s2 : ∀ q1, sumFin m (fun r1 => sumFin m (fun p => sumFin m (fun q => sumFin n (fun b =>
            v p * D.Δ p i q * f b q * (s q1 b * D.Δ q1 r1 j * f a r1))))) =
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun b => sumFin m (fun r1 =>
            v p * D.Δ p i q * f b q * (s q1 b * D.Δ q1 r1 j * f a r1))))) := by
          intro q1
          rw [sumFin_comm]
          refine sumFin_congr fun p => ?_
          rw [sumFin_comm]
          exact sumFin_congr fun q => sumFin_comm _ _ _
        rw [sumFin_congr s2, sumFin_comm]
        refine sumFin_congr fun p => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun q => ?_
        rw [sumFin_comm]
        refine sumFin_congr fun b => ?_
        have s3 : sumFin m (fun q1 => sumFin m (fun r1 =>
            v p * D.Δ p i q * f b q * (s q1 b * D.Δ q1 r1 j * f a r1))) =
            (v p * D.Δ p i q * f b q) * sumFin m (fun q1 => sumFin m (fun r1 =>
            s q1 b * D.Δ q1 r1 j * f a r1)) := by
          rw [← sumFin_mul_left]
          exact sumFin_congr fun q1 => sumFin_mul_left _ _ _
        rw [s3, hs.2.2 b a j, ← sumFin_mul_left]
        exact sumFin_congr fun c => by ring
      rw [hL, hR]
    · funext i
      have h1 : pi1 D z i = v i := by
        simp only [pi1, z]
        have s1 : ∀ j, sumFin m (fun p => sumFin m (fun q => sumFin n (fun a => v p * D.Δ p i q * f a q * s j a))) * D.ε j =
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun a => v p * D.Δ p i q * f a q * (D.ε j * s j a)))) := by
          intro j
          rw [← sumFin_mul_right]
          refine sumFin_congr fun p => ?_
          rw [← sumFin_mul_right]
          refine sumFin_congr fun q => ?_
          rw [← sumFin_mul_right]
          exact sumFin_congr fun a => by ring
        rw [sumFin_congr s1, sumFin_comm]
        have s2 : ∀ p, sumFin m (fun j => sumFin m (fun q => sumFin n (fun a => v p * D.Δ p i q * f a q * (D.ε j * s j a)))) =
            v p * (if p = i then 1 else 0) := by
          intro p
          rw [sumFin_comm]
          have s3 : ∀ q, sumFin m (fun j => sumFin n (fun a => v p * D.Δ p i q * f a q * (D.ε j * s j a))) =
              v p * (D.Δ p i q * D.ε q) := by
            intro q
            rw [sumFin_comm]
            have s4 : ∀ a, sumFin m (fun j => v p * D.Δ p i q * f a q * (D.ε j * s j a)) =
                v p * D.Δ p i q * (C.ε a * f a q) := by
              intro a
              rw [sumFin_mul_left, hs.2.1 a]
              ring
            rw [sumFin_congr s4, sumFin_mul_left, hf.2 q]
            ring
          rw [sumFin_congr s3, sumFin_mul_left, hD.2.2 p i]
        rw [sumFin_congr s2, sumFin_ite_right' m i v]
      have h2 : pi2 D z i = 0 := by
        simp only [pi2, z]
        have s1 : ∀ k, D.ε k * sumFin m (fun p => sumFin m (fun q => sumFin n (fun a => v p * D.Δ p k q * f a q * s i a))) =
            sumFin m (fun p => sumFin m (fun q => sumFin n (fun a => v p * (D.ε k * D.Δ p k q) * f a q * s i a))) := by
          intro k
          rw [← sumFin_mul_left]
          refine sumFin_congr fun p => ?_
          rw [← sumFin_mul_left]
          refine sumFin_congr fun q => ?_
          rw [← sumFin_mul_left]
          exact sumFin_congr fun a => by ring
        rw [sumFin_congr s1, sumFin_comm]
        have s2 : ∀ p, sumFin m (fun k => sumFin m (fun q => sumFin n (fun a => v p * (D.ε k * D.Δ p k q) * f a q * s i a))) =
            sumFin n (fun a => (f a p * v p) * s i a) := by
          intro p
          rw [sumFin_comm]
          have s3 : ∀ q, sumFin m (fun k => sumFin n (fun a => v p * (D.ε k * D.Δ p k q) * f a q * s i a)) =
              sumFin n (fun a => (if p = q then 1 else 0) * (f a q * v p * s i a)) := by
            intro q
            rw [sumFin_comm]
            refine sumFin_congr fun a => ?_
            have : (fun k => v p * (D.ε k * D.Δ p k q) * f a q * s i a) =
                (fun k => (D.ε k * D.Δ p k q) * (f a q * v p * s i a)) := by
              funext k; ring
            rw [this, sumFin_mul_right, hD.2.1 p q]
          rw [sumFin_congr s3, sumFin_comm]
          refine sumFin_congr fun a => ?_
          rw [sumFin_ite_left m p (fun q => f a q * v p * s i a)]
        rw [sumFin_congr s2, sumFin_comm]
        have s4 : ∀ a, sumFin m (fun p => (f a p * v p) * s i a) = applyLin f v a * s i a := by
          intro a
          rw [sumFin_mul_right]
          rfl
        rw [sumFin_congr s4, hv]
        simp [sumFin_zero]
      simp only [piDiff, h1, h2, sub_zero]

/-! ## Part 3 -/

lemma part3 {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) (b : Fin m → Rat)
    (hDc : IsCocomm D)
    (hb : InDualEq D f b)
    (w : Fin m → Rat) (hw : InCotensorDiff D f w) : pairDot b w = 0 := by
  rcases hb with ⟨k, a, x, y, hEq⟩
  rcases hw with ⟨z, hz, rfl⟩
  have hLHS : pairDot b (piDiff D z) =
      sumFin m (fun i => sumFin m (fun j => (b i * D.ε j - D.ε i * b j) * z i j)) := by
    simp only [pairDot, piDiff, pi1, pi2]
    have s1 : ∀ i, b i * (sumFin m (fun j => z i j * D.ε j) - sumFin m (fun j => D.ε j * z j i)) =
        sumFin m (fun j => b i * D.ε j * z i j) - sumFin m (fun j => D.ε j * b i * z j i) := by
      intro i
      rw [mul_sub, ← sumFin_mul_left, ← sumFin_mul_left]
      congr 1
      · exact sumFin_congr fun j => by ring
      · exact sumFin_congr fun j => by ring
    rw [sumFin_congr s1, sumFin_sub]
    have s2 : sumFin m (fun i => sumFin m (fun j => D.ε j * b i * z j i)) =
        sumFin m (fun i => sumFin m (fun j => D.ε i * b j * z i j)) := by
      rw [sumFin_comm]
    rw [s2, ← sumFin_sub]
    refine sumFin_congr fun i => ?_
    rw [← sumFin_sub]
    exact sumFin_congr fun j => by ring
  rw [hLHS]
  have hsub : ∀ i j, (b i * D.ε j - D.ε i * b j) * z i j =
      sumFin k (fun t =>
        (dualMul D (dualPull f (a t)) (x t) i * y t j -
         x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j) := by
    intro i j
    rw [hEq i j, ← sumFin_mul_right]
  simp_rw [hsub]
  have s1 : ∀ i, sumFin m (fun j => sumFin k (fun t =>
      (dualMul D (dualPull f (a t)) (x t) i * y t j -
       x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j)) =
      sumFin k (fun t => sumFin m (fun j =>
      (dualMul D (dualPull f (a t)) (x t) i * y t j -
       x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j)) :=
    fun i => sumFin_comm _ _ _
  rw [sumFin_congr s1, sumFin_comm]
  have ht : ∀ t : Fin k, sumFin m (fun i => sumFin m (fun j =>
      (dualMul D (dualPull f (a t)) (x t) i * y t j -
       x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j)) = 0 := by
    intro t
    have hsplit : sumFin m (fun i => sumFin m (fun j =>
        (dualMul D (dualPull f (a t)) (x t) i * y t j -
         x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j)) =
        sumFin m (fun i => sumFin m (fun j => dualMul D (dualPull f (a t)) (x t) i * y t j * z i j)) -
        sumFin m (fun i => sumFin m (fun j => x t i * dualMul D (dualPull f (a t)) (y t) j * z i j)) := by
      have : ∀ i, sumFin m (fun j =>
          (dualMul D (dualPull f (a t)) (x t) i * y t j -
           x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j) =
          sumFin m (fun j => dualMul D (dualPull f (a t)) (x t) i * y t j * z i j) -
          sumFin m (fun j => x t i * dualMul D (dualPull f (a t)) (y t) j * z i j) := by
        intro i
        rw [← sumFin_sub]
        exact sumFin_congr fun j => by ring
      rw [sumFin_congr this, sumFin_sub]
    rw [hsplit, sub_eq_zero]
    have hL :
        sumFin m (fun i => sumFin m (fun j => dualMul D (dualPull f (a t)) (x t) i * y t j * z i j)) =
        sumFin n (fun c => sumFin m (fun s => sumFin m (fun j =>
          (sumFin m (fun i => sumFin m (fun r => z i j * D.Δ i s r * f c r))) * a t c * x t s * y t j))) := by
      have p1 : ∀ i j, dualMul D (dualPull f (a t)) (x t) i * y t j * z i j =
          sumFin m (fun r => sumFin m (fun s => sumFin n (fun c =>
            z i j * D.Δ i s r * f c r * a t c * x t s * y t j))) := by
        intro i j
        simp only [dualMul, dualPull]
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun r => ?_
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun s => ?_
        rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun c => ?_
        rw [hDc i r s]
        ring
      simp_rw [p1]
      have p2 : ∀ i, sumFin m (fun j => sumFin m (fun r => sumFin m (fun s => sumFin n (fun c =>
          z i j * D.Δ i s r * f c r * a t c * x t s * y t j)))) =
          sumFin n (fun c => sumFin m (fun s => sumFin m (fun j => sumFin m (fun r =>
          z i j * D.Δ i s r * f c r * a t c * x t s * y t j)))) := by
        intro i
        rw [sumFin_comm m m]
        have q1 : ∀ r, sumFin m (fun j => sumFin m (fun s => sumFin n (fun c =>
            z i j * D.Δ i s r * f c r * a t c * x t s * y t j))) =
            sumFin n (fun c => sumFin m (fun s => sumFin m (fun j =>
            z i j * D.Δ i s r * f c r * a t c * x t s * y t j))) := by
          intro r
          rw [sumFin_comm]
          have q2 : ∀ s, sumFin m (fun j => sumFin n (fun c =>
              z i j * D.Δ i s r * f c r * a t c * x t s * y t j)) =
              sumFin n (fun c => sumFin m (fun j =>
              z i j * D.Δ i s r * f c r * a t c * x t s * y t j)) := fun s => sumFin_comm _ _ _
          rw [sumFin_congr q2, sumFin_comm]
        rw [sumFin_congr q1, sumFin_comm]
        refine sumFin_congr fun c => ?_
        rw [sumFin_comm]
        exact sumFin_congr fun s => sumFin_comm _ _ _
      rw [sumFin_congr p2, sumFin_comm]
      refine sumFin_congr fun c => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun s => ?_
      rw [sumFin_comm]
      refine sumFin_congr fun j => ?_
      have p3 : ∀ i, sumFin m (fun r => z i j * D.Δ i s r * f c r * a t c * x t s * y t j) =
          sumFin m (fun r => z i j * D.Δ i s r * f c r) * a t c * x t s * y t j := by
        intro i
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      simp_rw [p3, sumFin_mul_right]
    rw [hL]
    have hcot : ∀ c s j,
        sumFin m (fun i => sumFin m (fun r => z i j * D.Δ i s r * f c r)) =
        sumFin m (fun q => sumFin m (fun r => z s q * D.Δ q r j * f c r)) :=
      fun c s j => hz s c j
    have hL2 :
        sumFin n (fun c => sumFin m (fun s => sumFin m (fun j =>
          sumFin m (fun i => sumFin m (fun r => z i j * D.Δ i s r * f c r)) * a t c * x t s * y t j))) =
        sumFin n (fun c => sumFin m (fun s => sumFin m (fun j =>
          sumFin m (fun q => sumFin m (fun r => z s q * D.Δ q r j * f c r)) * a t c * x t s * y t j))) := by
      refine sumFin_congr fun c => sumFin_congr fun s => sumFin_congr fun j => ?_
      rw [hcot c s j]
    rw [hL2]
    have hR :
        sumFin n (fun c => sumFin m (fun s => sumFin m (fun j =>
          sumFin m (fun q => sumFin m (fun r => z s q * D.Δ q r j * f c r)) * a t c * x t s * y t j))) =
        sumFin m (fun s => sumFin m (fun q => x t s * dualMul D (dualPull f (a t)) (y t) q * z s q)) := by
      have p1 : ∀ c s j,
          sumFin m (fun q => sumFin m (fun r => z s q * D.Δ q r j * f c r)) * a t c * x t s * y t j =
          sumFin m (fun q => sumFin m (fun r => x t s * (D.Δ q r j * (a t c * f c r) * y t j) * z s q)) := by
        intro c s j
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        refine sumFin_congr fun q => ?_
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        exact sumFin_congr fun r => by ring
      simp_rw [p1]
      rw [sumFin_comm]
      refine sumFin_congr fun s => ?_
      have p2 : ∀ c, sumFin m (fun j => sumFin m (fun q => sumFin m (fun r =>
          x t s * (D.Δ q r j * (a t c * f c r) * y t j) * z s q))) =
          sumFin m (fun q => sumFin m (fun r => sumFin m (fun j =>
          x t s * (D.Δ q r j * (a t c * f c r) * y t j) * z s q))) := by
        intro c
        rw [sumFin_comm]
        exact sumFin_congr fun q => sumFin_comm _ _ _
      rw [sumFin_congr p2, sumFin_comm]
      refine sumFin_congr fun q => ?_
      have p3 : sumFin n (fun c => sumFin m (fun r => sumFin m (fun j =>
          x t s * (D.Δ q r j * (a t c * f c r) * y t j) * z s q))) =
          x t s * dualMul D (dualPull f (a t)) (y t) q * z s q := by
        simp only [dualMul, dualPull]
        rw [← sumFin_mul_left, ← sumFin_mul_right, sumFin_comm n m]
        refine sumFin_congr fun r => ?_
        rw [← sumFin_mul_left, ← sumFin_mul_right, sumFin_comm n m]
        refine sumFin_congr fun j => ?_
        have hc : ∀ c, x t s * (D.Δ q r j * (a t c * f c r) * y t j) * z s q =
            (a t c * f c r) * (x t s * D.Δ q r j * y t j * z s q) := by
          intro c; ring
        rw [sumFin_congr hc, sumFin_mul_right]
        ring
      exact p3
    exact hR
  rw [sumFin_congr ht, sumFin_zero]

end

/-! ## Part 4 -/

def exA : Fin 3 → Fin 3 → Rat
  | 0 => fun c => if c.val = 2 then 1 else 0
  | 1 => fun c => if c.val = 1 then 1 else 0
  | 2 => fun c => if c.val = 2 then 1 else 0

def exX : Fin 3 → Fin 6 → Rat
  | 0 => fun i => if i.val = 2 then 1 else 0
  | 1 => fun i => if i.val = 2 then -1 else 0
  | 2 => fun i => if i.val = 0 then 1 else 0

def exY : Fin 3 → Fin 6 → Rat
  | 0 => fun j => if j.val = 0 then 1 else 0
  | 1 => fun j => if j.val = 2 then 1 else 0
  | 2 => fun j => if j.val = 2 then 1 else 0

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

lemma sumFin_natCast : ∀ (n : Nat) (g : Fin n → Nat),
    sumFin n (fun i => (g i : Rat)) = (sumFinNat n g : Rat)
  | 0, _ => by simp [sumFin, sumFinNat]
  | n + 1, g => by
    simp only [sumFin, sumFinNat, Nat.cast_add]
    rw [sumFin_natCast n (fun i => g i.castSucc)]

def exDΔNat (k i j : Fin 6) : Nat :=
  match k.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 1, 0, 1 => 1 | 1, 1, 0 => 1
  | 2, 0, 2 => 1 | 2, 2, 0 => 1
  | 3, 0, 3 => 1 | 3, 2, 2 => 1 | 3, 3, 0 => 1
  | 4, 0, 4 => 1 | 4, 1, 2 => 1 | 4, 2, 1 => 1 | 4, 4, 0 => 1
  | 5, 0, 5 => 1 | 5, 1, 3 => 1 | 5, 2, 4 => 1 | 5, 3, 1 => 1 | 5, 4, 2 => 1 | 5, 5, 0 => 1
  | _, _, _ => 0

def exDεNat (k : Fin 6) : Nat := if k.val = 0 then 1 else 0

lemma exD_Δ_eq (k i j : Fin 6) : exD.Δ k i j = (exDΔNat k i j : Rat) := by
  revert k i j; decide +kernel

lemma exD_ε_eq (k : Fin 6) : exD.ε k = (exDεNat k : Rat) := by
  revert k; decide +kernel

lemma exD_coalg : IsCoalg exD := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j l
    simp only [exD_Δ_eq, ← Nat.cast_mul, sumFin_natCast, Nat.cast_inj]
    revert k i j l
    decide +kernel
  · intro k j
    simp only [exD_Δ_eq, exD_ε_eq, ← Nat.cast_mul, sumFin_natCast]
    have hNat : sumFinNat 6 (fun i => exDεNat i * exDΔNat k i j) = if k = j then 1 else 0 := by
      revert k j; decide +kernel
    rw [hNat]
    split <;> simp
  · intro k i
    simp only [exD_Δ_eq, exD_ε_eq, ← Nat.cast_mul, sumFin_natCast]
    have hNat : sumFinNat 6 (fun j => exDΔNat k i j * exDεNat j) = if k = i then 1 else 0 := by
      revert k i; decide +kernel
    rw [hNat]
    split <;> simp

lemma exC_coalg : IsCoalg exC := by unfold IsCoalg; decide +kernel
lemma exQ_coalg : IsCoalg exQ := by unfold IsCoalg; decide +kernel
lemma exD_cocomm : IsCocomm exD := by unfold IsCocomm; decide_cbv
lemma exC_cocomm : IsCocomm exC := by unfold IsCocomm; decide_cbv
lemma exQ_cocomm : IsCocomm exQ := by unfold IsCocomm; decide_cbv
lemma exF_hom : IsCoalgHom exD exC exF := by unfold IsCoalgHom; decide +kernel
lemma exQMap_hom : IsCoalgHom exD exQ exQMap := by unfold IsCoalgHom; decide +kernel
lemma exBasis5_inKer : InKer exF exBasis5 := by
  funext a
  fin_cases a <;> decide_cbv

lemma exF_surj : IsSurj exF := by
  intro w
  refine ⟨fun k => match k.val with | 0 => w 0 | 1 => w 1 | 4 => w 2 | _ => 0, ?_⟩
  funext a
  fin_cases a <;> simp [applyLin, sumFin, exF]

lemma exF_epi : IsEpi exC exF := by
  intro p E _ _ g1 g2 _ _ hcomp
  obtain ⟨s, hs⟩ := (isSurj_iff_rightInv exF).1 exF_surj
  calc g1 = compMat g1 (fun a b : Fin 3 => if a = b then (1 : Rat) else 0) := (compMat_id_right g1).symm
    _ = compMat g1 (compMat exF s) := by rw [hs]
    _ = compMat (compMat g1 exF) s := (compMat_assoc g1 exF s).symm
    _ = compMat (compMat g2 exF) s := by rw [hcomp]
    _ = compMat g2 (compMat exF s) := compMat_assoc g2 exF s
    _ = compMat g2 (fun a b : Fin 3 => if a = b then (1 : Rat) else 0) := by rw [hs]
    _ = g2 := compMat_id_right g2

lemma exBasis5_inDualEq : InDualEq exD exF exBasis5 := by
  refine ⟨3, exA, exX, exY, ?_⟩
  decide +kernel

lemma exBasis5_not_inCotensorDiff : ¬ InCotensorDiff exD exF exBasis5 := by
  intro h
  have h0 : pairDot exBasis5 exBasis5 = 0 :=
    part3 exD exF exBasis5 exD_cocomm exBasis5_inDualEq exBasis5 h
  have h1 : pairDot exBasis5 exBasis5 = 1 := by decide_cbv
  rw [h1] at h0
  exact one_ne_zero h0

lemma exF_not_regEpi : ¬ IsRegEpi exD exC exF := by
  intro hreg
  have hker := (part1b_forward exD exC exF exD_coalg exC_coalg exD_cocomm exC_cocomm exF_hom hreg).2
  exact exBasis5_not_inCotensorDiff (hker exBasis5 exBasis5_inKer)

lemma exQMap_coeq : ∀ z : Fin 6 → Fin 6 → Rat, InCotensor exD exF z →
    applyLin exQMap (pi1 exD z) = applyLin exQMap (pi2 exD z) := by
  intro z hz
  have hker : InKer exF (piDiff exD z) :=
    part1a_inKer exD exF exD_coalg (piDiff exD z) ⟨z, hz, rfl⟩
  have hdot : pairDot exBasis5 (piDiff exD z) = 0 :=
    part3 exD exF exBasis5 exD_cocomm exBasis5_inDualEq (piDiff exD z) ⟨z, hz, rfl⟩
  have h0 : pi1 exD z 0 = pi2 exD z 0 := by
    have hh := congrFun hker 0
    simpa [InKer, applyLin, sumFin, exF, piDiff, sub_eq_zero] using hh
  have h1 : pi1 exD z 1 = pi2 exD z 1 := by
    have hh := congrFun hker 1
    simpa [InKer, applyLin, sumFin, exF, piDiff, sub_eq_zero] using hh
  have h2 : pi1 exD z 4 = pi2 exD z 4 := by
    have hh := congrFun hker 2
    simpa [InKer, applyLin, sumFin, exF, piDiff, sub_eq_zero] using hh
  have h5 : pi1 exD z 5 = pi2 exD z 5 := by
    simpa [pairDot, sumFin, exBasis5, piDiff, sub_eq_zero] using hdot
  funext a
  fin_cases a <;> simp [applyLin, sumFin, exQMap, h0, h1, h2, h5]

lemma exQMap_no_factor :
    ¬ ∃ h : Fin 4 → Fin 3 → Rat, IsCoalgHom exC exQ h ∧ compMat h exF = exQMap := by
  rintro ⟨h, _, hcomp⟩
  have h35 := congrFun (congrFun hcomp 3) 5
  simp [compMat, sumFin, exF, exQMap] at h35

end OMA.P_mo_265462

theorem OMA.solution : type_of% @OMA.S_mo_265462.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n D C f hD _ _ _ _
    refine ⟨?_, ?_⟩
    · intro l T g h hT hg hh hfg t
      exact OMA.P_mo_265462.part1a_pairMap D T f g h hT hg hh hfg t
    · intro v hv
      exact OMA.P_mo_265462.part1a_inKer D f hD v hv
  · intro m n D C f hD hC hDc hCc hf
    exact ⟨OMA.P_mo_265462.part1b_forward D C f hD hC hDc hCc hf,
           fun ⟨hs, hk⟩ => OMA.P_mo_265462.part1b_backward D C f hD hf hs hk⟩
  · intro m n D C f s hD _ _ _ hf hs
    exact OMA.P_mo_265462.part2 D C f s hD hf hs
  · intro m n D C f b _ _ hDc _ _ hb w hw
    exact OMA.P_mo_265462.part3 D f b hDc hb w hw
  · refine ⟨OMA.P_mo_265462.exD_coalg, OMA.P_mo_265462.exC_coalg, OMA.P_mo_265462.exQ_coalg,
            OMA.P_mo_265462.exD_cocomm, OMA.P_mo_265462.exC_cocomm, OMA.P_mo_265462.exQ_cocomm,
            OMA.P_mo_265462.exF_hom, OMA.P_mo_265462.exQMap_hom,
            OMA.P_mo_265462.exF_surj, OMA.P_mo_265462.exF_epi,
            OMA.P_mo_265462.exBasis5_inKer, OMA.P_mo_265462.exBasis5_not_inCotensorDiff,
            OMA.P_mo_265462.exF_not_regEpi, OMA.P_mo_265462.exQMap_coeq,
            OMA.P_mo_265462.exQMap_no_factor⟩
