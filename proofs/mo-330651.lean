import OMAStatements.S_mo_330651
import Mathlib

open OMA.S_mo_330651
open scoped BigOperators

namespace OMA.P_mo_330651

abbrev ringOf {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

lemma natK_eq {K : Type} (R : CommRingData K) (n : Nat) :
    letI := ringOf R
    natK R n = (n : K) := by
  letI := ringOf R
  induction n with
  | zero => rfl
  | succ n ih =>
    change natK R n + 1 = (n.succ : K)
    rw [ih, Nat.cast_succ]

lemma sum_eq {K : Type} (R : CommRingData K) {d : Nat} (f : Fin d → K) :
    letI := ringOf R
    rsum R f = ∑ i, f i := by
  letI := ringOf R
  induction d with
  | zero => simp [rsum]; rfl
  | succ d ih =>
    change rsum R (fun i => f i.castSucc) + f (Fin.last d) = _
    rw [ih, Fin.sum_univ_castSucc]

def delta {K : Type} [CommRing K] {d : Nat} (i j : Fin d) : K := if i = j then 1 else 0
def sig {K : Type} [CommRing K] {d : Nat} (x : Fin d → K) (i j : Fin d) : K := delta i j - x i * x j
def rad {K : Type} [CommRing K] {d : Nat} (x : Fin d → K) : K := ∑ i, x i * x i

lemma sig_eq {K : Type} (R : CommRingData K) {d : Nat} (x : Fin d → K) (i j : Fin d) :
    letI := ringOf R
    sigma R x i j = sig x i j := rfl

lemma dsig_eq {K : Type} (R : CommRingData K) {d : Nat} (x : Fin d → K) (k i j : Fin d) :
    letI := ringOf R
    dsigma R x k i j = -(delta i k * x j + delta j k * x i) := rfl

variable {K : Type} [CommRing K] {d : Nat}

lemma pick (i : Fin d) (f : Fin d → K) : ∑ j, delta i j * f j = f i := by
  simp [delta, ite_mul]

lemma symm (x : Fin d → K) (i j : Fin d) : sig x i j = sig x j i := by
  simp [sig, delta, eq_comm, mul_comm]

lemma act (x v : Fin d → K) (i : Fin d) :
    ∑ j, sig x i j * v j = v i - x i * ∑ j, x j * v j := by
  simp only [sig, sub_mul, Finset.sum_sub_distrib, pick, mul_assoc, ← Finset.mul_sum]

lemma col (x : Fin d → K) (j : Fin d) :
    ∑ i, x i * sig x i j = (1 - rad x) * x j := by
  calc
    _ = ∑ i, sig x j i * x i := Finset.sum_congr rfl fun i _ => by rw [symm x j i, mul_comm]
    _ = _ := by rw [act, rad]; ring

lemma prod (x : Fin d → K) (i j : Fin d) :
    ∑ k, sig x i k * sig x k j = sig x i j + (rad x - 1) * (x i * x j) := by
  rw [act, col]
  ring

lemma tr (x : Fin d → K) : ∑ i, sig x i i = (d : K) - rad x := by
  simp [sig, delta, rad, Finset.sum_sub_distrib]

lemma quad (x : Fin d → K) :
    ∑ i, ∑ j, sig x i j * sig x i j = (d : K) - 2 * rad x + rad x * rad x := by
  calc
    _ = ∑ i, (sig x i i + (rad x - 1) * (x i * x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← prod]
      exact Finset.sum_congr rfl fun j _ => by rw [symm x j i]
    _ = _ := by rw [Finset.sum_add_distrib, tr, ← Finset.mul_sum, ← rad]; ring

lemma gen (x : Fin d → K) (h : K) (hh : h * 2 = 1) :
    (∑ i, (2 * x i) * -(h * ((d : K) - 1) * x i)) +
      (∑ i, ∑ j, sig x i j * sig x i j) = (1 - rad x) * ((d : K) - rad x) := by
  rw [quad]
  calc
    _ = (∑ i, -(h * 2) * ((d : K) - 1) * (x i * x i)) + _ := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.mul_sum, ← rad, hh]; ring

lemma sqcol (x : Fin d → K) :
    ∑ j, (∑ i, sig x i j * x i) * (∑ i, sig x i j * x i) =
      (1 - rad x) ^ 2 * rad x := by
  calc
    _ = ∑ j, (1 - rad x) ^ 2 * (x j * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_comm (sig x _ _) (x _), col]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← rad]

lemma contr (x : Fin d → K) (i : Fin d) :
    (∑ j, ∑ k, sig x k j * -(delta i k * x j + delta j k * x i)) =
      (2 * rad x - (d : K) - 1) * x i := by
  have inner (j : Fin d) :
      (∑ k, sig x k j * -(delta i k * x j + delta j k * x i)) =
        -(sig x i j * x j + sig x j j * x i) := by
    calc
      _ = ∑ k, -(delta i k * sig x k j * x j + delta j k * sig x k j * x i) :=
        Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, pick]
  simp only [inner, Finset.sum_neg_distrib, Finset.sum_add_distrib, act,
    ← Finset.sum_mul (f := fun j => sig x j j), tr]
  rw [← rad]
  ring

lemma strat (x : Fin d → K) (h : K) (hh : h * 2 = 1) (i : Fin d) :
    -(h * ((d : K) - 1) * x i) -
      h * (∑ j, ∑ k, sig x k j * -(delta i k * x j + delta j k * x i)) =
      (1 - rad x) * x i := by
  rw [contr]
  calc
    _ = (h * 2) * ((1 - rad x) * x i) := by ring
    _ = _ := by rw [hh, one_mul]

end OMA.P_mo_330651

open OMA.P_mo_330651

theorem OMA.solution : type_of% @OMA.S_mo_330651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R h d x hh
    letI := ringOf R
    simp only [natK_eq] at hh
    simp only [itoGenNormSq, itoDrift, dot, sum_eq, natK_eq, sig_eq, rsub]
    change _ ∧ _ ∧ _ ∧ _ ∧ (rad x = 1 → _)
    have hc (j : Fin d) : (∑ i, (2 * x i) * sig x i j) = 2 * (1 - rad x) * x j := by
      simp only [mul_assoc, ← Finset.mul_sum, col]
    refine ⟨hc, quad x, gen x h hh, ?_, ?_⟩
    · change 2 * (rad x - 1) *
          ((∑ i, (2 * x i) * -(h * ((d : K) - 1) * x i)) +
            ∑ i, ∑ j, sig x i j * sig x i j) +
          4 * (∑ j, (∑ i, sig x i j * x i) * (∑ i, sig x i j * x i)) =
          2 * ((rad x - 1) * (rad x - 1)) * (3 * rad x - d)
      rw [gen x h hh, sqcol]
      ring
    · intro hr
      change _ = (0 : K) ∧ ∀ j, _ = (0 : K)
      constructor
      · change (∑ i, (2 * x i) * -(h * ((d : K) - 1) * x i)) +
          (∑ i, ∑ j, sig x i j * sig x i j) = 0
        rw [gen x h hh, hr, sub_self, zero_mul]
      · intro j
        change (∑ i, (2 * x i) * sig x i j) = 0
        rw [hc j, hr, sub_self, mul_zero, zero_mul]
  · intro K R h d x hh
    letI := ringOf R
    simp only [natK_eq] at hh
    simp only [stratDrift, stratContr, dsig_eq, itoDrift, dot, sum_eq, natK_eq, sig_eq, rsub]
    have hs := strat x h hh
    have ht : (∑ i, x i * ((1 - rad x) * x i)) = (1 - rad x) * rad x := by
      rw [rad]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨contr x, hs, ?_, col x, ?_⟩
    · change (∑ i, x i * (-(h * ((d : K) - 1) * x i) -
          h * (∑ j, ∑ k, sig x k j * -(delta i k * x j + delta j k * x i)))) =
          (1 - rad x) * rad x
      simpa only [hs] using ht
    · intro hr
      change rad x = 1 at hr
      constructor
      · change (∑ i, x i * (-(h * ((d : K) - 1) * x i) -
          h * (∑ j, ∑ k, sig x k j * -(delta i k * x j + delta j k * x i)))) = 0
        simp only [hs, hr, sub_self, zero_mul, mul_zero, Finset.sum_const_zero]
      · intro j
        change (∑ i, x i * sig x i j) = 0
        rw [col, hr, sub_self, zero_mul]
  · intro K R d x
    letI := ringOf R
    simp only [dot, sum_eq, natK_eq, sig_eq, rsub]
    refine ⟨symm x, prod x, ?_, ?_, tr x⟩
    · intro i
      change (∑ j, sig x i j * x j) = (1 - rad x) * x i
      rw [act, ← rad]
      ring
    · intro v hv i
      change (∑ j, x j * v j) = 0 at hv
      change (∑ j, sig x i j * v j) = v i
      rw [act, hv, mul_zero, sub_zero]
  · intro K R h hh hn
    letI := ringOf R
    simp only [natK_eq] at hh
    simp only [itoGenNormSq, stratDrift, stratContr, dsig_eq, itoDrift, dot, sum_eq,
      natK_eq, sig_eq, rsub]
    let e : Fin 2 → K := fun i => if i.val = 0 then 1 else 0
    let z : Fin 2 → K := fun _ => 0
    have he : rad e = 1 := by norm_num [rad, e, Fin.sum_univ_succ]
    have hz : rad z = 0 := by simp [rad, z]
    have ge := gen e h hh
    have gz := gen z h hh
    have se := strat e h hh
    have te := tr e
    rw [he] at ge se te
    rw [hz] at gz
    simp only [sub_self, zero_mul] at ge se
    simp only [sub_zero, one_mul] at gz
    change h * (2 : K) = 1 at hh
    have hn₂ : (2 : K) ≠ 0 := by
      intro hz₂
      rw [hz₂, mul_zero] at hh
      exact hn hh.symm
    refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
    · exact ge
    · exact se
    · norm_num at te ⊢
      exact te
    · exact gz
    · exact gz.trans_ne hn₂
