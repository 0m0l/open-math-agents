import OMAStatements.S_mo_163448
import Mathlib

open OMA.S_mo_163448

namespace OMA_Helpers

variable {d : ℕ} (T : AddMonoid.End (Lattice d))

lemma bounded_fixed {n : ℤ} (hn : 3 ≤ n) (hl : level T n)
    (B : ℕ) (x : Lattice d)
    (hb : ∀ j : ℕ, ∀ i, |(T ^ j) x i| ≤ (B : ℤ)) : T x = x := by
  induction B generalizing x with
  | zero =>
    have hx : x = 0 := by
      funext i
      simpa using hb 0 i
    rw [hx, map_zero]
  | succ B ih =>
    obtain ⟨y, hy⟩ := hl x
    have he : T x - x = n • y := by
      funext i
      simpa using hy i
    have hdiff (j : ℕ) :
        (T ^ (j+1)) x - (T ^ j) x = n • ((T ^ j) y) := by
      rw [pow_succ]
      change (T ^ j) (T x) - (T ^ j) x = _
      rw [← map_sub, he, map_zsmul]
    have fy : T y = y := by
      apply ih
      intro j i
      have e := congrFun (hdiff j) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
      have h := abs_sub ((T ^ (j+1)) x i) ((T ^ j) x i)
      rw [e, abs_mul, abs_of_pos (show 0 < n by omega)] at h
      have h' := h.trans (add_le_add (hb (j+1) i) (hb j i))
      simp only [Nat.cast_succ] at h'
      by_contra! hbad
      have hlow : (B : ℤ) + 1 ≤ |(T ^ j) y i| := by omega
      nlinarith
    have fd : T (T x - x) = T x - x := by rw [he, map_zsmul, fy]
    have formula (j : ℕ) : (T ^ j) x = x + (j : ℤ) • (T x - x) := by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ']
        change T ((T ^ j) x) = _
        rw [ihj, map_add, map_zsmul, fd, Nat.cast_succ, add_smul, one_smul]
        abel
    funext i
    have h := hb (2 * (B+1) + 1) i
    rw [formula] at h
    have h0 := hb 0 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      pow_zero, AddMonoid.End.one_apply, abs_le] at h h0
    push_cast at h h0
    rcases lt_trichotomy (T x i) (x i) with hlt | eq | hgt
    · have : T x i - x i ≤ -1 := by omega
      nlinarith
    · exact eq
    · have : 1 ≤ T x i - x i := by omega
      nlinarith

lemma periodic_fixed {n : ℤ} (hn : 3 ≤ n) (hl : level T n)
    {k : ℕ} (hk : 0 < k) (x : Lattice d) (hx : (T ^ k) x = x) : T x = x := by
  let f : Fin k × Fin d → ℤ := fun p => |(T ^ p.1.val) x p.2|
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  apply bounded_fixed T hn hl b.toNat
  intro j i
  have hp (a : ℕ) : (T ^ (k * a)) x = x := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, pow_add]
      change (T ^ (k * a)) ((T ^ k) x) = _
      rw [hx, ih]
  have hmod : (T ^ j) x = (T ^ (j % k)) x := by
    conv => lhs; rw [← Nat.mod_add_div j k, pow_add]
    change (T ^ (j % k)) ((T ^ (k * (j / k))) x) = _
    rw [hp]
  rw [hmod]
  exact le_trans (hb (Set.mem_range_self (f := f) (⟨j % k, Nat.mod_lt j hk⟩, i)))
    (show b ≤ (b.toNat : ℤ) by omega)

lemma kernel {n : ℤ} (hn : 3 ≤ n) (hl : level T n)
    {k : ℕ} (hk : 0 < k) (m : ℕ) (x : Lattice d)
    (hx : ((T ^ k - 1) ^ m) x = 0) : ((T - 1) ^ m) x = 0 := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ] at hx
    have h := ih ((T ^ k - 1) x) hx
    have hc : Commute ((T - 1) ^ m) (T ^ k - 1) :=
      (((Commute.self_pow T k).sub_left (Commute.one_left _)).sub_right
        (Commute.one_right _)).pow_left m
    change (((T - 1) ^ m) * (T ^ k - 1)) x = 0 at h
    rw [hc.eq] at h
    change (T ^ k) (((T - 1) ^ m) x) - ((T - 1) ^ m) x = 0 at h
    rw [pow_succ']
    exact sub_eq_zero.mpr (periodic_fixed T hn hl hk _ (sub_eq_zero.mp h))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_163448.main := by
  intro d k m n T hn hk hl h
  apply AddMonoidHom.ext
  intro x
  apply OMA_Helpers.kernel T hn hl hk m x
  rw [h]
  rfl
